/*
 * CommixPreciseStack.c - Opt-in exact stack scanning bridge for Commix.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "CommixPreciseStack.h"

#if COMMIX_PRECISE_STACK_ENABLED

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

static CommixPreciseStackState g_commixPreciseState;
static atomic_int g_commixPreciseInitState = 0; /* 0=uninit, 1=initing, 2=done */
static _Atomic(CommixPreciseResolveBlobFn) g_commixMultishotBlobResolver;

static bool parseStackMapWithCfi(CommixPreciseStackState *st,
                                 const uint8_t *stackmapRaw,
                                 size_t stackmapSize,
                                 uintptr_t pieSlide) {
    if (st == NULL || stackmapRaw == NULL || stackmapSize == 0) {
        return false;
    }
    StackMapOptions smOpts;
    memset(&smOpts, 0, sizeof(smOpts));
    smOpts.rejectDuplicatePcs = false;
    smOpts.fallbackOnUnsupportedDerived = true;
    smOpts.allowNonPointerLocations = true;
    smOpts.pieSlide = pieSlide;
    if (st->cfiReady) {
        smOpts.csrHook = CfiCsrExtractor_Hook;
        smOpts.csrHookCtx = &st->cfiIndex;
        smOpts.fpDeltaHook = NULL;
        smOpts.fpDeltaHookCtx = NULL;
        smOpts.transitionHook = CfiCsrExtractor_TransitionHook;
        smOpts.transitionHookCtx = &st->cfiIndex;
    }
    int rc = StackMap_Parse(&st->smIndex, stackmapRaw, stackmapSize, &smOpts);
    if (rc != SM_OK) {
        st->smReady = false;
        return false;
    }
    st->pieSlide = pieSlide;
    st->smReady = true;
    return true;
}

bool CommixPreciseStack_InitFromBuffers(CommixPreciseStackState *st,
                                        const uint8_t *stackmapRaw,
                                        size_t stackmapSize,
                                        const uint8_t *ehFrameRaw,
                                        size_t ehFrameSize,
                                        uint64_t ehFrameVAddr,
                                        uintptr_t pieSlide,
                                        CfiArch arch) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    if (ehFrameRaw != NULL && ehFrameSize > 0) {
        st->ehFrameOwned = (uint8_t *)malloc(ehFrameSize);
        if (st->ehFrameOwned != NULL) {
            memcpy(st->ehFrameOwned, ehFrameRaw, ehFrameSize);
            st->ehFrameSize = ehFrameSize;
            CfiCsrOptions cfiOpts;
            memset(&cfiOpts, 0, sizeof(cfiOpts));
            cfiOpts.arch = arch;
            cfiOpts.sectionVAddr = ehFrameVAddr;
            cfiOpts.allowFpFrameSizeFallback = false;
            cfiOpts.attestNoDynamicStack = false;
            if (CfiCsrIndex_Parse(&st->cfiIndex, st->ehFrameOwned, ehFrameSize,
                                  &cfiOpts) == CFI_OK) {
                st->cfiReady = true;
            } else {
                free(st->ehFrameOwned);
                st->ehFrameOwned = NULL;
                st->ehFrameSize = 0;
                st->cfiReady = false;
            }
        }
    }

    if (!parseStackMapWithCfi(st, stackmapRaw, stackmapSize, pieSlide)) {
        CommixPreciseStack_Destroy(st);
        return false;
    }
    return true;
}

void CommixPreciseStack_Destroy(CommixPreciseStackState *st) {
    if (st == NULL) {
        return;
    }
    if (st->smReady) {
        StackMap_Destroy(&st->smIndex);
    }
    if (st->cfiReady) {
        CfiCsrIndex_Destroy(&st->cfiIndex);
    }
    if (st->ehFrameOwned != NULL) {
        free(st->ehFrameOwned);
    }
    memset(st, 0, sizeof(*st));
}

StackFrameLookupStatus CommixPreciseStack_Lookup(
    const CommixPreciseStackState *st,
    uintptr_t runtimeIP,
    SafepointFrameInfo *outInfo) {
    if (st == NULL || !st->smReady || outInfo == NULL) {
        return SFS_LOOKUP_UNKNOWN;
    }
    return StackMap_LookupWithSlide(&st->smIndex, runtimeIP, st->pieSlide,
                                      outInfo);
}

#if defined(__APPLE__) && defined(__MACH__)
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <mach-o/loader.h>

bool CommixPreciseStack_LoadSelf(CommixPreciseStackState *st) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    const struct mach_header *hdr = _dyld_get_image_header(0);
    if (hdr == NULL || hdr->magic != MH_MAGIC_64) {
        return false;
    }
    uintptr_t slide = (uintptr_t)_dyld_get_image_vmaddr_slide(0);

    unsigned long smSize = 0;
    unsigned long ehSize = 0;
    const uint8_t *smData = getsectiondata(
        (const struct mach_header_64 *)hdr, "__LLVM_STACKMAPS",
        "__llvm_stackmaps", &smSize);
    const uint8_t *ehData = getsectiondata(
        (const struct mach_header_64 *)hdr, "__TEXT", "__eh_frame", &ehSize);
    if (smData == NULL || smSize == 0) {
        return false;
    }
    uint64_t ehVAddr = (ehData != NULL && (uintptr_t)ehData >= slide)
                           ? (uint64_t)((uintptr_t)ehData - slide)
                           : 0ULL;
    return CommixPreciseStack_InitFromBuffers(st, smData, (size_t)smSize,
                                              ehData, (size_t)ehSize, ehVAddr,
                                              slide, CFI_ARCH_HOST);
}

#elif defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || \
    defined(__OpenBSD__)
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

extern const uint8_t __start___llvm_stackmaps[] __attribute__((weak));
extern const uint8_t __stop___llvm_stackmaps[] __attribute__((weak));

static int commixPhdrCb(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size;
    uintptr_t *outBias = (uintptr_t *)data;
    if (info->dlpi_name == NULL || info->dlpi_name[0] == '\0') {
        *outBias = (uintptr_t)info->dlpi_addr;
        return 1;
    }
    return 0;
}

static uintptr_t commixQuerySlide(void) {
    uintptr_t bias = 0;
    dl_iterate_phdr(commixPhdrCb, &bias);
    return bias;
}

bool CommixPreciseStack_LoadSelf(CommixPreciseStackState *st) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    uintptr_t slide = commixQuerySlide();
    const uint8_t *smLinkerData = NULL;
    size_t smLinkerSize = 0;
    if (__start___llvm_stackmaps != NULL && __stop___llvm_stackmaps != NULL &&
        (uintptr_t)__stop___llvm_stackmaps >
            (uintptr_t)__start___llvm_stackmaps) {
        smLinkerData = __start___llvm_stackmaps;
        smLinkerSize = (size_t)((uintptr_t)__stop___llvm_stackmaps -
                                (uintptr_t)__start___llvm_stackmaps);
    }

    int fd = open("/proc/self/exe", O_RDONLY);
    void *mapped = MAP_FAILED;
    size_t fsize = 0;
    const uint8_t *smFileData = NULL;
    size_t smFileSize = 0;
    const uint8_t *ehFileData = NULL;
    size_t ehFileSize = 0;
    uint64_t ehVAddr = 0;
    bool isPie = false;
    bool elfHeaderParsed = false;

    if (fd >= 0) {
        struct stat fs;
        if (fstat(fd, &fs) == 0 && fs.st_size > (off_t)sizeof(Elf64_Ehdr)) {
            fsize = (size_t)fs.st_size;
            mapped = mmap(NULL, fsize, PROT_READ, MAP_PRIVATE, fd, 0);
        }
        close(fd);
    }

    if (mapped != MAP_FAILED) {
        const uint8_t *buf = (const uint8_t *)mapped;
        const Elf64_Ehdr *eh = (const Elf64_Ehdr *)buf;
        if (memcmp(eh->e_ident, ELFMAG, SELFMAG) == 0 &&
            eh->e_ident[EI_CLASS] == ELFCLASS64 &&
            eh->e_shoff != 0 &&
            (eh->e_shoff % _Alignof(Elf64_Shdr)) == 0 &&
            eh->e_shoff <= fsize &&
            eh->e_shentsize == sizeof(Elf64_Shdr) &&
            sizeof(Elf64_Shdr) <= fsize - eh->e_shoff) {
            const Elf64_Shdr *sh = (const Elf64_Shdr *)(buf + eh->e_shoff);
            size_t shnum = (eh->e_shnum == 0) ? (size_t)sh[0].sh_size
                                              : (size_t)eh->e_shnum;
            size_t shstrndx = (eh->e_shstrndx == SHN_XINDEX)
                                  ? (size_t)sh[0].sh_link
                                  : (size_t)eh->e_shstrndx;
            isPie = (eh->e_type == ET_DYN);
            elfHeaderParsed = true;
            if (shnum > 0 && shnum <= (fsize - eh->e_shoff) / sizeof(Elf64_Shdr) &&
                shstrndx < shnum) {
                const Elf64_Shdr *strSh = &sh[shstrndx];
                if (strSh->sh_offset <= fsize &&
                    strSh->sh_size <= fsize - strSh->sh_offset) {
                    const char *shstr = (const char *)(buf + strSh->sh_offset);
                    size_t shstrSize = (size_t)strSh->sh_size;
                    for (size_t i = 0; i < shnum; i++) {
                        if (sh[i].sh_name >= shstrSize) {
                            continue;
                        }
                        const char *name = shstr + sh[i].sh_name;
                        size_t maxLen = shstrSize - sh[i].sh_name;
                        if (sh[i].sh_type == SHT_NOBITS ||
                            sh[i].sh_offset > fsize ||
                            sh[i].sh_size > fsize - sh[i].sh_offset) {
                            continue;
                        }
                        if (strncmp(name, ".llvm_stackmaps", maxLen) == 0 &&
                            maxLen > sizeof(".llvm_stackmaps") - 1) {
                            smFileData = buf + sh[i].sh_offset;
                            smFileSize = (size_t)sh[i].sh_size;
                        } else if (strncmp(name, ".eh_frame", maxLen) == 0 &&
                                   maxLen > sizeof(".eh_frame") - 1) {
                            ehFileData = buf + sh[i].sh_offset;
                            ehFileSize = (size_t)sh[i].sh_size;
                            ehVAddr = (uint64_t)sh[i].sh_addr;
                        }
                    }
                }
            }
        }
    }

    const uint8_t *useSm =
        (smLinkerData != NULL && smLinkerSize > 0) ? smLinkerData : smFileData;
    size_t useSmSize =
        (smLinkerData != NULL && smLinkerSize > 0) ? smLinkerSize : smFileSize;
    uintptr_t useSlide = isPie ? slide : 0U;

    bool ok = false;
    /* Fail closed if ELF header could not be parsed (unknown PIE slide). */
    if (elfHeaderParsed && useSm != NULL && useSmSize > 0) {
        ok = CommixPreciseStack_InitFromBuffers(st, useSm, useSmSize,
                                                ehFileData, ehFileSize, ehVAddr,
                                                useSlide, CFI_ARCH_HOST);
    }

    if (mapped != MAP_FAILED) {
        munmap(mapped, fsize);
    }
    return ok;
}

#else

bool CommixPreciseStack_LoadSelf(CommixPreciseStackState *st) {
    if (st != NULL) {
        memset(st, 0, sizeof(*st));
    }
    return false;
}

#endif

bool CommixPreciseStack_InitGlobal(void) {
    int expected = 0;
    if (atomic_compare_exchange_strong_explicit(
            &g_commixPreciseInitState, &expected, 1, memory_order_acq_rel,
            memory_order_acquire)) {
        (void)CommixPreciseStack_LoadSelf(&g_commixPreciseState);
        atomic_store_explicit(&g_commixPreciseInitState, 2,
                              memory_order_release);
    } else {
        while (atomic_load_explicit(&g_commixPreciseInitState,
                                    memory_order_acquire) != 2) {
            SFS_CPU_PAUSE();
        }
    }
    return g_commixPreciseState.smReady;
}

const CommixPreciseStackState *CommixPreciseStack_GetGlobal(void) {
    if (atomic_load_explicit(&g_commixPreciseInitState,
                             memory_order_acquire) != 2) {
        return NULL;
    }
    return g_commixPreciseState.smReady ? &g_commixPreciseState : NULL;
}

typedef struct CommixPreciseWalkCtx {
    CommixPreciseMarkSlotFn markSlotFn;
    CommixPreciseFallbackFn fallbackFn;
    void *userCtx;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
    bool sawUnsupportedNarrow;
} CommixPreciseWalkCtx;

static void commixBatchAdapter(void **const *slotPtrs,
                               size_t count,
                               bool isNarrow,
                               void *rawCtx) {
    CommixPreciseWalkCtx *wctx = (CommixPreciseWalkCtx *)rawCtx;
    if (isNarrow) {
        wctx->sawUnsupportedNarrow = true;
        return;
    }
    CommixPreciseMarkSlotFn markSlotFn = wctx->markSlotFn;
    void *userCtx = wctx->userCtx;
    uint32_t visited = 0U;
    for (size_t i = 0U; i < count; ++i) {
        void **sp = slotPtrs[i];
        if (sp != NULL) {
            markSlotFn(sp, userCtx);
            visited++;
        }
    }
    wctx->slotsVisited += visited;
}

static void commixRejectNarrowOnlyBatchAdapter(void **const *slotPtrs,
                                                 size_t count,
                                                 bool isNarrow,
                                                 void *rawCtx) {
    (void)slotPtrs;
    (void)count;
    if (isNarrow) {
        CommixPreciseWalkCtx *wctx = (CommixPreciseWalkCtx *)rawCtx;
        wctx->sawUnsupportedNarrow = true;
    }
}

static int commixFallbackAdapter(uintptr_t curSp,
                                 uint32_t remainingBytes,
                                 uintptr_t curIP,
                                 void *rawCtx) {
    CommixPreciseWalkCtx *wctx = (CommixPreciseWalkCtx *)rawCtx;
    wctx->fallbackFrames++;
    wctx->fellBack = true;
    if (wctx->fallbackFn == NULL) {
        return -1;
    }
    return wctx->fallbackFn(curSp, remainingBytes, curIP, wctx->userCtx);
}

bool CommixPreciseStack_ScanChainSTW(const CommixPreciseStackState *st,
                                     uintptr_t curIP,
                                     uintptr_t curSp,
                                     uintptr_t stackEnd,
                                     uint16_t topCsrValidMask,
                                     const uintptr_t *topRegSaveSlots,
                                     CommixPreciseMarkSlotFn markSlotFn,
                                     CommixPreciseFallbackFn fallbackFn,
                                     void *ctx,
                                     CommixPreciseWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || curIP == 0 || curSp == 0 ||
        stackEnd <= curSp) {
        return false;
    }
    if (topCsrValidMask != 0U && topRegSaveSlots == NULL) {
        return false;
    }
    uintptr_t spanBytes = stackEnd - curSp;
    if (spanBytes > (uintptr_t)UINT32_MAX) {
        return false;
    }

    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, curSp, (uint32_t)spanBytes, 0U, NULL);
    if (topCsrValidMask != 0U) {
        uint16_t appliedMask = 0U;
        for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
            uint16_t bit = (uint16_t)(1U << r);
            if ((topCsrValidMask & bit) != 0U) {
                slice.topRegSaveSlots[r] = topRegSaveSlots[r];
                appliedMask = (uint16_t)(appliedMask | bit);
            }
        }
        slice.topCsrValidMask = appliedMask;
    }
    StackFrameSlice_Publish(&slice, SFS_StripCodePtr(curIP), false, NULL, NULL);

    CommixPreciseWalkCtx wctx;
    wctx.markSlotFn = markSlotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    uint32_t framesWalked = 0;
    /* Commix is non-relocating: always scan-only with derivedObserver = NULL. */
    int rc = StackFrameSlice_ScanChainSTWBatch(
        &slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, commixFallbackAdapter, &wctx,
        (markSlotFn != NULL) ? commixBatchAdapter : commixRejectNarrowOnlyBatchAdapter,
        NULL, NULL, &wctx, &framesWalked);

    if (wctx.sawUnsupportedNarrow) {
        rc = REFMAP_ERR_FORMAT;
        wctx.fellBack = true;
    }
    if (outResult != NULL) {
        outResult->status = rc;
        outResult->framesWalked = framesWalked;
        outResult->slotsVisited = wctx.slotsVisited;
        outResult->fallbackFrames = wctx.fallbackFrames;
        outResult->fellBack = wctx.fellBack;
    }
    return (rc == REFMAP_OK);
}

bool CommixPreciseStack_ScanOneshotSliceSTW(
    const CommixPreciseStackState *st,
    const StackFrameSlice *slice,
    uintptr_t guardPageAddr,
    size_t guardPageSize,
    CommixPreciseMarkSlotFn markSlotFn,
    CommixPreciseFallbackFn fallbackFn,
    void *ctx,
    CommixPreciseWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }

    CommixPreciseWalkCtx wctx;
    wctx.markSlotFn = markSlotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    StackSliceDelimccOneshotGuardCtx guardCtx;
    guardCtx.guardPageAddr = guardPageAddr;
    guardCtx.guardPageSize = (guardPageAddr != 0U) ? guardPageSize : 0U;
    guardCtx.innerFallbackFn = commixFallbackAdapter;
    guardCtx.innerFallbackCtx = &wctx;

    uint32_t framesWalked = 0;
    int rc = StackFrameSlice_ScanChainSTWBatch(
        slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, StackSliceDelimccOneshot_GuardSkippingFallback,
        &guardCtx,
        (markSlotFn != NULL) ? commixBatchAdapter : commixRejectNarrowOnlyBatchAdapter,
        NULL, NULL, &wctx, &framesWalked);

    if (wctx.sawUnsupportedNarrow) {
        rc = REFMAP_ERR_FORMAT;
        wctx.fellBack = true;
    }
    if (outResult != NULL) {
        outResult->status = rc;
        outResult->framesWalked = framesWalked;
        outResult->slotsVisited = wctx.slotsVisited;
        outResult->fallbackFrames = wctx.fallbackFrames;
        outResult->fellBack = wctx.fellBack;
    }
    return (rc == REFMAP_OK);
}

static StackFrameLookupStatus commixMultishotStrictLookup(
    uintptr_t strippedIP,
    SafepointFrameInfo *outInfo,
    void *lookupCtx) {
    StackFrameLookupStatus st = StackMap_Lookup(strippedIP, outInfo, lookupCtx);
    if (st == SFS_LOOKUP_C_TRANSITION) {
        return SFS_LOOKUP_UNKNOWN;
    }
    return st;
}

bool CommixPreciseStack_ScanMultishotSliceSTW(
    const CommixPreciseStackState *st,
    const StackFrameSlice *slice,
    CommixPreciseMarkSlotFn markSlotFn,
    CommixPreciseFallbackFn fallbackFn,
    void *ctx,
    CommixPreciseWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }
    uint32_t flags = SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U) {
        return false;
    }

    CommixPreciseWalkCtx wctx;
    wctx.markSlotFn = markSlotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    uint32_t framesWalked = 0;
    int rc = StackFrameSlice_ScanChainSTWBatch(
        slice, st->smIndex.pool, st->smIndex.poolSize,
        commixMultishotStrictLookup, (void *)&st->smIndex,
        commixFallbackAdapter, &wctx,
        (markSlotFn != NULL) ? commixBatchAdapter : commixRejectNarrowOnlyBatchAdapter,
        NULL, NULL, &wctx, &framesWalked);

    if (wctx.sawUnsupportedNarrow) {
        rc = REFMAP_ERR_FORMAT;
        wctx.fellBack = true;
    }
    if (outResult != NULL) {
        outResult->status = rc;
        outResult->framesWalked = framesWalked;
        outResult->slotsVisited = wctx.slotsVisited;
        outResult->fallbackFrames = wctx.fallbackFrames;
        outResult->fellBack = wctx.fellBack;
    }
    return (rc == REFMAP_OK);
}

void CommixPreciseStack_RegisterMultishotBlobResolver(
    CommixPreciseResolveBlobFn fn) {
    atomic_store_explicit(&g_commixMultishotBlobResolver, fn,
                          memory_order_release);
}

void *CommixPreciseStack_ResolveMultishotSliceForBlob(const void *blobPayload,
                                                      size_t byteLength) {
    CommixPreciseResolveBlobFn fn = atomic_load_explicit(
        &g_commixMultishotBlobResolver, memory_order_acquire);
    if (fn == NULL || blobPayload == NULL || byteLength == 0) {
        return NULL;
    }
    return fn(blobPayload, byteLength);
}

#else

typedef int commix_precise_stack_unused_tu_t;

#endif /* COMMIX_PRECISE_STACK_ENABLED */
