/*
 * HelixStackFrame.c - Stage 1 bridge wiring StackFrameSlice v2,
 * StackMapAdapter, and CfiCsrExtractor into Helix root scanning.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "HelixStackFrame.h"
#if defined(SCALANATIVE_GC_HELIX)
#include "HelixFootprint.h"
#endif

#if defined(SCALANATIVE_HELIX_STACKFRAME)

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#if !defined(_WIN32)
#include <sched.h>
#endif

static _Atomic(HelixSfVisitHandleChainFn) g_oneshotChainVisitor;
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
_Static_assert((SFS_STATE_MASK & SFS_FLAG_IMMUTABLE) == 0U &&
                   (SFS_STATE_MASK & SFS_FLAG_DIRTY) == 0U &&
                   (SFS_STATE_MASK & SFS_FLAG_INLINE_PAYLOAD) == 0U &&
                   (SFS_STATE_MASK & HELIX_SFS_FLAG_DIRTY_YOUNG) == 0U &&
                   (SFS_STATE_MASK & HELIX_SFS_FLAG_DIRTY_OLD) == 0U &&
                   (SFS_STATE_MASK & SFS_FLAG_PINNED) == 0U &&
                   (SFS_STATE_MASK & SFS_FLAG_UNPINNED_SCAN) == 0U &&
                   (SFS_STATE_MASK & HELIX_MS_COPY_MASK) == 0U,
               "SFS_STATE_MASK overlaps another flag");
_Static_assert((SFS_FLAG_IMMUTABLE &
                (SFS_FLAG_DIRTY | SFS_FLAG_INLINE_PAYLOAD |
                 HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD |
                 SFS_FLAG_PINNED | SFS_FLAG_UNPINNED_SCAN |
                 HELIX_MS_COPY_MASK)) == 0U,
               "SFS_FLAG_IMMUTABLE overlaps another flag");
_Static_assert((SFS_FLAG_DIRTY &
                (SFS_FLAG_INLINE_PAYLOAD | HELIX_SFS_FLAG_DIRTY_YOUNG |
                 HELIX_SFS_FLAG_DIRTY_OLD | SFS_FLAG_PINNED |
                 SFS_FLAG_UNPINNED_SCAN | HELIX_MS_COPY_MASK)) == 0U,
               "SFS_FLAG_DIRTY overlaps another flag");
_Static_assert((SFS_FLAG_INLINE_PAYLOAD &
                (HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD |
                 SFS_FLAG_PINNED | SFS_FLAG_UNPINNED_SCAN |
                 HELIX_MS_COPY_MASK)) == 0U,
               "SFS_FLAG_INLINE_PAYLOAD overlaps another flag");
_Static_assert((HELIX_SFS_FLAG_DIRTY_YOUNG &
                (HELIX_SFS_FLAG_DIRTY_OLD | SFS_FLAG_PINNED |
                 SFS_FLAG_UNPINNED_SCAN | HELIX_MS_COPY_MASK)) == 0U,
               "HELIX_SFS_FLAG_DIRTY_YOUNG overlaps another flag");
_Static_assert((HELIX_SFS_FLAG_DIRTY_OLD &
                (SFS_FLAG_PINNED | SFS_FLAG_UNPINNED_SCAN |
                 HELIX_MS_COPY_MASK)) == 0U,
               "HELIX_SFS_FLAG_DIRTY_OLD overlaps another flag");
_Static_assert((SFS_FLAG_PINNED &
                (SFS_FLAG_UNPINNED_SCAN | HELIX_MS_COPY_MASK)) == 0U,
               "SFS_FLAG_PINNED overlaps another flag");
_Static_assert((SFS_FLAG_UNPINNED_SCAN & HELIX_MS_COPY_MASK) == 0U,
               "SFS_FLAG_UNPINNED_SCAN overlaps HELIX_MS_COPY_MASK");
#endif

static _Atomic(HelixStackFrameVisitWaitingFn) g_oneshotWaitingVisitor;
static _Atomic(HelixSfResolveBlobFn) g_multishotBlobResolver;
static _Atomic(const HelixStackFrameState *) g_activeStackFrameState;

void HelixStackFrame_SetActiveState(const HelixStackFrameState *st) {
    atomic_store_explicit(&g_activeStackFrameState, st, memory_order_release);
}

const HelixStackFrameState *HelixStackFrame_GetActiveState(void) {
    return atomic_load_explicit(&g_activeStackFrameState, memory_order_acquire);
}

static bool parseStackMapWithCfi(HelixStackFrameState *st,
                                 const uint8_t *stackmapRaw,
                                 size_t stackmapSize, uintptr_t pieSlide) {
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
        /* Fail-closed: do not attest dynamic-stack-free FP frames globally. */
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

bool HelixStackFrame_InitFromBuffers(HelixStackFrameState *st,
                                     const uint8_t *stackmapRaw,
                                     size_t stackmapSize,
                                     const uint8_t *ehFrameRaw,
                                     size_t ehFrameSize, uint64_t ehFrameVAddr,
                                     uintptr_t pieSlide, CfiArch arch) {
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
        HelixStackFrame_Destroy(st);
        return false;
    }
    size_t total = 0U;
    if (st->ehFrameOwned != NULL) {
        total += st->ehFrameSize;
    }
    if (st->smReady) {
        if (st->smIndex.pool != NULL) {
            total += (size_t)st->smIndex.poolSize;
        }
        if (st->smIndex.pcs != NULL) {
            total += (size_t)st->smIndex.count * sizeof(uintptr_t);
        }
        if (st->smIndex.frames != NULL) {
            total += (size_t)st->smIndex.count * sizeof(SafepointFrameInfo);
        }
        if (st->smIndex.hashSlots != NULL) {
            total += ((size_t)st->smIndex.hashMask + 1U) * sizeof(uint32_t);
        }
    }
    if (st->cfiReady) {
        if (st->cfiIndex.cies != NULL) {
            total += (size_t)st->cfiIndex.cieCount * sizeof(CfiCie);
        }
        if (st->cfiIndex.fdes != NULL) {
            total += (size_t)st->cfiIndex.fdeCount * sizeof(CfiFde);
        }
    }
    st->accountedBytes = total;
#if defined(SCALANATIVE_GC_HELIX) && !defined(HELIX_FOOTPRINT_DISABLED)
    if (total > 0U) {
        HelixFootprint_Add(HELIX_FOOTPRINT_RUNTIME_BUFFERS, total);
    }
#endif
    return true;
}

size_t HelixStackFrame_AccountedBytes(const HelixStackFrameState *st) {
    return st != NULL ? st->accountedBytes : 0U;
}

void HelixStackFrame_Destroy(HelixStackFrameState *st) {
    if (st == NULL) {
        return;
    }
#if defined(SCALANATIVE_GC_HELIX) && !defined(HELIX_FOOTPRINT_DISABLED)
    size_t accounted = st->accountedBytes;
#endif
    if (st->smReady) {
        StackMap_Destroy(&st->smIndex);
    }
    if (st->cfiReady) {
        CfiCsrIndex_Destroy(&st->cfiIndex);
    }
    if (st->ehFrameOwned != NULL) {
        free(st->ehFrameOwned);
    }
#if defined(SCALANATIVE_GC_HELIX) && !defined(HELIX_FOOTPRINT_DISABLED)
    if (accounted > 0U) {
        HelixFootprint_Sub(HELIX_FOOTPRINT_RUNTIME_BUFFERS, accounted);
    }
#endif
    memset(st, 0, sizeof(*st));
}

StackFrameLookupStatus HelixStackFrame_Lookup(const HelixStackFrameState *st,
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

bool HelixStackFrame_LoadSelf(HelixStackFrameState *st) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    const struct mach_header *hdr = _dyld_get_image_header(0);
    if (hdr == NULL) {
        return false;
    }
    uintptr_t slide = (uintptr_t)_dyld_get_image_vmaddr_slide(0);

    unsigned long smSize = 0;
    unsigned long ehSize = 0;
#if defined(__LP64__)
    const uint8_t *smData =
        getsectiondata((const struct mach_header_64 *)hdr, "__LLVM_STACKMAPS",
                       "__llvm_stackmaps", &smSize);
    const uint8_t *ehData = getsectiondata((const struct mach_header_64 *)hdr,
                                           "__TEXT", "__eh_frame", &ehSize);
#else
    const uint8_t *smData =
        getsectiondata(hdr, "__LLVM_STACKMAPS", "__llvm_stackmaps", &smSize);
    const uint8_t *ehData =
        getsectiondata(hdr, "__TEXT", "__eh_frame", &ehSize);
#endif
    if (smData == NULL || smSize == 0) {
        return false;
    }
    /* Subtract Mach-O slide to match StackMap_Lookup subtracting pieSlide
     * before invoking CfiCsrExtractor_TransitionHook (unsigned wrap-safe). */
    uint64_t ehVAddr =
        (ehData != NULL) ? (uint64_t)((uintptr_t)ehData - slide) : 0ULL;
    return HelixStackFrame_InitFromBuffers(st, smData, (size_t)smSize, ehData,
                                           (size_t)ehSize, ehVAddr, slide,
                                           CFI_ARCH_HOST);
}

#elif defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) ||     \
    defined(__OpenBSD__)
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

extern const uint8_t __start___llvm_stackmaps[] __attribute__((weak));
extern const uint8_t __stop___llvm_stackmaps[] __attribute__((weak));

static int helixSfPhdrCb(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size;
    uintptr_t *outBias = (uintptr_t *)data;
    if (info->dlpi_name == NULL || info->dlpi_name[0] == '\0') {
        *outBias = (uintptr_t)info->dlpi_addr;
        return 1;
    }
    return 0;
}

static uintptr_t helixSfQuerySlide(void) {
    uintptr_t bias = 0;
    dl_iterate_phdr(helixSfPhdrCb, &bias);
    return bias;
}

bool HelixStackFrame_LoadSelf(HelixStackFrameState *st) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    uintptr_t slide = helixSfQuerySlide();
    const uint8_t *smLinkerData = NULL;
    size_t smLinkerSize = 0;
    uintptr_t smStart = (uintptr_t)__start___llvm_stackmaps;
    uintptr_t smStop = (uintptr_t)__stop___llvm_stackmaps;
    if (smStart != 0u && smStop > smStart) {
        smLinkerData = __start___llvm_stackmaps;
        smLinkerSize = (size_t)(smStop - smStart);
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
            eh->e_ident[EI_CLASS] == ELFCLASS64 && eh->e_shoff != 0 &&
            (eh->e_shoff % _Alignof(Elf64_Shdr)) == 0 && eh->e_shoff <= fsize &&
            eh->e_shentsize == sizeof(Elf64_Shdr) &&
            sizeof(Elf64_Shdr) <= fsize - eh->e_shoff) {
            const Elf64_Shdr *sh = (const Elf64_Shdr *)(buf + eh->e_shoff);
            size_t shnum = (eh->e_shnum == 0) ? (size_t)sh[0].sh_size
                                              : (size_t)eh->e_shnum;
            size_t shstrndx = (eh->e_shstrndx == SHN_XINDEX)
                                  ? (size_t)sh[0].sh_link
                                  : (size_t)eh->e_shstrndx;
            if (shnum > 0 &&
                shnum <= (fsize - eh->e_shoff) / sizeof(Elf64_Shdr) &&
                shstrndx < shnum) {
                isPie = (eh->e_type == ET_DYN);
                const Elf64_Shdr *strSh = &sh[shstrndx];
                if (strSh->sh_type != SHT_NOBITS && strSh->sh_offset <= fsize &&
                    strSh->sh_size <= fsize - strSh->sh_offset) {
                    const char *shstr = (const char *)(buf + strSh->sh_offset);
                    for (size_t i = 0; i < shnum; i++) {
                        if (sh[i].sh_type == SHT_NOBITS ||
                            sh[i].sh_name >= strSh->sh_size) {
                            continue;
                        }
                        const char *name = shstr + sh[i].sh_name;
                        size_t maxNameLen =
                            (size_t)(strSh->sh_size - sh[i].sh_name);
                        if (memchr(name, '\0', maxNameLen) == NULL) {
                            continue;
                        }
                        size_t sz = (size_t)sh[i].sh_size;
                        if (sz == 0 || sh[i].sh_offset > fsize ||
                            sz > fsize - (size_t)sh[i].sh_offset) {
                            continue;
                        }
                        if (strcmp(name, ".llvm_stackmaps") == 0) {
                            smFileData = buf + sh[i].sh_offset;
                            smFileSize = sz;
                        } else if (strcmp(name, ".eh_frame") == 0) {
                            ehFileData = buf + sh[i].sh_offset;
                            ehFileSize = sz;
                            ehVAddr = (uint64_t)sh[i].sh_addr;
                        }
                    }
                }
            }
        }
    }

    if (isPie && slide == 0) {
        char exePath[4096];
        ssize_t exeLen =
            readlink("/proc/self/exe", exePath, sizeof(exePath) - 1);
        if (exeLen > 0) {
            exePath[exeLen] = '\0';
            FILE *mf = fopen("/proc/self/maps", "r");
            if (mf != NULL) {
                char line[4096 + 256];
                while (fgets(line, sizeof(line), mf) != NULL) {
                    unsigned long start = 0, offset = 0;
                    char perms[8] = {0};
                    char mapPath[4096] = {0};
                    int n = sscanf(line, "%lx-%*x %7s %lx %*s %*s %4095s",
                                   &start, perms, &offset, mapPath);
                    if (n == 4 && offset == 0 && offset <= start &&
                        strcmp(mapPath, exePath) == 0) {
                        slide = (uintptr_t)(start - offset);
                        break;
                    }
                }
                fclose(mf);
            }
        }
    }

    const uint8_t *smData = (smLinkerData != NULL) ? smLinkerData : smFileData;
    size_t smSize = (smLinkerData != NULL) ? smLinkerSize : smFileSize;
    bool ok = false;
    if (smData != NULL && smSize > 0) {
        ok = HelixStackFrame_InitFromBuffers(st, smData, smSize, ehFileData,
                                             ehFileSize, ehVAddr, slide,
                                             CFI_ARCH_HOST);
    }
    if (mapped != MAP_FAILED) {
        munmap(mapped, fsize);
    }
    return ok;
}

#else

bool HelixStackFrame_LoadSelf(HelixStackFrameState *st) {
    if (st != NULL) {
        memset(st, 0, sizeof(*st));
        st->initialized = true;
    }
    return false;
}

#endif

typedef struct HelixSfWalkCtx {
    HelixSfSlotFn slotFn;
    HelixSfFallbackFn fallbackFn;
    void *userCtx;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
    bool sawUnsupportedNarrow;
} HelixSfWalkCtx;

static void helixSfSlotAdapter(void *slotPtr, int32_t location, bool isNarrow,
                               bool isReg, void *rawCtx) {
    (void)location;
    (void)isReg;
    HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
    if (isNarrow) {
        /* Fail closed: HelixStatepoint expects full-width 64-bit slots. */
        wctx->sawUnsupportedNarrow = true;
        return;
    }
    if (slotPtr != NULL) {
        wctx->slotFn((void **)slotPtr, false, NULL, wctx->userCtx);
        wctx->slotsVisited++;
    }
}

static void helixSfRejectNarrowOnlyAdapter(void *slotPtr, int32_t location,
                                           bool isNarrow, bool isReg,
                                           void *rawCtx) {
    (void)slotPtr;
    (void)location;
    (void)isReg;
    if (isNarrow) {
        HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
        wctx->sawUnsupportedNarrow = true;
    }
}

static void helixSfBatchAdapter(void **const *slotPtrs, size_t count,
                                bool isNarrow, void *rawCtx) {
    HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
    if (isNarrow) {
        /* Fail closed: HelixStatepoint expects full-width 64-bit slots. */
        wctx->sawUnsupportedNarrow = true;
        return;
    }
    HelixSfSlotFn slotFn = wctx->slotFn;
    void *userCtx = wctx->userCtx;
    uint32_t visited = 0U;
    for (size_t i = 0U; i < count; ++i) {
        void **sp = slotPtrs[i];
        if (sp != NULL) {
            slotFn(sp, false, NULL, userCtx);
            visited++;
        }
    }
    wctx->slotsVisited += visited;
}

static void helixSfRejectNarrowOnlyBatchAdapter(void **const *slotPtrs,
                                                size_t count, bool isNarrow,
                                                void *rawCtx) {
    (void)slotPtrs;
    (void)count;
    if (isNarrow) {
        HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
        wctx->sawUnsupportedNarrow = true;
    }
}

static void helixSfDerivedAdapter(void *derivedSlotPtr, void *baseSlotPtr,
                                  int32_t derivedLocation, bool derivedIsReg,
                                  int32_t baseLocation, bool baseIsReg,
                                  void *rawCtx) {
    (void)derivedLocation;
    (void)derivedIsReg;
    (void)baseLocation;
    (void)baseIsReg;
    HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
    if (wctx->slotFn != NULL && derivedSlotPtr != NULL) {
        wctx->slotFn((void **)derivedSlotPtr, true, (void **)baseSlotPtr,
                     wctx->userCtx);
        wctx->slotsVisited++;
    }
}

static int helixSfFallbackAdapter(uintptr_t curSp, uint32_t remainingBytes,
                                  uintptr_t curIP, void *rawCtx) {
    HelixSfWalkCtx *wctx = (HelixSfWalkCtx *)rawCtx;
    wctx->fallbackFrames++;
    wctx->fellBack = true;
    if (wctx->fallbackFn == NULL) {
        return -1;
    }
    return wctx->fallbackFn(curSp, remainingBytes, curIP, wctx->userCtx);
}

bool HelixStackFrame_WalkCarrierStackSTW(
    const HelixStackFrameState *st, uintptr_t curIP, uintptr_t curSp,
    uintptr_t stackEnd, HelixSfSlotFn slotFn, HelixSfFallbackFn fallbackFn,
    void *ctx, HelixSfWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || curIP == 0 || curSp == 0 ||
        stackEnd <= curSp) {
        return false;
    }
    uintptr_t spanBytes = stackEnd - curSp;
    if (spanBytes > (uintptr_t)UINT32_MAX) {
        return false;
    }

    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, curSp, (uint32_t)spanBytes, 0U, NULL);
    StackFrameSlice_Publish(&slice, SFS_StripCodePtr(curIP), false, NULL, NULL);

    HelixSfWalkCtx wctx;
    wctx.slotFn = slotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    uint32_t framesWalked = 0;
    /* Use const-safe ScanChainSTW on active carrier stacks: zero writes to
     * live frames. Helix STW relocation runs in a separate Phase 2 after all
     * threads and C-transition fallbackFn scans have finalized cycle pins. */
    ReferenceMapSlotBatchVisitor batchVis =
        (slotFn != NULL) ? helixSfBatchAdapter
                         : helixSfRejectNarrowOnlyBatchAdapter;
    ReferenceMapDerivedObserver derVis =
        (slotFn != NULL) ? helixSfDerivedAdapter : NULL;
    int rc = StackFrameSlice_ScanChainSTWBatch(
        &slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, helixSfFallbackAdapter, &wctx, batchVis, NULL,
        derVis, &wctx, &framesWalked);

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

void HelixStackFrame_RegisterOneshotChainVisitor(HelixSfVisitHandleChainFn fn) {
    if (atomic_load_explicit(&g_oneshotChainVisitor, memory_order_relaxed) !=
        fn) {
        atomic_store_explicit(&g_oneshotChainVisitor, fn, memory_order_release);
    }
}

void HelixStackFrame_RegisterOneshotWaitingVisitor(
    HelixStackFrameVisitWaitingFn fn) {
    if (atomic_load_explicit(&g_oneshotWaitingVisitor, memory_order_relaxed) !=
        fn) {
        atomic_store_explicit(&g_oneshotWaitingVisitor, fn,
                              memory_order_release);
    }
}

bool HelixStackFrame_VisitWaitingStacks(HelixSfVisitSliceFn visitFn,
                                        void *ctx) {
    if (visitFn == NULL) {
        return false;
    }
    HelixStackFrameVisitWaitingFn visitor =
        atomic_load_explicit(&g_oneshotWaitingVisitor, memory_order_acquire);
    if (visitor == NULL) {
        return false;
    }
    return visitor(visitFn, ctx);
}

static bool consumeSlicePhaseDirty(void *sfs, void *rawPhaseBit) {
    if (sfs == NULL) {
        return true;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    uint32_t phaseBit = *(const uint32_t *)rawPhaseBit;
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
        return false;
    }
    uint32_t prev =
        (uint32_t)SFS_FETCH_AND_ACQ_REL(&slice->flags, (uint32_t)(~phaseBit));
    return (prev & phaseBit) != 0U;
}

bool HelixStackFrame_ConsumeDirtyForHandle(void *suspendedStackHandle,
                                           HelixSfDirtyPhase phase) {
    if (suspendedStackHandle == NULL) {
        return false;
    }
    HelixSfVisitHandleChainFn visitor =
        atomic_load_explicit(&g_oneshotChainVisitor, memory_order_acquire);
    if (visitor == NULL) {
        return false;
    }
    uint32_t phaseBit = (phase == HELIX_SF_DIRTY_OLD)
                            ? HELIX_SFS_FLAG_DIRTY_OLD
                            : HELIX_SFS_FLAG_DIRTY_YOUNG;
    return visitor(suspendedStackHandle, consumeSlicePhaseDirty, &phaseBit);
}

bool HelixStackFrame_VisitOneshotChain(void *suspendedStackHandle,
                                       HelixSfVisitSliceFn visitFn, void *ctx) {
    if (suspendedStackHandle == NULL || visitFn == NULL) {
        return false;
    }
    HelixSfVisitHandleChainFn visitor =
        atomic_load_explicit(&g_oneshotChainVisitor, memory_order_acquire);
    if (visitor == NULL) {
        return false;
    }
    return visitor(suspendedStackHandle, visitFn, ctx);
}

bool HelixStackFrame_WalkOneshotSliceSTW(
    const HelixStackFrameState *st, const StackFrameSlice *slice,
    uintptr_t guardPageAddr, size_t guardPageSize, HelixSfSlotFn slotFn,
    HelixSfFallbackFn fallbackFn, void *ctx, HelixSfWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }

    HelixSfWalkCtx wctx;
    wctx.slotFn = slotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    StackSliceDelimccOneshotGuardCtx guardCtx;
    guardCtx.guardPageAddr = guardPageAddr;
    guardCtx.guardPageSize = (guardPageAddr != 0U) ? guardPageSize : 0U;
    guardCtx.innerFallbackFn = helixSfFallbackAdapter;
    guardCtx.innerFallbackCtx = &wctx;

    uint32_t framesWalked = 0;
    ReferenceMapSlotBatchVisitor batchVis =
        (slotFn != NULL) ? helixSfBatchAdapter
                         : helixSfRejectNarrowOnlyBatchAdapter;
    ReferenceMapDerivedObserver derVis =
        (slotFn != NULL) ? helixSfDerivedAdapter : NULL;
    int rc = StackFrameSlice_ScanChainSTWBatch(
        slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, StackSliceDelimccOneshot_GuardSkippingFallback,
        &guardCtx, batchVis, NULL, derVis, &wctx, &framesWalked);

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

void scalanative_helix_oneshot_register_chain_visitor(
    HelixSfVisitHandleChainFn fn) {
    HelixStackFrame_RegisterOneshotChainVisitor(fn);
}

void scalanative_helix_oneshot_register_waiting_visitor(
    HelixStackFrameVisitWaitingFn fn) {
    HelixStackFrame_RegisterOneshotWaitingVisitor(fn);
}

void *scalanative_helix_oneshot_sfs_create(void) {
    return (void *)StackSliceDelimccOneshot_Create();
}

void scalanative_helix_oneshot_sfs_destroy(void *sfs) {
    if (sfs == NULL) {
        return;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    (void)StackSliceDelimccOneshot_Resume(slice, NULL, 0U, NULL);
    (void)SFS_FETCH_AND_ACQ_REL(
        &slice->flags,
        (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD)));
    StackSliceDelimccOneshot_Destroy(slice);
}

bool scalanative_helix_oneshot_sfs_park_ex(
    void *sfs, void *rawSp, size_t switchFrameBytes, void *stackBottom,
    void *returnIP, void *guardPage, size_t guardPageSize,
    uint16_t *outCsrAddrMask, uintptr_t *outCsrSaveAddrs,
    uintptr_t *outOrigCsrVals) {
    if (outCsrAddrMask != NULL) {
        *outCsrAddrMask = 0U;
    }
    if (sfs == NULL || rawSp == NULL || returnIP == NULL) {
        return false;
    }
    uintptr_t adjustedTopSp = StackSliceDelimccOneshot_AdjustedTopSp(
        (uintptr_t)rawSp, switchFrameBytes, (uintptr_t)stackBottom);
    if (adjustedTopSp == 0U) {
        return false;
    }

    uintptr_t parkTopSp = adjustedTopSp;
    uintptr_t parkIP = (uintptr_t)returnIP;
    uint16_t parkCsrMask = 0U;
    uintptr_t parkCsrSlots[REFMAP_MAX_CSR_REGS];
    uintptr_t parkCsrAddrs[REFMAP_MAX_CSR_REGS];
    memset(parkCsrSlots, 0, sizeof(parkCsrSlots));
    memset(parkCsrAddrs, 0, sizeof(parkCsrAddrs));

    const HelixStackFrameState *st = HelixStackFrame_GetActiveState();
    if (st != NULL && st->smReady) {
        uintptr_t strippedSp = 0U;
        uintptr_t strippedIP = 0U;
        uint16_t strippedMask = 0U;
        uintptr_t strippedSlots[REFMAP_MAX_CSR_REGS];
        uintptr_t strippedAddrs[REFMAP_MAX_CSR_REGS];
        memset(strippedSlots, 0, sizeof(strippedSlots));
        memset(strippedAddrs, 0, sizeof(strippedAddrs));
        if (StackSliceDelimccOneshot_StripCShimFrames(
                adjustedTopSp, (uintptr_t)stackBottom, (uintptr_t)returnIP, 0U,
                NULL, StackMap_Lookup, (void *)&st->smIndex,
                SFS_C_SHIM_MAX_FRAMES, &strippedSp, &strippedIP, &strippedMask,
                strippedSlots, strippedAddrs)) {
            parkTopSp = strippedSp;
            parkIP = strippedIP;
            parkCsrMask = strippedMask;
            memcpy(parkCsrSlots, strippedSlots, sizeof(parkCsrSlots));
            memcpy(parkCsrAddrs, strippedAddrs, sizeof(parkCsrAddrs));
        }
    }

    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    /* Set both per-phase dirty bits before publishing so there is no window
     * where a published slice lacks independent Young/Old dirty state. */
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_STATE_MASK) != SFS_STATE_UNPUBLISHED ||
        (cur & SFS_FLAG_IMMUTABLE) != 0U) {
        return false;
    }
    (void)SFS_FETCH_OR_ACQ_REL(&slice->flags, HELIX_SFS_FLAG_DIRTY_YOUNG |
                                                  HELIX_SFS_FLAG_DIRTY_OLD);
    size_t effGuardSize = (guardPage != NULL) ? guardPageSize : 0U;
    int rc = StackSliceDelimccOneshot_Park(
        slice, parkTopSp, (uintptr_t)stackBottom, parkIP, parkCsrMask,
        parkCsrMask != 0U ? parkCsrSlots : NULL, (uintptr_t)guardPage,
        effGuardSize, NULL, NULL, NULL);
    if (rc != REFMAP_OK) {
        if (rc != SFS_ERR_BUSY) {
            (void)SFS_FETCH_AND_ACQ_REL(
                &slice->flags, (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG |
                                            HELIX_SFS_FLAG_DIRTY_OLD)));
        }
        return false;
    }
    if (outCsrAddrMask != NULL && parkCsrMask != 0U) {
        *outCsrAddrMask = parkCsrMask;
        if (outCsrSaveAddrs != NULL) {
            memcpy(outCsrSaveAddrs, parkCsrAddrs, sizeof(parkCsrAddrs));
        }
        if (outOrigCsrVals != NULL) {
            memcpy(outOrigCsrVals, parkCsrSlots, sizeof(parkCsrSlots));
        }
    }
    return true;
}

bool scalanative_helix_oneshot_sfs_park(void *sfs, void *rawSp,
                                        size_t switchFrameBytes,
                                        void *stackBottom, void *returnIP,
                                        void *guardPage, size_t guardPageSize) {
    return scalanative_helix_oneshot_sfs_park_ex(
        sfs, rawSp, switchFrameBytes, stackBottom, returnIP, guardPage,
        guardPageSize, NULL, NULL, NULL);
}

void scalanative_helix_oneshot_sfs_resume_ex(void *sfs, uint16_t csrAddrMask,
                                             const uintptr_t *csrSaveAddrs,
                                             const uintptr_t *origCsrVals) {
    if (sfs == NULL) {
        return;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    uintptr_t relocRegs[REFMAP_MAX_CSR_REGS];
    uint16_t relocMask = 0U;
    memset(relocRegs, 0, sizeof(relocRegs));
    if (StackSliceDelimccOneshot_Resume(
            slice, csrAddrMask != 0U ? relocRegs : NULL,
            csrAddrMask != 0U ? REFMAP_MAX_CSR_REGS : 0U,
            csrAddrMask != 0U ? &relocMask : NULL) == REFMAP_OK) {
        if (csrAddrMask != 0U && csrSaveAddrs != NULL) {
            uint16_t writeMask = (uint16_t)(relocMask & csrAddrMask);
            for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
                uint16_t bit = (uint16_t)(1U << r);
                if ((writeMask & bit) != 0U &&
                    csrSaveAddrs[r] != (uintptr_t)0U) {
                    uintptr_t nextVal = relocRegs[r];
                    if (origCsrVals != NULL && nextVal == origCsrVals[r]) {
                        continue;
                    }
                    SFS_StorePtrSlot((void *)csrSaveAddrs[r], nextVal);
                }
            }
        }
        (void)SFS_FETCH_AND_ACQ_REL(&slice->flags,
                                    (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG |
                                                 HELIX_SFS_FLAG_DIRTY_OLD)));
    }
}

void scalanative_helix_oneshot_sfs_resume(void *sfs) {
    scalanative_helix_oneshot_sfs_resume_ex(sfs, 0U, NULL, NULL);
}

/* ============================================================================
 * Stage 3: Multi-shot continuation inline-payload StackFrameSlice bridge
 * Verified against nativelib/src/main/resources/scala-native/delimcc/setjmp.S
 * ============================================================================
 */

#if !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX) &&                         \
    (defined(__x86_64__) || defined(__aarch64__))
#define HELIX_MS_HAVE_JMPBUF_LAYOUT 1
#if defined(__x86_64__)
/* x86_64 SysV lh_jmp_buf (72 bytes):
 *   0: rip, 8: rbx, 16: rsp, 24: rbp, 32: r12, 40: r13, 48: r14, 56: r15. */
#define HELIX_MS_JMPBUF_SIZE ((size_t)72U)
#define HELIX_MS_JMPBUF_PC_OFFSET ((size_t)0U)
#define HELIX_MS_CSR_COUNT 6U
#define HELIX_MS_CSR_MASK ((uint16_t)0x003FU)
static const size_t kHelixMsCsrOffsets[HELIX_MS_CSR_COUNT] = {
    8U,  /* 0: rbx */
    24U, /* 1: rbp */
    32U, /* 2: r12 */
    40U, /* 3: r13 */
    48U, /* 4: r14 */
    56U  /* 5: r15 */
};
#else
/* AArch64 non-Windows lh_jmp_buf (192 bytes):
 *   0: x18, 8..80: x19..x28, 88: x29(fp), 96: x30(lr), 104: sp.
 * Exclude x30(lr) from topCsrValidMask so return address is never treated as a
 * relocatable GC root. */
#define HELIX_MS_JMPBUF_SIZE ((size_t)192U)
#define HELIX_MS_JMPBUF_PC_OFFSET ((size_t)96U)
#define HELIX_MS_CSR_COUNT 11U
#define HELIX_MS_CSR_MASK ((uint16_t)0x07FFU)
static const size_t kHelixMsCsrOffsets[HELIX_MS_CSR_COUNT] = {
    8U,  /* 0: x19 */
    16U, /* 1: x20 */
    24U, /* 2: x21 */
    32U, /* 3: x22 */
    40U, /* 4: x23 */
    48U, /* 5: x24 */
    56U, /* 6: x25 */
    64U, /* 7: x26 */
    72U, /* 8: x27 */
    80U, /* 9: x28 */
    88U  /* 10: x29 (fp) */
};
#endif
#else
#define HELIX_MS_HAVE_JMPBUF_LAYOUT 0
#endif

typedef struct HelixMsLookupCtx {
    const StackMapIndex *smIndex;
    bool sawUnknown;
} HelixMsLookupCtx;

static StackFrameLookupStatus helixMsStrictLookup(uintptr_t strippedIP,
                                                  SafepointFrameInfo *outInfo,
                                                  void *rawCtx) {
    HelixMsLookupCtx *lctx = (HelixMsLookupCtx *)rawCtx;
    StackFrameLookupStatus status =
        StackMap_Lookup(strippedIP, outInfo, (void *)lctx->smIndex);
    if (status == SFS_LOOKUP_UNKNOWN ||
        (status == SFS_LOOKUP_EXACT &&
         outInfo->mapOffset == REFMAP_UNKNOWN_OFFSET)) {
        lctx->sawUnknown = true;
    }
    return status;
}

bool HelixStackFrame_WalkMultishotSliceSTW(const HelixStackFrameState *st,
                                           StackFrameSlice *slice,
                                           bool relocate, HelixSfSlotFn slotFn,
                                           HelixSfFallbackFn fallbackFn,
                                           void *ctx,
                                           HelixSfWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL) {
        return false;
    }
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U ||
        (flags & SFS_STATE_MASK) != SFS_STATE_PUBLISHED ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }
    uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
    uint32_t payloadSize = (uint32_t)SFS_LOAD_RELAXED(&slice->payloadSizeBytes);
    uintptr_t payloadBase = StackFrameSlice_PayloadBase(slice);
    if (ip == (uintptr_t)0U || payloadSize == 0U ||
        payloadBase == (uintptr_t)0U) {
        return false;
    }

    HelixSfWalkCtx wctx;
    wctx.slotFn = slotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    HelixMsLookupCtx lctx;
    lctx.smIndex = &st->smIndex;
    lctx.sawUnknown = false;

    uint32_t framesWalked = 0U;
    ReferenceMapSlotBatchVisitor batchVis =
        (slotFn != NULL) ? helixSfBatchAdapter
                         : helixSfRejectNarrowOnlyBatchAdapter;
    ReferenceMapSlotVisitor slotVis =
        (slotFn != NULL) ? helixSfSlotAdapter : helixSfRejectNarrowOnlyAdapter;
    ReferenceMapDerivedObserver derVis =
        (slotFn != NULL) ? helixSfDerivedAdapter : NULL;
    int rc = relocate
                 ? StackSliceDelimccMultishot_RelocateSTW(
                       slice, st->smIndex.pool, st->smIndex.poolSize,
                       helixMsStrictLookup, &lctx, helixSfFallbackAdapter,
                       &wctx, slotVis, derVis, &wctx, &framesWalked)
                 : StackFrameSlice_ScanChainSTWBatch(
                       slice, st->smIndex.pool, st->smIndex.poolSize,
                       helixMsStrictLookup, &lctx, helixSfFallbackAdapter,
                       &wctx, batchVis, NULL, derVis, &wctx, &framesWalked);

    if (wctx.sawUnsupportedNarrow) {
        rc = REFMAP_ERR_FORMAT;
        wctx.fellBack = true;
    } else if (lctx.sawUnknown) {
        rc = REFMAP_ERR_UNKNOWN_IP;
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

size_t scalanative_helix_multishot_sfs_payload_offset(void) {
    return StackSliceDelimccMultishot_PayloadOffset(0U);
}

size_t scalanative_helix_multishot_sfs_buffer_size(size_t stackSize) {
    if (stackSize == 0U || stackSize > (size_t)UINT32_MAX) {
        return 0U;
    }
    return StackSliceDelimccMultishot_CalcBufferSize((uint32_t)stackSize, 0U);
}

bool scalanative_helix_multishot_sfs_capture(void *sfs, const void *payload,
                                             size_t stackSize,
                                             const void *jmpbuf,
                                             size_t jmpbufSize) {
#if HELIX_MS_HAVE_JMPBUF_LAYOUT
    if (sfs == NULL || payload == NULL || jmpbuf == NULL || stackSize == 0U ||
        stackSize > (size_t)UINT32_MAX || jmpbufSize < HELIX_MS_JMPBUF_SIZE) {
        return false;
    }
    const uint8_t *jb = (const uint8_t *)jmpbuf;
    uintptr_t resumeIP = 0U;
    memcpy(&resumeIP, jb + HELIX_MS_JMPBUF_PC_OFFSET, sizeof(resumeIP));
    if (SFS_StripCodePtr(resumeIP) == (uintptr_t)0U) {
        return false;
    }
    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    memset(csrSlots, 0, sizeof(csrSlots));
    for (uint32_t r = 0U; r < HELIX_MS_CSR_COUNT; ++r) {
        memcpy(&csrSlots[r], jb + kHelixMsCsrOffsets[r], sizeof(uintptr_t));
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    /* Single-owner fresh-buffer assumption: callers must invoke capture only on
     * a newly allocated, unshared BlobArray region before publishing it to any
     * other thread or GC root list. */
    uintptr_t capPayload = (uintptr_t)payload;
    uint32_t capSize = (uint32_t)stackSize;
    uintptr_t capIP = resumeIP;
    uint16_t capMask = HELIX_MS_CSR_MASK;
    uintptr_t capSlots[REFMAP_MAX_CSR_REGS];
    uint16_t capCsrAddrMask = 0U;
    uint32_t capCsrRelOffsets[REFMAP_MAX_CSR_REGS];
    memcpy(capSlots, csrSlots, sizeof(capSlots));
    memset(capCsrRelOffsets, 0, sizeof(capCsrRelOffsets));

    const HelixStackFrameState *st = HelixStackFrame_GetActiveState();
    if (st != NULL && st->smReady) {
        uintptr_t strippedBase = 0U;
        uint32_t strippedSize = 0U;
        uintptr_t strippedIP = 0U;
        uint16_t strippedMask = 0U;
        uintptr_t strippedSlots[REFMAP_MAX_CSR_REGS];
        uint16_t strippedAddrMask = 0U;
        uint32_t strippedRelOffsets[REFMAP_MAX_CSR_REGS];
        memset(strippedSlots, 0, sizeof(strippedSlots));
        memset(strippedRelOffsets, 0, sizeof(strippedRelOffsets));
        if (StackSliceDelimccMultishot_StripCShimFrames(
                (uintptr_t)payload, (uint32_t)stackSize, resumeIP,
                HELIX_MS_CSR_MASK, csrSlots, StackMap_Lookup,
                (void *)&st->smIndex, SFS_C_SHIM_MAX_FRAMES, &strippedBase,
                &strippedSize, &strippedIP, &strippedMask, strippedSlots,
                &strippedAddrMask, strippedRelOffsets)) {
            capPayload = strippedBase;
            capSize = strippedSize;
            capIP = strippedIP;
            capMask = strippedMask;
            memcpy(capSlots, strippedSlots, sizeof(capSlots));
            capCsrAddrMask = strippedAddrMask;
            memcpy(capCsrRelOffsets, strippedRelOffsets,
                   sizeof(capCsrRelOffsets));
        }
    }

    memset(slice, 0, sizeof(*slice));
    slice->strippedCsrAddrMask = capCsrAddrMask;
    memcpy(slice->strippedCsrRelOffsets, capCsrRelOffsets,
           sizeof(slice->strippedCsrRelOffsets));
    int rc = StackSliceDelimccMultishot_CaptureAfterMemcpy(
        slice, capPayload, capSize, capIP, capMask, capSlots, NULL, NULL, NULL);
    return (rc == REFMAP_OK);
#else
    (void)sfs;
    (void)payload;
    (void)stackSize;
    (void)jmpbuf;
    (void)jmpbufSize;
    return false;
#endif
}

bool scalanative_helix_multishot_sfs_begin_resume_copy(void *sfs,
                                                       const void **outPayload,
                                                       const void *origJmpbuf,
                                                       void *outJmpbuf,
                                                       size_t jmpbufSize) {
#if HELIX_MS_HAVE_JMPBUF_LAYOUT
    if (sfs == NULL || outPayload == NULL) {
        return false;
    }
    if (outJmpbuf != NULL && jmpbufSize < HELIX_MS_JMPBUF_SIZE) {
        return false;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U) {
        return false;
    }
    uintptr_t livePayload = (uintptr_t)0U;
    uintptr_t relocatedCsr[REFMAP_MAX_CSR_REGS];
    uint16_t relocatedMask = 0U;
    memset(relocatedCsr, 0, sizeof(relocatedCsr));

    int rc = SFS_ERR_BUSY;
    for (uint32_t attempt = 0U;; ++attempt) {
        rc = StackSliceDelimccMultishot_BeginResumeCopy(
            slice, &livePayload, relocatedCsr, REFMAP_MAX_CSR_REGS,
            &relocatedMask);
        if (rc != SFS_ERR_BUSY) {
            break;
        }
        if ((attempt & 63U) != 63U) {
            SFS_CPU_PAUSE();
        } else {
#if !defined(_WIN32)
            sched_yield();
#else
            SFS_CPU_PAUSE();
#endif
        }
    }
    if (rc != REFMAP_OK || livePayload == (uintptr_t)0U) {
        return false;
    }
    /* If C-shim frames were stripped on capture, rewind outPayload back to the
     * start of the full copied BlobArray payload so delimcc_multishot.c's
     * memcpy(target, src_payload, continuation->size) never reads past the
     * end of the BlobArray. */
    size_t expectedPayRel = StackSliceDelimccMultishot_PayloadOffset(0U);
    if (expectedPayRel != 0U && slice->payloadRef > (intptr_t)expectedPayRel) {
        size_t skip = (size_t)slice->payloadRef - expectedPayRel;
        if (livePayload > skip) {
            livePayload -= skip;
        }
    }
    if (outJmpbuf != NULL) {
        const uint8_t *orig = (const uint8_t *)origJmpbuf;
        uint8_t *dst = (uint8_t *)outJmpbuf;
        for (uint32_t r = 0U; r < HELIX_MS_CSR_COUNT; ++r) {
            if ((relocatedMask & (uint16_t)(1U << r)) != 0U) {
                uintptr_t nextVal = relocatedCsr[r];
                if (orig != NULL) {
                    uintptr_t origVal = 0U;
                    memcpy(&origVal, orig + kHelixMsCsrOffsets[r],
                           sizeof(origVal));
                    /* Preserve jmpbuf_fix() stack rebases (e.g., rbp/x29) for
                     * CSRs untouched by GC relocation: valid stackmaps never
                     * report frame pointers as GC roots, so only GC-relocated
                     * CSR values differ from origVal and get written back. */
                    if (nextVal == origVal) {
                        continue;
                    }
                }
                memcpy(dst + kHelixMsCsrOffsets[r], &nextVal, sizeof(nextVal));
            }
        }
    }
    *outPayload = (const void *)livePayload;
    return true;
#else
    (void)sfs;
    (void)outPayload;
    (void)origJmpbuf;
    (void)outJmpbuf;
    (void)jmpbufSize;
    return false;
#endif
}

bool scalanative_helix_multishot_sfs_validate_inline(
    const void *sfs, size_t expectedPayRel, uint32_t expectedPayloadSize) {
    if (sfs == NULL || expectedPayRel == 0U || expectedPayloadSize == 0U ||
        expectedPayRel > (size_t)INTPTR_MAX) {
        return false;
    }
    const StackFrameSlice *slice = (const StackFrameSlice *)sfs;
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U ||
        (flags & SFS_STATE_MASK) != SFS_STATE_PUBLISHED ||
        (flags & SFS_FLAG_IMMUTABLE) != 0U) {
        return false;
    }
    if (slice->payloadRef < (intptr_t)expectedPayRel ||
        slice->payloadSizeBytes == 0U) {
        return false;
    }
    size_t actualPayRel = (size_t)slice->payloadRef;
    size_t skip = actualPayRel - expectedPayRel;
    if (skip >= (size_t)expectedPayloadSize ||
        (size_t)slice->payloadSizeBytes != (size_t)expectedPayloadSize - skip) {
        return false;
    }
    return true;
}

void scalanative_helix_multishot_sfs_end_resume_copy(void *sfs) {
    if (sfs == NULL) {
        return;
    }
    (void)StackSliceDelimccMultishot_EndResumeCopy((StackFrameSlice *)sfs);
}

void HelixStackFrame_RegisterMultishotBlobResolver(HelixSfResolveBlobFn fn) {
    if (atomic_load_explicit(&g_multishotBlobResolver, memory_order_relaxed) !=
        fn) {
        atomic_store_explicit(&g_multishotBlobResolver, fn,
                              memory_order_release);
    }
}

void *HelixStackFrame_ResolveMultishotSliceForBlob(const void *blobPayload,
                                                   size_t byteLength) {
    if (blobPayload == NULL || byteLength == 0U) {
        return NULL;
    }
    HelixSfResolveBlobFn resolver =
        atomic_load_explicit(&g_multishotBlobResolver, memory_order_acquire);
    if (resolver == NULL) {
        return NULL;
    }
    return resolver(blobPayload, byteLength);
}

void scalanative_helix_multishot_register_blob_resolver(
    HelixSfResolveBlobFn fn) {
    HelixStackFrame_RegisterMultishotBlobResolver(fn);
}

typedef struct HelixSfRelocCtx {
    HelixSfForwardFn forwardFn;
    void *userCtx;
    uint32_t slotsVisited;
} HelixSfRelocCtx;

static void helixSfRelocSlotAdapter(void *slotPtr, int32_t location,
                                    bool isNarrow, bool isReg, void *rawCtx) {
    (void)location;
    (void)isReg;
    if (isNarrow || slotPtr == NULL) {
        return;
    }
    HelixSfRelocCtx *rctx = (HelixSfRelocCtx *)rawCtx;
    void *oldObj = (void *)SFS_LoadPtrSlot((const void *)slotPtr);
    if (oldObj != NULL) {
        void *newObj = rctx->forwardFn(oldObj, rctx->userCtx);
        if (newObj != oldObj) {
            SFS_StorePtrSlot(slotPtr, (uintptr_t)newObj);
        }
    }
    rctx->slotsVisited++;
}

bool HelixStackFrame_RelocateSliceSTW(const HelixStackFrameState *st,
                                      StackFrameSlice *slice,
                                      HelixSfForwardFn forwardFn, void *ctx,
                                      HelixSfWalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL || forwardFn == NULL) {
        if (outResult != NULL) {
            outResult->status = REFMAP_ERR_ARG;
        }
        return false;
    }

    HelixSfRelocCtx rctx;
    rctx.forwardFn = forwardFn;
    rctx.userCtx = ctx;
    rctx.slotsVisited = 0U;

    uint32_t framesWalked = 0U;
    int rc = StackFrameSlice_RelocateChainSTW(
        slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, NULL, NULL, helixSfRelocSlotAdapter, NULL, &rctx,
        &framesWalked);

    if (rc == REFMAP_OK && slice->strippedCsrAddrMask != 0U) {
        uintptr_t strippedBase = StackFrameSlice_PayloadBase(slice);
        uint32_t sliceFlags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
        if (strippedBase != (uintptr_t)0U &&
            (sliceFlags & SFS_FLAG_INLINE_PAYLOAD) != 0U) {
            size_t expectedPayRel =
                StackSliceDelimccMultishot_PayloadOffset(0U);
            if (expectedPayRel != 0U &&
                slice->payloadRef > (intptr_t)expectedPayRel) {
                size_t skip = (size_t)slice->payloadRef - expectedPayRel;
                if (strippedBase > skip) {
                    uintptr_t fullBase = strippedBase - skip;
                    size_t fullSize = (size_t)slice->payloadSizeBytes + skip;
                    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
                        uint16_t bit = (uint16_t)(1U << r);
                        if ((slice->strippedCsrAddrMask & bit) != 0U &&
                            (slice->topCsrValidMask & bit) != 0U) {
                            size_t off =
                                (size_t)slice->strippedCsrRelOffsets[r];
                            if (fullSize >= sizeof(uintptr_t) &&
                                off <= fullSize - sizeof(uintptr_t)) {
                                memcpy((uint8_t *)fullBase + off,
                                       &slice->topRegSaveSlots[r],
                                       sizeof(uintptr_t));
                            }
                        }
                    }
                }
            }
        }
    }

    if (outResult != NULL) {
        outResult->status = rc;
        outResult->framesWalked = framesWalked;
        outResult->slotsVisited = rctx.slotsVisited;
        outResult->fellBack = (rc != REFMAP_OK);
    }
    return (rc == REFMAP_OK);
}

#endif /* SCALANATIVE_HELIX_STACKFRAME */
