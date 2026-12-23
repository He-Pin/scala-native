/*
 * HelixStackFrameV2.c - Stage 1 bridge wiring StackFrameSlice v2,
 * StackMapAdapter, and CfiCsrExtractor into Helix root scanning.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "HelixStackFrameV2.h"

#if defined(SCALANATIVE_HELIX_STACKFRAME_V2)

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

static _Atomic(HelixSfv2VisitHandleChainFn) g_oneshotChainVisitor;

static bool parseStackMapWithCfi(HelixStackFrameV2State *st,
                                 const uint8_t *stackmapRaw,
                                 size_t stackmapSize,
                                 uintptr_t pieSlide) {
    if (st == NULL || stackmapRaw == NULL || stackmapSize == 0) {
        return false;
    }
    StackMapV2Options smOpts;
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
    int rc = StackMapV2_Parse(&st->smIndex, stackmapRaw, stackmapSize, &smOpts);
    if (rc != SMV2_OK) {
        st->smReady = false;
        return false;
    }
    st->pieSlide = pieSlide;
    st->smReady = true;
    return true;
}

bool HelixStackFrameV2_InitFromBuffers(HelixStackFrameV2State *st,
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
        HelixStackFrameV2_Destroy(st);
        return false;
    }
    return true;
}

void HelixStackFrameV2_Destroy(HelixStackFrameV2State *st) {
    if (st == NULL) {
        return;
    }
    if (st->smReady) {
        StackMapV2_Destroy(&st->smIndex);
    }
    if (st->cfiReady) {
        CfiCsrIndex_Destroy(&st->cfiIndex);
    }
    if (st->ehFrameOwned != NULL) {
        free(st->ehFrameOwned);
    }
    memset(st, 0, sizeof(*st));
}

StackFrameLookupStatus HelixStackFrameV2_Lookup(
    const HelixStackFrameV2State *st, uintptr_t runtimeIP,
    SafepointFrameInfo *outInfo) {
    if (st == NULL || !st->smReady || outInfo == NULL) {
        return SFS_LOOKUP_UNKNOWN;
    }
    return StackMapV2_LookupWithSlide(&st->smIndex, runtimeIP, st->pieSlide,
                                      outInfo);
}

#if defined(__APPLE__) && defined(__MACH__)
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <mach-o/loader.h>

bool HelixStackFrameV2_LoadSelf(HelixStackFrameV2State *st) {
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
    const uint8_t *smData = getsectiondata(
        (const struct mach_header_64 *)hdr, "__LLVM_STACKMAPS",
        "__llvm_stackmaps", &smSize);
    const uint8_t *ehData = getsectiondata(
        (const struct mach_header_64 *)hdr, "__TEXT", "__eh_frame", &ehSize);
#else
    const uint8_t *smData =
        getsectiondata(hdr, "__LLVM_STACKMAPS", "__llvm_stackmaps", &smSize);
    const uint8_t *ehData =
        getsectiondata(hdr, "__TEXT", "__eh_frame", &ehSize);
#endif
    if (smData == NULL || smSize == 0) {
        return false;
    }
    /* Subtract Mach-O slide to match StackMapV2_Lookup subtracting pieSlide
     * before invoking CfiCsrExtractor_TransitionHook (unsigned wrap-safe). */
    uint64_t ehVAddr =
        (ehData != NULL) ? (uint64_t)((uintptr_t)ehData - slide) : 0ULL;
    return HelixStackFrameV2_InitFromBuffers(st, smData, (size_t)smSize, ehData,
                                             (size_t)ehSize, ehVAddr, slide,
                                             CFI_ARCH_HOST);
}

#elif defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || \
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

static int helixSfv2PhdrCb(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size;
    uintptr_t *outBias = (uintptr_t *)data;
    if (info->dlpi_name == NULL || info->dlpi_name[0] == '\0') {
        *outBias = (uintptr_t)info->dlpi_addr;
        return 1;
    }
    return 0;
}

static uintptr_t helixSfv2QuerySlide(void) {
    uintptr_t bias = 0;
    dl_iterate_phdr(helixSfv2PhdrCb, &bias);
    return bias;
}

bool HelixStackFrameV2_LoadSelf(HelixStackFrameV2State *st) {
    if (st == NULL) {
        return false;
    }
    memset(st, 0, sizeof(*st));
    st->initialized = true;

    uintptr_t slide = helixSfv2QuerySlide();
    const uint8_t *smLinkerData = NULL;
    size_t smLinkerSize = 0;
    if (__start___llvm_stackmaps != NULL && __stop___llvm_stackmaps != NULL &&
        __stop___llvm_stackmaps > __start___llvm_stackmaps) {
        smLinkerData = __start___llvm_stackmaps;
        smLinkerSize =
            (size_t)(__stop___llvm_stackmaps - __start___llvm_stackmaps);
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
            if (shnum > 0 &&
                shnum <= (fsize - eh->e_shoff) / sizeof(Elf64_Shdr) &&
                shstrndx < shnum) {
                isPie = (eh->e_type == ET_DYN);
                const Elf64_Shdr *strSh = &sh[shstrndx];
                if (strSh->sh_type != SHT_NOBITS &&
                    strSh->sh_offset <= fsize &&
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
                    int n = sscanf(line, "%lx-%*lx %7s %lx %*s %*s %4095s",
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
        ok = HelixStackFrameV2_InitFromBuffers(st, smData, smSize, ehFileData,
                                               ehFileSize, ehVAddr, slide,
                                               CFI_ARCH_HOST);
    }
    if (mapped != MAP_FAILED) {
        munmap(mapped, fsize);
    }
    return ok;
}

#else

bool HelixStackFrameV2_LoadSelf(HelixStackFrameV2State *st) {
    if (st != NULL) {
        memset(st, 0, sizeof(*st));
        st->initialized = true;
    }
    return false;
}

#endif

typedef struct HelixSfv2WalkCtx {
    HelixSfv2SlotFn slotFn;
    HelixSfv2FallbackFn fallbackFn;
    void *userCtx;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
    bool sawUnsupportedNarrow;
} HelixSfv2WalkCtx;

static void helixSfv2SlotAdapter(void *slotPtr, int32_t location,
                                 bool isNarrow, bool isReg, void *rawCtx) {
    (void)location;
    (void)isReg;
    HelixSfv2WalkCtx *wctx = (HelixSfv2WalkCtx *)rawCtx;
    if (isNarrow) {
        /* Fail closed: HelixStatepoint expects full-width 64-bit slots. */
        wctx->sawUnsupportedNarrow = true;
        return;
    }
    if (wctx->slotFn != NULL && slotPtr != NULL) {
        wctx->slotFn((void **)slotPtr, false, NULL, wctx->userCtx);
        wctx->slotsVisited++;
    }
}

static void helixSfv2DerivedAdapter(void *derivedSlotPtr, void *baseSlotPtr,
                                    int32_t derivedLocation, bool derivedIsReg,
                                    int32_t baseLocation, bool baseIsReg,
                                    void *rawCtx) {
    (void)derivedLocation;
    (void)derivedIsReg;
    (void)baseLocation;
    (void)baseIsReg;
    HelixSfv2WalkCtx *wctx = (HelixSfv2WalkCtx *)rawCtx;
    if (wctx->slotFn != NULL && derivedSlotPtr != NULL) {
        wctx->slotFn((void **)derivedSlotPtr, true, (void **)baseSlotPtr,
                     wctx->userCtx);
        wctx->slotsVisited++;
    }
}

static int helixSfv2FallbackAdapter(uintptr_t curSp, uint32_t remainingBytes,
                                    uintptr_t curIP, void *rawCtx) {
    HelixSfv2WalkCtx *wctx = (HelixSfv2WalkCtx *)rawCtx;
    wctx->fallbackFrames++;
    wctx->fellBack = true;
    if (wctx->fallbackFn == NULL) {
        return -1;
    }
    return wctx->fallbackFn(curSp, remainingBytes, curIP, wctx->userCtx);
}

bool HelixStackFrameV2_WalkCarrierStackSTW(const HelixStackFrameV2State *st,
                                           uintptr_t curIP, uintptr_t curSp,
                                           uintptr_t stackEnd,
                                           HelixSfv2SlotFn slotFn,
                                           HelixSfv2FallbackFn fallbackFn,
                                           void *ctx,
                                           HelixSfv2WalkResult *outResult) {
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

    HelixSfv2WalkCtx wctx;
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
    int rc = StackFrameSlice_ScanChainSTW(
        &slice, st->smIndex.pool, st->smIndex.poolSize, StackMapV2_Lookup,
        (void *)&st->smIndex, helixSfv2FallbackAdapter, &wctx,
        helixSfv2SlotAdapter, helixSfv2DerivedAdapter, &wctx, &framesWalked);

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

void HelixStackFrameV2_RegisterOneshotChainVisitor(
    HelixSfv2VisitHandleChainFn fn) {
    if (atomic_load_explicit(&g_oneshotChainVisitor, memory_order_relaxed) !=
        fn) {
        atomic_store_explicit(&g_oneshotChainVisitor, fn, memory_order_release);
    }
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

bool HelixStackFrameV2_ConsumeDirtyForHandle(void *suspendedStackHandle,
                                             HelixSfv2DirtyPhase phase) {
    if (suspendedStackHandle == NULL) {
        return false;
    }
    HelixSfv2VisitHandleChainFn visitor =
        atomic_load_explicit(&g_oneshotChainVisitor, memory_order_acquire);
    if (visitor == NULL) {
        return false;
    }
    uint32_t phaseBit = (phase == HELIX_SFV2_DIRTY_OLD)
                            ? HELIX_SFS_FLAG_DIRTY_OLD
                            : HELIX_SFS_FLAG_DIRTY_YOUNG;
    return visitor(suspendedStackHandle, consumeSlicePhaseDirty, &phaseBit);
}

bool HelixStackFrameV2_WalkOneshotSliceSTW(
    const HelixStackFrameV2State *st, const StackFrameSlice *slice,
    uintptr_t guardPageAddr, size_t guardPageSize, HelixSfv2SlotFn slotFn,
    HelixSfv2FallbackFn fallbackFn, void *ctx, HelixSfv2WalkResult *outResult) {
    if (outResult != NULL) {
        memset(outResult, 0, sizeof(*outResult));
    }
    if (st == NULL || !st->smReady || slice == NULL ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }

    HelixSfv2WalkCtx wctx;
    wctx.slotFn = slotFn;
    wctx.fallbackFn = fallbackFn;
    wctx.userCtx = ctx;
    wctx.slotsVisited = 0;
    wctx.fallbackFrames = 0;
    wctx.fellBack = false;
    wctx.sawUnsupportedNarrow = false;

    HelixDelimccOneshotGuardCtx guardCtx;
    guardCtx.guardPageAddr = guardPageAddr;
    guardCtx.guardPageSize = (guardPageAddr != 0U) ? guardPageSize : 0U;
    guardCtx.innerFallbackFn = helixSfv2FallbackAdapter;
    guardCtx.innerFallbackCtx = &wctx;

    uint32_t framesWalked = 0;
    int rc = HelixDelimccOneshot_ScanSTW(
        slice, st->smIndex.pool, st->smIndex.poolSize, StackMapV2_Lookup,
        (void *)&st->smIndex, HelixDelimccOneshot_GuardSkippingFallback,
        &guardCtx, helixSfv2SlotAdapter, helixSfv2DerivedAdapter, &wctx,
        &framesWalked);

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
    HelixSfv2VisitHandleChainFn fn) {
    HelixStackFrameV2_RegisterOneshotChainVisitor(fn);
}

void *scalanative_helix_oneshot_sfs_create(void) {
    return (void *)HelixDelimccOneshot_Create();
}

void scalanative_helix_oneshot_sfs_destroy(void *sfs) {
    if (sfs == NULL) {
        return;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    (void)HelixDelimccOneshot_Resume(slice, NULL, 0U, NULL);
    (void)SFS_FETCH_AND_ACQ_REL(
        &slice->flags,
        (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD)));
    HelixDelimccOneshot_Destroy(slice);
}

bool scalanative_helix_oneshot_sfs_park(void *sfs, void *rawSp,
                                        size_t switchFrameBytes,
                                        void *stackBottom, void *returnIP,
                                        void *guardPage, size_t guardPageSize) {
    if (sfs == NULL || rawSp == NULL || returnIP == NULL) {
        return false;
    }
    uintptr_t adjustedTopSp = HelixDelimccOneshot_AdjustedTopSp(
        (uintptr_t)rawSp, switchFrameBytes, (uintptr_t)stackBottom);
    if (adjustedTopSp == 0U) {
        return false;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    /* Set both per-phase dirty bits before publishing so there is no window
     * where a published slice lacks independent Young/Old dirty state. */
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_STATE_MASK) != SFS_STATE_UNPUBLISHED ||
        (cur & SFS_FLAG_IMMUTABLE) != 0U) {
        return false;
    }
    (void)SFS_FETCH_OR_ACQ_REL(
        &slice->flags, HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD);
    size_t effGuardSize = (guardPage != NULL) ? guardPageSize : 0U;
    int rc = HelixDelimccOneshot_Park(
        slice, adjustedTopSp, (uintptr_t)stackBottom, (uintptr_t)returnIP, 0U,
        NULL, (uintptr_t)guardPage, effGuardSize, NULL, NULL, NULL);
    if (rc != REFMAP_OK) {
        if (rc != SFS_ERR_BUSY) {
            (void)SFS_FETCH_AND_ACQ_REL(
                &slice->flags,
                (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG |
                             HELIX_SFS_FLAG_DIRTY_OLD)));
        }
        return false;
    }
    return true;
}

void scalanative_helix_oneshot_sfs_resume(void *sfs) {
    if (sfs == NULL) {
        return;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    if (HelixDelimccOneshot_Resume(slice, NULL, 0U, NULL) == REFMAP_OK) {
        (void)SFS_FETCH_AND_ACQ_REL(
            &slice->flags,
            (uint32_t)(~(HELIX_SFS_FLAG_DIRTY_YOUNG |
                         HELIX_SFS_FLAG_DIRTY_OLD)));
    }
}

#endif /* SCALANATIVE_HELIX_STACKFRAME_V2 */
