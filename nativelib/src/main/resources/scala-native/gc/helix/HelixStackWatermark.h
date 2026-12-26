#ifndef HELIX_STACK_WATERMARK_H
#define HELIX_STACK_WATERMARK_H

#include <stdbool.h>
#include <stdint.h>

#include "HelixRoots.h"

#if defined(SCALANATIVE_HELIX_STATEPOINT)

bool HelixPreciseRootList_Push(HelixPreciseRootList *list, void **slot,
                               uintptr_t origWord, Object *obj,
                               bool isDerived, void **baseSlot,
                               uintptr_t origBase);
// Adds all entries of `from`, or none when it returns false.
bool HelixPreciseRootList_Append(HelixPreciseRootList *list,
                                 const HelixPreciseRootList *from);

#if defined(__x86_64__)

typedef struct HelixWmPlannedTrap {
    uintptr_t *retSlot;
    uintptr_t origRet;
    uintptr_t frameSp;
} HelixWmPlannedTrap;

typedef bool (*HelixWmRetAddrPredicate)(uintptr_t retAddr, void *ctx);

bool HelixWm_IsEnabled(void);
bool HelixWm_IsEnabledFast(void);
uint64_t HelixWm_GetFullCycleGen(void);
void HelixWm_BumpFullCycleGen(void);
void HelixWm_RecordSkippedFrames(uint64_t frames);
void HelixWm_RecordTierHit(void);

void HelixWm_ClearCleanSuffix(HelixMutatorThread *thread);
uintptr_t HelixWm_DisarmThread(HelixMutatorThread *thread, bool fromThrow);
void HelixWm_ArmTrap(HelixMutatorThread *thread, uintptr_t *retSlot,
                     uintptr_t origRet, uintptr_t frameSp);
uint32_t HelixWm_FindExactFpTraps(HelixMutatorThread *thread,
                                  uintptr_t stackStart, uintptr_t stackEnd,
                                  uintptr_t smMin, uintptr_t smMax,
                                  HelixWmRetAddrPredicate isKnownRetAddr,
                                  void *predCtx, HelixWmPlannedTrap *outTraps,
                                  uint32_t maxTraps);

#endif // defined(__x86_64__)
#endif // defined(SCALANATIVE_HELIX_STATEPOINT)

#endif // HELIX_STACK_WATERMARK_H
