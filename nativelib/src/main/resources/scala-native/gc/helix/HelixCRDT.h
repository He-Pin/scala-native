#ifndef HELIX_CRDT_H
#define HELIX_CRDT_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "HelixConstants.h"
#include "HelixBitmap.h"

// Global Cross-Region Discover Table (CRDT) for group-wise RSet discovery.
// Maps each 512-byte card to a 32-bit atomic integer storing up to two outgoing
// target region IDs (stored as regionId + 1 so 0 means empty).
// When more than two distinct target regions are discovered from a card, the
// entry transitions to HELIX_CRDT_OVERFLOW (0xFFFFFFFF, i.e., -1), signaling
// that the card must be thoroughly scanned during remembered-set building.
// Memory overhead: 4 bytes / 512 bytes = 0.78% of heap.

typedef struct HelixCRDT {
    _Atomic(uint32_t) *entries;
    size_t cardCount;
} HelixCRDT;

static inline size_t HelixCRDT_RequiredBytes(size_t cardCount) {
    return cardCount * sizeof(uint32_t);
}

static inline void HelixCRDT_Init(HelixCRDT *crdt, void *memory,
                                  size_t cardCount) {
    crdt->entries = (_Atomic(uint32_t) *)memory;
    crdt->cardCount = cardCount;
}

static inline void HelixCRDT_ClearCardRange(HelixCRDT *crdt, size_t startCard,
                                            size_t endCard) {
    if (crdt->entries == NULL)
        return;
    if (endCard > crdt->cardCount)
        endCard = crdt->cardCount;
    if (startCard >= endCard)
        return;
#if defined(HELIX_SIMD_ATOMIC_FALLBACK)
    for (size_t i = startCard; i < endCard; i++) {
        if (atomic_load_explicit(&crdt->entries[i], memory_order_relaxed) !=
            0U) {
            atomic_store_explicit(&crdt->entries[i], 0U, memory_order_relaxed);
        }
    }
#else
    HelixSimd_ClearIfDirtyRange((void *)(crdt->entries + startCard),
                                (endCard - startCard) * sizeof(uint32_t));
#endif
}

static inline void HelixCRDT_ClearAll(HelixCRDT *crdt) {
    if (crdt->entries != NULL && crdt->cardCount > 0) {
        HelixCRDT_ClearCardRange(crdt, 0U, crdt->cardCount);
    }
}

// Relative work weight of a `HELIX_CRDT_OVERFLOW` card (full 512B precise
// object-slot scan) vs a clean/2-lane CRDT entry (4B sequential SIMD check),
// shared by `OLD_BUILD_RSET` thread scaling and skew-oracle `workerMetrics`.
#define HELIX_CRDT_OVERFLOW_CARD_WEIGHT 64U

// Lock-free piggyback recording during concurrent marking.
// Records that card `cardIdx` holds an outgoing reference into
// `targetRegionId`.
// Returns `true` strictly on the unique atomic transition from a non-overflow
// state to `HELIX_CRDT_OVERFLOW` so callers can count overflowed cards exactly
// once with zero double-counting and zero hot-path RFO traffic on already-
// overflowed cards.
static inline bool HelixCRDT_Record(HelixCRDT *crdt, size_t cardIdx,
                                    uint32_t targetRegionId) {
    if (cardIdx >= crdt->cardCount)
        return false;

    _Atomic(uint32_t) *slot = &crdt->entries[cardIdx];

    // Region IDs beyond 16-bit capacity degrade cleanly to overflow (-1).
    if (targetRegionId >= HELIX_CRDT_MAX_REGIONS) {
        if (atomic_load_explicit(slot, memory_order_relaxed) ==
            HELIX_CRDT_OVERFLOW) {
            return false;
        }
        uint32_t prev = atomic_exchange_explicit(slot, HELIX_CRDT_OVERFLOW,
                                                 memory_order_relaxed);
        return prev != HELIX_CRDT_OVERFLOW;
    }

    uint16_t encoded = (uint16_t)(targetRegionId + 1U);
    uint32_t cur = atomic_load_explicit(slot, memory_order_relaxed);

    for (;;) {
        if (cur == HELIX_CRDT_OVERFLOW) {
            return false;
        }
        uint16_t lane0 = (uint16_t)(cur & 0xFFFFU);
        uint16_t lane1 = (uint16_t)(cur >> 16);

        // Deduplicate: two references to the same target region are stored
        // once.
        if (lane0 == encoded || lane1 == encoded) {
            return false;
        }

        uint32_t next;
        if (lane0 == HELIX_CRDT_LANE_EMPTY) {
            next = (uint32_t)encoded;
        } else if (lane1 == HELIX_CRDT_LANE_EMPTY) {
            next = (uint32_t)lane0 | ((uint32_t)encoded << 16);
        } else {
            // More than two distinct target regions -> mark overflow (-1).
            next = HELIX_CRDT_OVERFLOW;
        }

        if (atomic_compare_exchange_weak_explicit(
                slot, &cur, next, memory_order_relaxed, memory_order_relaxed)) {
            return next == HELIX_CRDT_OVERFLOW;
        }
    }
}

static inline uint32_t HelixCRDT_Load(const HelixCRDT *crdt, size_t cardIdx) {
    return atomic_load_explicit(&crdt->entries[cardIdx], memory_order_acquire);
}

static inline uint32_t HelixCRDT_LoadRelaxed(const HelixCRDT *crdt,
                                             size_t cardIdx) {
    return atomic_load_explicit(&crdt->entries[cardIdx], memory_order_relaxed);
}

#endif // HELIX_CRDT_H
