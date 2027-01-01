// =============================================================================
// Clean-Room Streaming HPROF 1.0.2 Binary Heap Snapshot Exporter (Apache-2.0)
// =============================================================================
#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixHeapDump.h"
#include "HelixCollector.h"
#include "HelixCollectorInternal.h"
#include "HelixHeapInternal.h"
#include "HelixObject.h"
#include "HelixRoots.h"
#include "HelixSynchronizer.h"
#include "shared/GCHooks.h"
#include "shared/Log.h"
#include "shared/ScalaNativeGC.h"
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>

#if defined(SCALANATIVE_GC_HELIX_NO_MMU)

bool HelixHeapDump_WriteHprof(HelixHeap *heap, const char *path,
                              uint32_t flags) {
    (void)heap;
    (void)path;
    (void)flags;
    return false;
}

void HelixHeapDump_MaybeDumpOnOom(HelixHeap *heap) { (void)heap; }
void HelixHeapDump_MaybeDumpOnOomEx(HelixHeap *heap, bool isStallTimeout) {
    (void)heap;
    (void)isStallTimeout;
}

#else // !defined(SCALANATIVE_GC_HELIX_NO_MMU)

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifndef _WIN32
#include <fcntl.h>
#include <unistd.h>
#endif

// =============================================================================
// HPROF 1.0.2 Wire Constants (Clean-Room Standard Binary Format)
// =============================================================================
#define HPROF_TAG_UTF8 ((uint8_t)0x01U)
#define HPROF_TAG_LOAD_CLASS ((uint8_t)0x02U)
#define HPROF_TAG_STACK_TRACE ((uint8_t)0x05U)
#define HPROF_TAG_HEAP_DUMP_SEGMENT ((uint8_t)0x1CU)
#define HPROF_TAG_HEAP_DUMP_END ((uint8_t)0x2CU)

#define HPROF_GC_ROOT_JNI_GLOBAL ((uint8_t)0x01U)
#define HPROF_GC_ROOT_JNI_LOCAL ((uint8_t)0x02U)
#define HPROF_GC_ROOT_JAVA_FRAME ((uint8_t)0x03U)
#define HPROF_GC_ROOT_THREAD_OBJ ((uint8_t)0x08U)
#define HPROF_GC_CLASS_DUMP ((uint8_t)0x20U)
#define HPROF_GC_INSTANCE_DUMP ((uint8_t)0x21U)
#define HPROF_GC_OBJECT_ARRAY_DUMP ((uint8_t)0x22U)
#define HPROF_GC_PRIMITIVE_ARRAY_DUMP ((uint8_t)0x23U)

#define HPROF_TYPE_OBJECT ((uint8_t)2U)
#define HPROF_TYPE_BOOLEAN ((uint8_t)4U)
#define HPROF_TYPE_CHAR ((uint8_t)5U)
#define HPROF_TYPE_FLOAT ((uint8_t)6U)
#define HPROF_TYPE_DOUBLE ((uint8_t)7U)
#define HPROF_TYPE_BYTE ((uint8_t)8U)
#define HPROF_TYPE_SHORT ((uint8_t)9U)
#define HPROF_TYPE_INT ((uint8_t)10U)
#define HPROF_TYPE_LONG ((uint8_t)11U)

// Synthetic disjoint ID tag namespaces (low 2 bits; real heap objects and
// RTTI structs are always >= 4-byte aligned with low 2 bits == 0b00):
//   0b01 -> HPROF_UTF8 string IDs
//   0b10 -> Synthetic thread / pin-forensics root object IDs
//   0b11 -> Synthetic class IDs (HelixMutatorThread, HelixPermanentPinRoot,
//   etc.)
#define HPROF_MAKE_UTF8_ID(seq) ((((uintptr_t)(seq)) << 2) | (uintptr_t)0x1U)
#define HPROF_MAKE_THREAD_OBJ_ID(seq)                                          \
    ((((uintptr_t)(seq)) << 2) | (uintptr_t)0x2U)
#define HPROF_MAKE_SYNTH_CLASS_ID(seq)                                         \
    ((((uintptr_t)(seq)) << 2) | (uintptr_t)0x3U)

#define HPROF_SYNTH_CLASS_THREAD HPROF_MAKE_SYNTH_CLASS_ID(1U)
#define HPROF_SYNTH_CLASS_PERM_PIN HPROF_MAKE_SYNTH_CLASS_ID(2U)
#define HPROF_SYNTH_CLASS_CYCLE_PIN HPROF_MAKE_SYNTH_CLASS_ID(3U)

#define HPROF_UTF8_REFERENT HPROF_MAKE_UTF8_ID(1U)
#define HPROF_UTF8_REF_OVERFLOW HPROF_MAKE_UTF8_ID(2U)
#define HPROF_UTF8_RAWPTR_OVERFLOW HPROF_MAKE_UTF8_ID(3U)
#define HPROF_UTF8_SYNTH_THREAD HPROF_MAKE_UTF8_ID(4U)
#define HPROF_UTF8_SYNTH_PERM_PIN HPROF_MAKE_UTF8_ID(5U)
#define HPROF_UTF8_SYNTH_CYCLE_PIN HPROF_MAKE_UTF8_ID(6U)
#define HPROF_UTF8_FIRST_DYNAMIC_SEQ 16U

#define HPROF_OBJ_PERM_PIN_THREAD HPROF_MAKE_THREAD_OBJ_ID(1U)
#define HPROF_OBJ_CYCLE_PIN_THREAD HPROF_MAKE_THREAD_OBJ_ID(2U)
#define HPROF_FIRST_MUTATOR_THREAD_OBJ_SEQ 4U

#define HPROF_SEG_BUF_CAP 16384U
#define HPROF_STREAM_CHUNK_BYTES 4096U
#define HPROF_STATIC_CLASS_CAP 8192U
#define HPROF_FIELD_UTF8_CAP 4096U
#define HPROF_ROOT_DEDUP_CAP 2048U
#define HPROF_MAX_OWN_FIELDS 512U
#define HPROF_MAX_HIERARCHY_DEPTH 64U

_Static_assert(HPROF_MAX_OWN_FIELDS <= 65535U,
               "HPROF CLASS_DUMP instanceFieldsCount is u2");
_Static_assert(((uint64_t)HPROF_MAX_HIERARCHY_DEPTH *
                (uint64_t)HPROF_MAX_OWN_FIELDS * sizeof(uintptr_t)) +
                       64ULL <
                   (uint64_t)UINT32_MAX,
               "Max HPROF INSTANCE_DUMP payload must fit in u4 segment length");

// =============================================================================
// Static BSS Scratch Storage (Serialized strictly under `gcCycleLock` + STW)
// Zero RSS page faults when heap dumps are unused, < 2 KiB C stack frame
// usage (safe on small virtual-thread stacks), and zero required `malloc`
// under OOM for up to 5,734 distinct classes (POSIX uses unbuffered fd I/O).
// =============================================================================
typedef struct HprofClassEntry {
    const Rtti *rtti;
    uint32_t serial;
    uintptr_t nameUtf8Id;
} HprofClassEntry;

typedef struct HprofFieldUtf8Entry {
    uint32_t key; // (byteOffset << 1) | isRawPtr; 0 = empty (offset >= 8)
    uintptr_t utf8Id;
} HprofFieldUtf8Entry;

typedef enum HprofFieldKind {
    HPROF_FIELD_REF = 0,
    HPROF_FIELD_RAWPTR = 1,
    HPROF_FIELD_REFERENT = 2
} HprofFieldKind;

typedef struct HprofFieldDesc {
    uint32_t byteOffset;
    uint8_t kind;
    bool isWide;
} HprofFieldDesc;

// On-demand HPROF scratch buffers allocated via `HelixFootprint_Calloc` right
// before acquiring STW in `hprofWriteBody` and released immediately after STW,
// keeping process `.bss` free of ~300 KiB of dormant heap-dump tables when no
// dump is triggered.
typedef struct HprofScratch {
    uint8_t segBuf[HPROF_SEG_BUF_CAP];
    uint8_t streamChunk[HPROF_STREAM_CHUNK_BYTES];
    HprofClassEntry staticClasses[HPROF_STATIC_CLASS_CAP];
    HprofFieldUtf8Entry fieldUtf8[HPROF_FIELD_UTF8_CAP];
    uintptr_t rootDedup[HPROF_ROOT_DEDUP_CAP];
    HprofFieldDesc ownFields[HPROF_MAX_OWN_FIELDS];
} HprofScratch;

static HprofScratch *s_hprofScratch = NULL;
#define s_hprofSegBuf (s_hprofScratch->segBuf)
#define s_hprofStreamChunk (s_hprofScratch->streamChunk)
#define s_hprofStaticClasses (s_hprofScratch->staticClasses)
#define s_hprofFieldUtf8 (s_hprofScratch->fieldUtf8)
#define s_hprofRootDedup (s_hprofScratch->rootDedup)
#define s_hprofOwnFields (s_hprofScratch->ownFields)

// =============================================================================
// Big-Endian Wire Writer & Buffered Segment Streamer
// =============================================================================
typedef struct HprofSink {
#ifdef _WIN32
    FILE *fp;
#else
    int fd;
#endif
} HprofSink;

typedef struct HprofWriter {
    HprofSink sink;
    bool failed;
    uint32_t segLen;
    uint32_t nextUtf8Seq;
    uint32_t nextClassSerial;

    // Class registry (uses `s_hprofStaticClasses` unless grown via calloc).
    HprofClassEntry *classes;
    size_t classCap;
    size_t classUsed;
    bool classesHeapOwned;
    bool classesTruncated;

    // Field-name UTF8 dedup count (stored in `s_hprofFieldUtf8`).
    size_t fieldUtf8Used;
} HprofWriter;

static bool hprofSinkOpen(HprofSink *sink, const char *path) {
#ifdef _WIN32
    sink->fp = fopen(path, "wb");
    if (sink->fp == NULL) {
        return false;
    }
    // Disable libc stdio heap buffering since s_hprofSegBuf /
    // s_hprofStreamChunk already batch all writes.
    (void)setvbuf(sink->fp, NULL, _IONBF, 0);
    return true;
#else
    int fd = -1;
    do {
        fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    } while (fd < 0 && errno == EINTR);
    sink->fd = fd;
    return fd >= 0;
#endif
}

static bool hprofSinkWriteAll(HprofSink *sink, const void *data, size_t len) {
#ifdef _WIN32
    return fwrite(data, 1U, len, sink->fp) == len;
#else
    const uint8_t *p = (const uint8_t *)data;
    size_t rem = len;
    while (rem > 0U) {
        ssize_t n = write(sink->fd, p, rem);
        if (n > 0) {
            p += (size_t)n;
            rem -= (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            return false;
        }
    }
    return true;
#endif
}

static bool hprofSinkClose(HprofSink *sink) {
#ifdef _WIN32
    bool ok = (fflush(sink->fp) == 0);
    if (fclose(sink->fp) != 0) {
        ok = false;
    }
    sink->fp = NULL;
    return ok;
#else
    int rc = close(sink->fd);
    sink->fd = -1;
    return rc == 0;
#endif
}

static inline void putBe16(uint8_t *dst, uint16_t v) {
    dst[0] = (uint8_t)(v >> 8);
    dst[1] = (uint8_t)v;
}

static inline void putBe32(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v >> 24);
    dst[1] = (uint8_t)(v >> 16);
    dst[2] = (uint8_t)(v >> 8);
    dst[3] = (uint8_t)v;
}

static inline void putBe64(uint8_t *dst, uint64_t v) {
    dst[0] = (uint8_t)(v >> 56);
    dst[1] = (uint8_t)(v >> 48);
    dst[2] = (uint8_t)(v >> 40);
    dst[3] = (uint8_t)(v >> 32);
    dst[4] = (uint8_t)(v >> 24);
    dst[5] = (uint8_t)(v >> 16);
    dst[6] = (uint8_t)(v >> 8);
    dst[7] = (uint8_t)v;
}

static inline void putBeId(uint8_t *dst, uintptr_t id) {
#if UINTPTR_MAX == UINT64_MAX
    putBe64(dst, (uint64_t)id);
#else
    putBe32(dst, (uint32_t)id);
#endif
}

static inline void hprofWriteRaw(HprofWriter *w, const void *data, size_t len) {
    if (w->failed || len == 0U) {
        return;
    }
    if (!hprofSinkWriteAll(&w->sink, data, len)) {
        w->failed = true;
    }
}

static void hprofWriteRecordHeader(HprofWriter *w, uint8_t tag,
                                   uint32_t bodyLen) {
    uint8_t hdr[9];
    hdr[0] = tag;
    putBe32(hdr + 1, 0U);
    putBe32(hdr + 5, bodyLen);
    hprofWriteRaw(w, hdr, sizeof(hdr));
}

static void hprofFlushSegment(HprofWriter *w) {
    if (w->failed || w->segLen == 0U) {
        w->segLen = 0U;
        return;
    }
    hprofWriteRecordHeader(w, HPROF_TAG_HEAP_DUMP_SEGMENT, w->segLen);
    hprofWriteRaw(w, s_hprofSegBuf, w->segLen);
    w->segLen = 0U;
}

static uint8_t *hprofSegReserve(HprofWriter *w, size_t needed) {
    if (w->failed || needed > HPROF_SEG_BUF_CAP) {
        return NULL;
    }
    if ((size_t)w->segLen + needed > HPROF_SEG_BUF_CAP) {
        hprofFlushSegment(w);
        if (w->failed) {
            return NULL;
        }
    }
    uint8_t *out = s_hprofSegBuf + w->segLen;
    w->segLen += (uint32_t)needed;
    return out;
}

static void hprofWriteUtf8Record(HprofWriter *w, uintptr_t id, const char *str,
                                 size_t len) {
    if (w->failed || len > (size_t)(UINT32_MAX - sizeof(uintptr_t))) {
        if (len > (size_t)(UINT32_MAX - sizeof(uintptr_t))) {
            w->failed = true;
        }
        return;
    }
    uint8_t idBuf[sizeof(uintptr_t)];
    putBeId(idBuf, id);
    hprofWriteRecordHeader(w, HPROF_TAG_UTF8,
                           (uint32_t)(sizeof(uintptr_t) + len));
    hprofWriteRaw(w, idBuf, sizeof(idBuf));
    hprofWriteRaw(w, str, len);
}

static void hprofWriteLoadClassRecord(HprofWriter *w, uint32_t serial,
                                      uintptr_t classObjId,
                                      uintptr_t nameUtf8Id) {
    uint8_t body[8U + 2U * sizeof(uintptr_t)];
    uint8_t *p = body;
    putBe32(p, serial);
    p += 4U;
    putBeId(p, classObjId);
    p += sizeof(uintptr_t);
    putBe32(p, 0U); // stackTraceSerial
    p += 4U;
    putBeId(p, nameUtf8Id);
    hprofWriteRecordHeader(w, HPROF_TAG_LOAD_CLASS, (uint32_t)sizeof(body));
    hprofWriteRaw(w, body, sizeof(body));
}

static void hprofWriteEmptyStackTraceRecord(HprofWriter *w) {
    uint8_t body[12];
    putBe32(body + 0, 0U);
    putBe32(body + 4, 0U);
    putBe32(body + 8, 0U);
    hprofWriteRecordHeader(w, HPROF_TAG_STACK_TRACE, (uint32_t)sizeof(body));
    hprofWriteRaw(w, body, sizeof(body));
}

static uint64_t hprofWallClockMs(void) {
    time_t now = time(NULL);
    return (now > (time_t)0) ? ((uint64_t)now * 1000ULL) : 0ULL;
}

// =============================================================================
// Class Table, Lineage & Exact Delta-Field Decomposition
// =============================================================================
// Public-domain MurmurHash3 64-bit finalizer (Austin Appleby).
static size_t hprofHashPtr(uintptr_t p) {
    uint64_t x = (uint64_t)p;
    x ^= x >> 33;
    x *= 0xFF51AFD7ED558CCDULL;
    x ^= x >> 33;
    return (size_t)x;
}

static const Rtti *hprofRttiSuperclass(const Rtti *rtti) {
    if (rtti == NULL || rtti->superclassCount <= 0) {
        return NULL;
    }
    int32_t idx = rtti->superclassCount - 1;
    const Rtti *sup = NULL;
    if (idx < SCALANATIVE_RTTI_LINEAGE_SIZE) {
        sup = rtti->lineage[idx];
    } else {
        void **chunk = rtti->nextLineage;
        idx -= SCALANATIVE_RTTI_LINEAGE_SIZE;
        uint32_t hops = 0U;
        while (chunk != NULL && idx >= SCALANATIVE_RTTI_LINEAGE_SIZE &&
               hops < HPROF_MAX_HIERARCHY_DEPTH) {
            chunk = (void **)chunk[SCALANATIVE_RTTI_LINEAGE_SIZE];
            idx -= SCALANATIVE_RTTI_LINEAGE_SIZE;
            hops++;
        }
        if (chunk != NULL && idx >= 0 && idx < SCALANATIVE_RTTI_LINEAGE_SIZE) {
            sup = (const Rtti *)chunk[idx];
        }
    }
    if (sup == NULL || sup == rtti ||
        sup->superclassCount >= rtti->superclassCount) {
        return NULL;
    }
    return sup;
}

static bool hprofGrowClassTable(HprofWriter *w) {
    size_t newCap = w->classCap * 2U;
    if (newCap <= w->classCap ||
        newCap > (SIZE_MAX / sizeof(HprofClassEntry))) {
        return false;
    }
    HprofClassEntry *next = (HprofClassEntry *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, newCap, sizeof(HprofClassEntry));
    if (next == NULL) {
        return false;
    }
    size_t mask = newCap - 1U;
    for (size_t i = 0U; i < w->classCap; i++) {
        if (w->classes[i].rtti == NULL) {
            continue;
        }
        size_t idx = hprofHashPtr((uintptr_t)w->classes[i].rtti) & mask;
        while (next[idx].rtti != NULL) {
            idx = (idx + 1U) & mask;
        }
        next[idx] = w->classes[i];
    }
    if (w->classesHeapOwned) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, w->classes,
                            w->classCap * sizeof(HprofClassEntry));
    }
    w->classes = next;
    w->classCap = newCap;
    w->classesHeapOwned = true;
    return true;
}

static bool hprofHasClass(const HprofWriter *w, const Rtti *rtti) {
    if (rtti == NULL) {
        return false;
    }
    size_t mask = w->classCap - 1U;
    size_t idx = hprofHashPtr((uintptr_t)rtti) & mask;
    for (size_t probes = 0U; probes < w->classCap; probes++) {
        const Rtti *cur = w->classes[idx].rtti;
        if (cur == rtti) {
            return true;
        }
        if (cur == NULL) {
            return false;
        }
        idx = (idx + 1U) & mask;
    }
    return false;
}

static void hprofRegisterSingleClass(HprofWriter *w, const Rtti *rtti) {
    if (rtti == NULL) {
        return;
    }
    size_t mask = w->classCap - 1U;
    size_t idx = hprofHashPtr((uintptr_t)rtti) & mask;
    for (size_t probes = 0U; probes < w->classCap; probes++) {
        if (w->classes[idx].rtti == rtti) {
            return;
        }
        if (w->classes[idx].rtti == NULL) {
            break;
        }
        idx = (idx + 1U) & mask;
    }
    if (UNLIKELY((w->classUsed + 1U) * 10U >= w->classCap * 7U)) {
        if (!hprofGrowClassTable(w)) {
            if (w->classUsed + 1U >= w->classCap) {
                w->classesTruncated = true;
                return;
            }
        }
        mask = w->classCap - 1U;
        idx = hprofHashPtr((uintptr_t)rtti) & mask;
        for (size_t probes = 0U; probes < w->classCap; probes++) {
            if (w->classes[idx].rtti == rtti) {
                return;
            }
            if (w->classes[idx].rtti == NULL) {
                break;
            }
            idx = (idx + 1U) & mask;
        }
        if (w->classes[idx].rtti != NULL) {
            w->classesTruncated = true;
            return;
        }
    }
    w->classes[idx].rtti = rtti;
    w->classes[idx].serial = ++w->nextClassSerial;
    w->classes[idx].nameUtf8Id = HPROF_MAKE_UTF8_ID(w->nextUtf8Seq++);
    w->classUsed++;
}

// Single shared superclass predicate used by BOTH `hprofEmitClassDump` and
// `hprofEmitInstance` so HPROF `superClassObjectId` links and INSTANCE_DUMP
// packed field byte lengths are mathematically guaranteed to agree at every
// depth and even under extreme-OOM class-table truncation.
static const Rtti *hprofRegisteredSuperclass(const HprofWriter *w,
                                             const Rtti *rtti) {
    if (rtti == NULL ||
        rtti->superclassCount >= (int32_t)HPROF_MAX_HIERARCHY_DEPTH) {
        return NULL;
    }
    const Rtti *sup = hprofRttiSuperclass(rtti);
    if (sup == NULL || !hprofHasClass(w, sup)) {
        return NULL;
    }
    return sup;
}

static void hprofRegisterClassChain(HprofWriter *w, const Rtti *rtti) {
    const Rtti *cur = rtti;
    for (uint32_t depth = 0U; cur != NULL && depth < HPROF_MAX_HIERARCHY_DEPTH;
         depth++) {
        hprofRegisterSingleClass(w, cur);
        if (cur->superclassCount >= (int32_t)HPROF_MAX_HIERARCHY_DEPTH) {
            break;
        }
        cur = hprofRttiSuperclass(cur);
    }
}

static size_t hprofFormatClassName(const Rtti *rtti, char *buf, size_t bufCap,
                                   bool slashNotation) {
    if (bufCap == 0U) {
        return 0U;
    }
    if (rtti == NULL) {
        int n = snprintf(buf, bufCap, "<null-rtti>");
        return (n > 0 && (size_t)n < bufCap) ? (size_t)n : (bufCap - 1U);
    }
    const StringObject *name = rtti->rt.name;
    if (name != NULL && name->value != NULL && name->count > 0 &&
        name->offset >= 0 && name->value->length >= 0 &&
        (size_t)name->offset + (size_t)name->count <=
            (size_t)name->value->length) {
        size_t outLen = (size_t)name->count;
        if (outLen >= bufCap) {
            outLen = bufCap - 1U;
        }
        if (name->coder == STRING_CODER_LATIN1) {
            const uint8_t *bytes = ((const ByteArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint8_t ch = bytes[(size_t)name->offset + i];
                char c = (ch >= 0x20U && ch <= 0x7EU) ? (char)ch : '?';
                if (slashNotation && c == '.') {
                    c = '/';
                }
                buf[i] = c;
            }
        } else {
            const uint16_t *chars = ((const CharArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint16_t ch = chars[(size_t)name->offset + i];
                char c = (ch >= 0x20U && ch <= 0x7EU) ? (char)ch : '?';
                if (slashNotation && c == '.') {
                    c = '/';
                }
                buf[i] = c;
            }
        }
        buf[outLen] = '\0';
        return outLen;
    }
    int n = snprintf(buf, bufCap, "helix/rtti_0x%llx",
                     (unsigned long long)(uintptr_t)rtti);
    return (n > 0 && (size_t)n < bufCap) ? (size_t)n : (bufCap - 1U);
}

static size_t hprofInstanceShallowSize(const Rtti *rtti) {
    size_t raw = (rtti != NULL && rtti->size > (int32_t)sizeof(ObjectHeader))
                     ? (size_t)rtti->size
                     : sizeof(ObjectHeader);
    return Helix_AlignUp(raw, HELIX_ALLOC_ALIGNMENT);
}

static bool hprofOffsetsContains(const int32_t *offsets, bool section2,
                                 uint32_t targetByteOff) {
    if (offsets == NULL) {
        return false;
    }
    int i = 0;
    if (!section2) {
        while (offsets[i] != LAST_FIELD_OFFSET) {
            uint32_t off = (uint32_t)(offsets[i] & ~HELIX_REF_OFFSET_WIDE_BIT);
            if (off == targetByteOff) {
                return true;
            }
            i++;
        }
        return false;
    }
    while (offsets[i] != LAST_FIELD_OFFSET) {
        i++;
    }
    for (i++; offsets[i] != LAST_FIELD_OFFSET; i++) {
        uint32_t off = (uint32_t)(offsets[i] & ~HELIX_REF_OFFSET_WIDE_BIT);
        if (off == targetByteOff) {
            return true;
        }
    }
    return false;
}

// Compute the EXACT list of fields declared directly by `rtti` (excluding
// fields inherited from `super(rtti)`). Both `CLASS_DUMP` and `INSTANCE_DUMP`
// use this single function so HPROF field counts, order, and payload byte
// lengths match 100% byte-for-byte.
static size_t hprofCollectOwnFields(const Rtti *rtti, HprofFieldDesc *out,
                                    size_t maxOut) {
    if (rtti == NULL || Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY) ||
        Rtti_HasFlag(rtti, RTTI_FLAG_IS_INTERFACE)) {
        return 0U;
    }
    size_t count = 0U;
    const Rtti *sup = hprofRttiSuperclass(rtti);
    const int32_t *supOffsets =
        (sup != NULL && !Rtti_HasFlag(sup, RTTI_FLAG_IS_ARRAY) &&
         !Rtti_HasFlag(sup, RTTI_FLAG_IS_INTERFACE))
            ? sup->refFieldOffsets
            : NULL;
    size_t objSize = hprofInstanceShallowSize(rtti);
    const int32_t *offsets = rtti->refFieldOffsets;

    // 1. Own precise reference fields (section 1 of refFieldOffsets).
    if (offsets != NULL) {
        int i = 0;
        for (; offsets[i] != LAST_FIELD_OFFSET; i++) {
            int32_t raw = offsets[i];
            bool isWide = (raw & HELIX_REF_OFFSET_WIDE_BIT) != 0;
            uint32_t off = (uint32_t)(raw & ~HELIX_REF_OFFSET_WIDE_BIT);
            size_t slotSz = isWide ? sizeof(uintptr_t) : sizeof(HelixRef_t);
            if ((size_t)off + slotSz > objSize) {
                continue;
            }
            if (supOffsets != NULL &&
                hprofOffsetsContains(supOffsets, false, off)) {
                continue;
            }
            if (count < maxOut) {
                out[count].byteOffset = off;
                out[count].kind = (uint8_t)HPROF_FIELD_REF;
                out[count].isWide = isWide;
                count++;
            }
        }
        // 2. Own conservative raw-pointer fields (section 2, e.g. BoxedPtr).
        for (i++; offsets[i] != LAST_FIELD_OFFSET; i++) {
            int32_t raw = offsets[i];
            if (raw < 0) {
                continue;
            }
            uint32_t off = (uint32_t)raw;
            if ((size_t)off + sizeof(uintptr_t) > objSize) {
                continue;
            }
            if (hprofOffsetsContains(offsets, false, off)) {
                continue;
            }
            if (supOffsets != NULL &&
                hprofOffsetsContains(supOffsets, true, off)) {
                continue;
            }
            if (count < maxOut) {
                out[count].byteOffset = off;
                out[count].kind = (uint8_t)HPROF_FIELD_RAWPTR;
                out[count].isWide = true;
                count++;
            }
        }
    }

    // 3. `ReferenceObject.referent` declared once on the topmost Reference
    //    ancestor in the class lineage (not listed in `refFieldOffsets`).
    //    `isWide = false` selects standard `HelixRef_t` slot width (32-bit
    //    decoded under compressed refs, 64-bit under uncompressed LP64).
    if (Rtti_ReferenceKind(rtti) != 0 &&
        (sup == NULL || Rtti_ReferenceKind(sup) == 0)) {
        uint32_t refOff = (uint32_t)offsetof(ReferenceObject, referent);
        if ((size_t)refOff + sizeof(HelixRef_t) <= objSize &&
            !hprofOffsetsContains(offsets, false, refOff) &&
            !hprofOffsetsContains(offsets, true, refOff) && count < maxOut) {
            out[count].byteOffset = refOff;
            out[count].kind = (uint8_t)HPROF_FIELD_REFERENT;
            out[count].isWide = false;
            count++;
        }
    }
    return count;
}

static uintptr_t hprofInternFieldUtf8(HprofWriter *w, const HprofFieldDesc *fd,
                                      bool allowEmit) {
    if (fd->kind == (uint8_t)HPROF_FIELD_REFERENT) {
        return HPROF_UTF8_REFERENT;
    }
    bool isRaw = (fd->kind == (uint8_t)HPROF_FIELD_RAWPTR);
    if (fd->byteOffset == 0U || fd->byteOffset > 0x3FFFFFFFU) {
        return isRaw ? HPROF_UTF8_RAWPTR_OVERFLOW : HPROF_UTF8_REF_OVERFLOW;
    }
    uint32_t key = (fd->byteOffset << 1) | (isRaw ? 1U : 0U);
    size_t mask = HPROF_FIELD_UTF8_CAP - 1U;
    size_t idx = hprofHashPtr((uintptr_t)key) & mask;
    for (size_t probes = 0U; probes < HPROF_FIELD_UTF8_CAP; probes++) {
        if (s_hprofFieldUtf8[idx].key == key) {
            return s_hprofFieldUtf8[idx].utf8Id;
        }
        if (s_hprofFieldUtf8[idx].key == 0U) {
            if (!allowEmit ||
                (w->fieldUtf8Used + 1U) * 10U >= HPROF_FIELD_UTF8_CAP * 7U) {
                return isRaw ? HPROF_UTF8_RAWPTR_OVERFLOW
                             : HPROF_UTF8_REF_OVERFLOW;
            }
            uintptr_t uid = HPROF_MAKE_UTF8_ID(w->nextUtf8Seq++);
            s_hprofFieldUtf8[idx].key = key;
            s_hprofFieldUtf8[idx].utf8Id = uid;
            w->fieldUtf8Used++;
            char name[32];
            int n = snprintf(name, sizeof(name), "%s_%u",
                             isRaw ? "rawptr" : "ref", fd->byteOffset);
            if (n > 0 && (size_t)n < sizeof(name)) {
                hprofWriteUtf8Record(w, uid, name, (size_t)n);
            }
            return uid;
        }
        idx = (idx + 1U) & mask;
    }
    return isRaw ? HPROF_UTF8_RAWPTR_OVERFLOW : HPROF_UTF8_REF_OVERFLOW;
}

// =============================================================================
// STW Heap Object Membership & Traversal (Read-Only on Region Metadata)
// =============================================================================
typedef bool (*HprofObjVisitFn)(Object *obj, uintptr_t header, uint32_t rIdx,
                                void *ctx);

// Strictly read-only wrt `HprofWriter` (`const HprofWriter *w`): never emits
// bytes or flushes `s_hprofSegBuf`, so callers holding a reserved buffer
// pointer across resolution cannot have their pointer invalidated.
static bool hprofIsEmittedObject(HelixHeap *heap, uint32_t committed,
                                 bool useLivePreTams, const HprofWriter *w,
                                 Object *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return false;
    }
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return false;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= committed) {
        return false;
    }
    const HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        return false;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (addr < base || addr >= top) {
        return false;
    }
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
    size_t g = HelixHeap_GranuleIndex(heap, addr);
    if (st == HELIX_REGION_HUMONGOUS_START) {
        if (addr != base || !HelixBitmap_Test(&heap->allocBitmap, g)) {
            return false;
        }
        if (useLivePreTams && base < tams &&
            !HelixBitmap_Test(&heap->liveBitmap, g)) {
            return false;
        }
    } else if (useLivePreTams && addr < tams) {
        if (!HelixBitmap_Test(&heap->liveBitmap, g)) {
            return false;
        }
    } else {
        if (!HelixHeap_IsValidRetiredObjectStart(heap, rIdx, obj)) {
            return false;
        }
    }
    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
    if (h == 0U || HelixObject_IsForwardedWord(h)) {
        return false;
    }
    return hprofHasClass(w, HelixObject_RttiFromHeader(h));
}

static uintptr_t hprofResolveSlotTargetId(HelixHeap *heap, uint32_t committed,
                                          bool useLivePreTams,
                                          const HprofWriter *w, uintptr_t val) {
    if (val == 0U) {
        return 0U;
    }
    if (HelixHeap_ContainsAddr(heap, val)) {
        Object *obj = (Object *)val;
        if (hprofIsEmittedObject(heap, committed, useLivePreTams, w, obj)) {
            return val;
        }
        return 0U;
    }
    // Preserve edges to emitted static `java.lang.Class` RTTI objects.
    if (hprofHasClass(w, (const Rtti *)val)) {
        return val;
    }
    return 0U;
}

static void hprofWalkAnchorRange(HelixHeap *heap, uint32_t rIdx, uintptr_t base,
                                 uintptr_t preEnd, uintptr_t top,
                                 HprofObjVisitFn cb, void *ctx) {
    size_t gMin = HelixHeap_GranuleIndex(heap, base);
    size_t gStart = HelixHeap_GranuleIndex(heap, preEnd);
    size_t gEnd = HelixHeap_GranuleIndex(heap, top);
    size_t gCur = gStart;
    size_t anchor = 0U;
    if (gStart > gMin && HelixBitmap_FindPrevSet(&heap->allocBitmap, gMin,
                                                 gStart - 1U, &anchor)) {
        size_t nextAnchor = gEnd;
        (void)HelixBitmap_FindNextSet(&heap->allocBitmap, gStart, gEnd,
                                      &nextAnchor);
        uintptr_t sliceEnd = HelixHeap_AddrForGranule(heap, nextAnchor);
        if (sliceEnd > top) {
            sliceEnd = top;
        }
        uintptr_t cur = HelixHeap_AddrForGranule(heap, anchor);
        while (cur < sliceEnd) {
            Object *curObj = (Object *)cur;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0U) {
                break;
            }
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                if (!HelixHeap_ContainsPtr(heap, fwd)) {
                    break;
                }
                uintptr_t fh = HelixObject_LoadHeaderRelaxed(fwd);
                if (fh == 0U || HelixObject_IsForwardedWord(fh)) {
                    break;
                }
                size_t fsz = HelixObject_SizeFromHeader(fwd, fh);
                if (fsz < sizeof(ObjectHeader)) {
                    break;
                }
                cur += fsz;
                continue;
            }
            size_t sz = HelixObject_SizeFromHeader(curObj, h);
            if (sz < sizeof(ObjectHeader)) {
                break;
            }
            if (cur >= preEnd && !cb(curObj, h, rIdx, ctx)) {
                return;
            }
            cur += sz;
        }
        // Advance past `[gStart, nextAnchor)` so any forward-sibling
        // `allocBitmap` bits materialized by `hprofIsEmittedObject` during the
        // straddling slice walk cannot be rediscovered and emitted twice.
        gCur = nextAnchor;
    }
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &anchor)) {
        size_t nextAnchor = gEnd;
        (void)HelixBitmap_FindNextSet(&heap->allocBitmap, anchor + 1U, gEnd,
                                      &nextAnchor);
        uintptr_t sliceEnd = HelixHeap_AddrForGranule(heap, nextAnchor);
        if (sliceEnd > top) {
            sliceEnd = top;
        }
        uintptr_t cur = HelixHeap_AddrForGranule(heap, anchor);
        while (cur < sliceEnd) {
            Object *curObj = (Object *)cur;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0U) {
                break;
            }
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                if (!HelixHeap_ContainsPtr(heap, fwd)) {
                    break;
                }
                uintptr_t fh = HelixObject_LoadHeaderRelaxed(fwd);
                if (fh == 0U || HelixObject_IsForwardedWord(fh)) {
                    break;
                }
                size_t fsz = HelixObject_SizeFromHeader(fwd, fh);
                if (fsz < sizeof(ObjectHeader)) {
                    break;
                }
                cur += fsz;
                continue;
            }
            size_t sz = HelixObject_SizeFromHeader(curObj, h);
            if (sz < sizeof(ObjectHeader)) {
                break;
            }
            if (cur >= preEnd && !cb(curObj, h, rIdx, ctx)) {
                return;
            }
            cur += sz;
        }
        gCur = nextAnchor;
    }
}

static HELIX_COLD void hprofWalkRegionObjects(HelixHeap *heap, uint32_t rIdx,
                                              bool useLivePreTams,
                                              HprofObjVisitFn cb, void *ctx) {
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        return;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (top <= base) {
        return;
    }
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
    if (st == HELIX_REGION_HUMONGOUS_START) {
        size_t hg = HelixHeap_GranuleIndex(heap, base);
        if (!HelixBitmap_Test(&heap->allocBitmap, hg)) {
            return;
        }
        if (useLivePreTams && base < tams &&
            !HelixBitmap_Test(&heap->liveBitmap, hg)) {
            return;
        }
        Object *hObj = (Object *)base;
        uintptr_t h = HelixObject_LoadHeaderRelaxed(hObj);
        if (h != 0U && !HelixObject_IsForwardedWord(h)) {
            if (!cb(hObj, h, rIdx, ctx)) {
                return;
            }
        }
        return;
    }

    uintptr_t preEnd = useLivePreTams ? (top < tams ? top : tams) : base;
    if (preEnd < base) {
        preEnd = base;
    }
    if (preEnd > base) {
        size_t gCur = HelixHeap_GranuleIndex(heap, base);
        size_t gPreEnd = HelixHeap_GranuleIndex(heap, preEnd);
        size_t found = 0U;
        while (
            HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gPreEnd, &found)) {
            uintptr_t addr = HelixHeap_AddrForGranule(heap, found);
            if (addr >= top) {
                break;
            }
            Object *obj = (Object *)addr;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (h != 0U && !HelixObject_IsForwardedWord(h)) {
                if (!cb(obj, h, rIdx, ctx)) {
                    return;
                }
            }
            gCur = found + 1U;
        }
    }

    if (preEnd < top) {
        uint8_t bmState =
            atomic_load_explicit(&r->bitmapState, memory_order_acquire);
        if (bmState == HELIX_BM_FULL) {
            size_t gCur = HelixHeap_GranuleIndex(heap, preEnd);
            size_t gEnd = HelixHeap_GranuleIndex(heap, top);
            size_t found = 0U;
            while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                           &found)) {
                uintptr_t addr = HelixHeap_AddrForGranule(heap, found);
                if (addr >= top) {
                    break;
                }
                Object *obj = (Object *)addr;
                uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                if (h != 0U && !HelixObject_IsForwardedWord(h)) {
                    if (!cb(obj, h, rIdx, ctx)) {
                        return;
                    }
                }
                gCur = found + 1U;
            }
        } else {
            hprofWalkAnchorRange(heap, rIdx, base, preEnd, top, cb, ctx);
        }
    }
}

static bool hprofDiscoverClassCb(Object *obj, uintptr_t header, uint32_t rIdx,
                                 void *rawCtx) {
    (void)obj;
    (void)rIdx;
    HprofWriter *w = (HprofWriter *)rawCtx;
    hprofRegisterClassChain(w, HelixObject_RttiFromHeader(header));
    return !w->failed;
}

// =============================================================================
// Sub-Record Emitters (CLASS_DUMP, ROOT_*, INSTANCE_DUMP, ARRAY_DUMP)
// =============================================================================
static void hprofEmitSynthClassDump(HprofWriter *w, uintptr_t classObjId) {
    size_t sz = 1U + 7U * sizeof(uintptr_t) + 14U;
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_CLASS_DUMP;
    putBeId(p, classObjId);
    p += sizeof(uintptr_t);
    putBe32(p, 0U); // stackTraceSerial
    p += 4U;
    putBeId(p, 0U); // superClassObjectId
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // classLoaderObjectId
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // signersObjectId
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // protectionDomainObjectId
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // reserved1
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // reserved2
    p += sizeof(uintptr_t);
    putBe32(p, 0U); // instanceSize (synthetic root anchor)
    p += 4U;
    putBe16(p, 0U); // constantPoolSize
    p += 2U;
    putBe16(p, 0U); // staticFieldsCount
    p += 2U;
    putBe16(p, 0U); // instanceFieldsCount
}

static void hprofEmitClassDump(HprofWriter *w, const Rtti *rtti) {
    const Rtti *sup = hprofRegisteredSuperclass(w, rtti);
    uintptr_t supId = (sup != NULL) ? (uintptr_t)sup : 0U;
    size_t ownCount =
        hprofCollectOwnFields(rtti, s_hprofOwnFields, HPROF_MAX_OWN_FIELDS);
    uint32_t instSize = Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)
                            ? 0U
                            : (uint32_t)hprofInstanceShallowSize(rtti);

    size_t headerSz = 1U + 7U * sizeof(uintptr_t) + 14U;
    size_t fieldsSz = ownCount * (sizeof(uintptr_t) + 1U);
    size_t totalSz = headerSz + fieldsSz;
    if (totalSz <= HPROF_SEG_BUF_CAP) {
        uint8_t *p = hprofSegReserve(w, totalSz);
        if (p == NULL) {
            return;
        }
        *p++ = HPROF_GC_CLASS_DUMP;
        putBeId(p, (uintptr_t)rtti);
        p += sizeof(uintptr_t);
        putBe32(p, 0U);
        p += 4U;
        putBeId(p, supId);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBe32(p, instSize);
        p += 4U;
        putBe16(p, 0U);
        p += 2U;
        putBe16(p, 0U);
        p += 2U;
        putBe16(p, (uint16_t)ownCount);
        p += 2U;
        for (size_t i = 0U; i < ownCount; i++) {
            uintptr_t fid =
                hprofInternFieldUtf8(w, &s_hprofOwnFields[i], false);
            putBeId(p, fid);
            p += sizeof(uintptr_t);
            *p++ = HPROF_TYPE_OBJECT;
        }
    } else {
        // Standalone segment fallback for classes with > ~1800 own fields.
        hprofFlushSegment(w);
        hprofWriteRecordHeader(w, HPROF_TAG_HEAP_DUMP_SEGMENT,
                               (uint32_t)totalSz);
        uint8_t hdr[1U + 7U * sizeof(uintptr_t) + 14U];
        uint8_t *p = hdr;
        *p++ = HPROF_GC_CLASS_DUMP;
        putBeId(p, (uintptr_t)rtti);
        p += sizeof(uintptr_t);
        putBe32(p, 0U);
        p += 4U;
        putBeId(p, supId);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBeId(p, 0U);
        p += sizeof(uintptr_t);
        putBe32(p, instSize);
        p += 4U;
        putBe16(p, 0U);
        p += 2U;
        putBe16(p, 0U);
        p += 2U;
        putBe16(p, (uint16_t)ownCount);
        hprofWriteRaw(w, hdr, sizeof(hdr));
        for (size_t i = 0U; i < ownCount; i++) {
            uint8_t fbuf[sizeof(uintptr_t) + 1U];
            uintptr_t fid =
                hprofInternFieldUtf8(w, &s_hprofOwnFields[i], false);
            putBeId(fbuf, fid);
            fbuf[sizeof(uintptr_t)] = HPROF_TYPE_OBJECT;
            hprofWriteRaw(w, fbuf, sizeof(fbuf));
        }
    }
}

static void hprofEmitSynthInstanceDump(HprofWriter *w, uintptr_t objId,
                                       uintptr_t classObjId) {
    size_t sz = 1U + 2U * sizeof(uintptr_t) + 8U;
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_INSTANCE_DUMP;
    putBeId(p, objId);
    p += sizeof(uintptr_t);
    putBe32(p, 0U);
    p += 4U;
    putBeId(p, classObjId);
    p += sizeof(uintptr_t);
    putBe32(p, 0U); // numBytes = 0
}

static void hprofEmitRootThreadObj(HprofWriter *w, uintptr_t threadObjId,
                                   uint32_t threadSerial) {
    size_t sz = 1U + sizeof(uintptr_t) + 8U;
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_ROOT_THREAD_OBJ;
    putBeId(p, threadObjId);
    p += sizeof(uintptr_t);
    putBe32(p, threadSerial);
    p += 4U;
    putBe32(p, 0U); // stackTraceSerial
}

static void hprofEmitRootJavaFrame(HprofWriter *w, uintptr_t objId,
                                   uint32_t threadSerial) {
    size_t sz = 1U + sizeof(uintptr_t) + 8U;
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_ROOT_JAVA_FRAME;
    putBeId(p, objId);
    p += sizeof(uintptr_t);
    putBe32(p, threadSerial);
    p += 4U;
    putBe32(p, 0xFFFFFFFFU); // frameNumber = -1 (unknown/native stack frame)
}

static void hprofEmitRootJniGlobal(HprofWriter *w, uintptr_t objId) {
    size_t sz = 1U + 2U * sizeof(uintptr_t);
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_ROOT_JNI_GLOBAL;
    putBeId(p, objId);
    p += sizeof(uintptr_t);
    putBeId(p, 0U); // jniGlobalRefId
}

static void hprofEmitRootJniLocal(HprofWriter *w, uintptr_t objId,
                                  uint32_t threadSerial, uint32_t frameNumber) {
    size_t sz = 1U + sizeof(uintptr_t) + 8U;
    uint8_t *p = hprofSegReserve(w, sz);
    if (p == NULL) {
        return;
    }
    *p++ = HPROF_GC_ROOT_JNI_LOCAL;
    putBeId(p, objId);
    p += sizeof(uintptr_t);
    putBe32(p, threadSerial);
    p += 4U;
    putBe32(p, frameNumber);
}

static bool hprofRootDedupInsert(uintptr_t objId) {
    size_t mask = HPROF_ROOT_DEDUP_CAP - 1U;
    size_t idx = hprofHashPtr(objId) & mask;
    for (size_t probes = 0U; probes < 16U; probes++) {
        uintptr_t cur = s_hprofRootDedup[idx];
        if (cur == objId) {
            return false;
        }
        if (cur == 0U) {
            s_hprofRootDedup[idx] = objId;
            return true;
        }
        idx = (idx + 1U) & mask;
    }
    // Bounded probe fallback: emit rather than silently drop a real root.
    return true;
}

typedef struct HprofRootEmitCtx {
    HprofWriter *w;
    uint32_t committed;
    bool useLivePreTams;
    bool isThreadFrame;
    uint32_t threadSerial;
} HprofRootEmitCtx;

static void hprofOnRootObject(HelixHeap *heap, Object *obj, void *rawCtx) {
    HprofRootEmitCtx *rctx = (HprofRootEmitCtx *)rawCtx;
    if (rctx->w->failed ||
        !hprofIsEmittedObject(heap, rctx->committed, rctx->useLivePreTams,
                              rctx->w, obj)) {
        return;
    }
    uintptr_t id = (uintptr_t)obj;
    if (!hprofRootDedupInsert(id)) {
        return;
    }
    if (rctx->isThreadFrame) {
        hprofEmitRootJavaFrame(rctx->w, id, rctx->threadSerial);
    } else {
        hprofEmitRootJniGlobal(rctx->w, id);
    }
}

// =============================================================================
// Pin Forensics Roots (`GC_HPROF_FLAG_PIN_ROOTS`)
// =============================================================================
typedef struct HprofPinRegionCtx {
    HelixHeap *heap;
    HprofWriter *w;
    uint32_t regionId;
    bool regionPermPinned;
    bool regionCyclePinned;
    bool emittedPermInRegion;
    bool emittedCycleInRegion;
    uintptr_t firstObjInRegion;
} HprofPinRegionCtx;

static bool hprofPinForensicsCb(Object *obj, uintptr_t header, uint32_t rIdx,
                                void *rawCtx) {
    HprofPinRegionCtx *pctx = (HprofPinRegionCtx *)rawCtx;
    if (pctx->w->failed) {
        return false;
    }
    const Rtti *rtti = HelixObject_RttiFromHeader(header);
    if (!hprofHasClass(pctx->w, rtti)) {
        return true; // Match Pass 2c omission under extreme-OOM truncation
    }
    uintptr_t id = (uintptr_t)obj;
    if (pctx->firstObjInRegion == 0U) {
        pctx->firstObjInRegion = id;
    }
    if (pctx->regionPermPinned) {
        size_t g = HelixHeap_GranuleIndex(pctx->heap, id);
        if (HelixBitmap_Test(&pctx->heap->pinBitmap, g) ||
            HelixObject_IsIntrinsicPinned(rtti)) {
            hprofEmitRootJniLocal(pctx->w, id,
                                  HELIX_HPROF_THREAD_SERIAL_PERM_PIN, rIdx);
            pctx->emittedPermInRegion = true;
        }
    }
    if (pctx->regionCyclePinned && !pctx->emittedCycleInRegion) {
        // Attach the region anchor so cycle-pinned regions appear in pin
        // forensics without multiplying per-object root records for every
        // bystander object in the same region.
        hprofEmitRootJniLocal(pctx->w, id, HELIX_HPROF_THREAD_SERIAL_CYCLE_PIN,
                              rIdx);
        pctx->emittedCycleInRegion = true;
    }
    return !pctx->w->failed;
}

static void hprofEmitPinForensicsRoots(HelixHeap *heap, HprofWriter *w,
                                       uint32_t committed,
                                       bool useLivePreTams) {
    bool anyPerm = false;
    bool anyCycle = false;
    for (uint32_t rIdx = 0U; rIdx < committed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        if (HelixRegion_IsExplicitlyPinned(r)) {
            anyPerm = true;
        }
        if (atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) != 0U) {
            anyCycle = true;
        }
    }
    if (!anyPerm && !anyCycle) {
        return;
    }
    if (anyPerm) {
        hprofEmitSynthInstanceDump(w, HPROF_OBJ_PERM_PIN_THREAD,
                                   HPROF_SYNTH_CLASS_PERM_PIN);
        hprofEmitRootThreadObj(w, HPROF_OBJ_PERM_PIN_THREAD,
                               HELIX_HPROF_THREAD_SERIAL_PERM_PIN);
    }
    if (anyCycle) {
        hprofEmitSynthInstanceDump(w, HPROF_OBJ_CYCLE_PIN_THREAD,
                                   HPROF_SYNTH_CLASS_CYCLE_PIN);
        hprofEmitRootThreadObj(w, HPROF_OBJ_CYCLE_PIN_THREAD,
                               HELIX_HPROF_THREAD_SERIAL_CYCLE_PIN);
    }

    for (uint32_t rIdx = 0U; rIdx < committed && !w->failed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        bool perm = HelixRegion_IsExplicitlyPinned(r);
        bool cyc =
            atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) != 0U;
        if (!perm && !cyc) {
            continue;
        }
        HprofPinRegionCtx pctx = {
            .heap = heap,
            .w = w,
            .regionId = rIdx,
            .regionPermPinned = perm,
            .regionCyclePinned = cyc,
            .emittedPermInRegion = false,
            .emittedCycleInRegion = false,
            .firstObjInRegion = 0U,
        };
        hprofWalkRegionObjects(heap, rIdx, useLivePreTams, hprofPinForensicsCb,
                               &pctx);
        if (perm && !pctx.emittedPermInRegion && pctx.firstObjInRegion != 0U) {
            hprofEmitRootJniLocal(w, pctx.firstObjInRegion,
                                  HELIX_HPROF_THREAD_SERIAL_PERM_PIN, rIdx);
        }
    }
}

// =============================================================================
// Primitive Array Type Classification & Streamed Object Emission
// =============================================================================
static bool hprofEndsWith(const char *str, size_t len, const char *suffix) {
    size_t slen = strlen(suffix);
    return len >= slen && memcmp(str + (len - slen), suffix, slen) == 0;
}

static uint8_t hprofClassifyPrimitiveArray(const Rtti *rtti,
                                           const ArrayHeader *ah,
                                           uint32_t *outElemSize,
                                           uint32_t *outNumElems) {
    size_t rawLen = (ah->length > 0) ? (size_t)ah->length : 0U;
    if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
        *outElemSize = 1U;
        *outNumElems =
            (rawLen > (size_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)rawLen;
        return HPROF_TYPE_BYTE;
    }
    size_t stride = Array_Stride(ah);
    char nameBuf[128];
    size_t nlen = hprofFormatClassName(rtti, nameBuf, sizeof(nameBuf), false);

    uint8_t htype = 0U;
    if (stride == 1U) {
        if ((nlen == 2U && memcmp(nameBuf, "[Z", 2U) == 0) ||
            hprofEndsWith(nameBuf, nlen, "BooleanArray")) {
            htype = HPROF_TYPE_BOOLEAN;
        } else {
            htype = HPROF_TYPE_BYTE;
        }
    } else if (stride == 2U) {
        if ((nlen == 2U && memcmp(nameBuf, "[C", 2U) == 0) ||
            hprofEndsWith(nameBuf, nlen, "CharArray")) {
            htype = HPROF_TYPE_CHAR;
        } else {
            htype = HPROF_TYPE_SHORT;
        }
    } else if (stride == 4U) {
        if ((nlen == 2U && memcmp(nameBuf, "[F", 2U) == 0) ||
            hprofEndsWith(nameBuf, nlen, "FloatArray")) {
            htype = HPROF_TYPE_FLOAT;
        } else {
            htype = HPROF_TYPE_INT;
        }
    } else if (stride == 8U) {
        if ((nlen == 2U && memcmp(nameBuf, "[D", 2U) == 0) ||
            hprofEndsWith(nameBuf, nlen, "DoubleArray")) {
            htype = HPROF_TYPE_DOUBLE;
        } else {
            htype = HPROF_TYPE_LONG;
        }
    } else {
        // Non-standard element stride: serialize raw payload as byte[].
        size_t totalBytes = 0U;
        if (__builtin_mul_overflow(rawLen, stride, &totalBytes) ||
            totalBytes > (size_t)UINT32_MAX) {
            totalBytes = (size_t)UINT32_MAX;
        }
        *outElemSize = 1U;
        *outNumElems = (uint32_t)totalBytes;
        return HPROF_TYPE_BYTE;
    }
    *outElemSize = (uint32_t)stride;
    *outNumElems =
        (rawLen > (size_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)rawLen;
    return htype;
}

static void hprofCopyPrimElemsBigEndian(uint8_t *dst, const uint8_t *src,
                                        uint32_t count, uint32_t elemSize) {
    if (elemSize == 1U) {
        memcpy(dst, src, count);
    } else if (elemSize == 2U) {
        for (uint32_t i = 0U; i < count; i++) {
            uint16_t v;
            memcpy(&v, src + (size_t)i * 2U, 2U);
            putBe16(dst + (size_t)i * 2U, v);
        }
    } else if (elemSize == 4U) {
        for (uint32_t i = 0U; i < count; i++) {
            uint32_t v;
            memcpy(&v, src + (size_t)i * 4U, 4U);
            putBe32(dst + (size_t)i * 4U, v);
        }
    } else {
        for (uint32_t i = 0U; i < count; i++) {
            uint64_t v;
            memcpy(&v, src + (size_t)i * 8U, 8U);
            putBe64(dst + (size_t)i * 8U, v);
        }
    }
}

typedef struct HprofObjEmitCtx {
    HelixHeap *heap;
    HprofWriter *w;
    uint32_t committed;
    bool useLivePreTams;
    uint32_t flags;
} HprofObjEmitCtx;

static void hprofEmitObjectArray(HprofObjEmitCtx *ctx, Object *obj,
                                 const Rtti *rtti) {
    HprofWriter *w = ctx->w;
    const ArrayHeader *ah = (const ArrayHeader *)obj;
    uint32_t len = (ah->length > 0) ? (uint32_t)ah->length : 0U;
    size_t hdrSz = 1U + 2U * sizeof(uintptr_t) + 8U;
    // Cap elements so a single HPROF segment length never overflows uint32_t.
    uint32_t maxElems = (uint32_t)(((uint64_t)UINT32_MAX - (uint64_t)hdrSz) /
                                   sizeof(uintptr_t));
    if (len > maxElems) {
        len = maxElems;
    }
    uint64_t payloadBytes64 = (uint64_t)len * sizeof(uintptr_t);
    uint64_t totalSz64 = (uint64_t)hdrSz + payloadBytes64;
    const HelixAtomicRef_t *elems = (const HelixAtomicRef_t *)(ah + 1);

    if (totalSz64 <= (uint64_t)HPROF_SEG_BUF_CAP) {
        uint8_t *p = hprofSegReserve(w, (size_t)totalSz64);
        if (p == NULL) {
            return;
        }
        *p++ = HPROF_GC_OBJECT_ARRAY_DUMP;
        putBeId(p, (uintptr_t)obj);
        p += sizeof(uintptr_t);
        putBe32(p, 0U);
        p += 4U;
        putBe32(p, len);
        p += 4U;
        putBeId(p, (uintptr_t)rtti);
        p += sizeof(uintptr_t);
        for (uint32_t i = 0U; i < len; i++) {
            uintptr_t raw =
                HelixSlot_Load((void *)&elems[i], false, memory_order_relaxed);
            uintptr_t tid = hprofResolveSlotTargetId(
                ctx->heap, ctx->committed, ctx->useLivePreTams, w, raw);
            putBeId(p, tid);
            p += sizeof(uintptr_t);
        }
        return;
    }

    // Stream oversized Object[] directly in a standalone
    // HPROF_HEAP_DUMP_SEGMENT without allocating any temporary buffer.
    hprofFlushSegment(w);
    hprofWriteRecordHeader(w, HPROF_TAG_HEAP_DUMP_SEGMENT, (uint32_t)totalSz64);
    uint8_t hdr[1U + 2U * sizeof(uintptr_t) + 8U];
    uint8_t *p = hdr;
    *p++ = HPROF_GC_OBJECT_ARRAY_DUMP;
    putBeId(p, (uintptr_t)obj);
    p += sizeof(uintptr_t);
    putBe32(p, 0U);
    p += 4U;
    putBe32(p, len);
    p += 4U;
    putBeId(p, (uintptr_t)rtti);
    hprofWriteRaw(w, hdr, sizeof(hdr));

    uint32_t chunkElemsCap =
        (uint32_t)(HPROF_STREAM_CHUNK_BYTES / sizeof(uintptr_t));
    uint32_t idx = 0U;
    while (idx < len && !w->failed) {
        uint32_t take = len - idx;
        if (take > chunkElemsCap) {
            take = chunkElemsCap;
        }
        uint8_t *out = s_hprofStreamChunk;
        for (uint32_t k = 0U; k < take; k++) {
            uintptr_t raw = HelixSlot_Load((void *)&elems[idx + k], false,
                                           memory_order_relaxed);
            uintptr_t tid = hprofResolveSlotTargetId(
                ctx->heap, ctx->committed, ctx->useLivePreTams, w, raw);
            putBeId(out, tid);
            out += sizeof(uintptr_t);
        }
        hprofWriteRaw(w, s_hprofStreamChunk, (size_t)take * sizeof(uintptr_t));
        idx += take;
    }
}

static void hprofEmitPrimitiveArray(HprofObjEmitCtx *ctx, Object *obj,
                                    const Rtti *rtti) {
    HprofWriter *w = ctx->w;
    const ArrayHeader *ah = (const ArrayHeader *)obj;
    uint32_t elemSize = 1U;
    uint32_t numElems = 0U;
    uint8_t elemType =
        hprofClassifyPrimitiveArray(rtti, ah, &elemSize, &numElems);

    bool omit = (ctx->flags & GC_HPROF_FLAG_OMIT_PRIMITIVES) != 0U;
    bool redact = !omit && (ctx->flags & GC_HPROF_FLAG_REDACT_PRIMITIVES) != 0U;
    if (omit) {
        numElems = 0U;
    }

    size_t hdrSz = 1U + sizeof(uintptr_t) + 9U;
    uint32_t maxElems =
        (uint32_t)(((uint64_t)UINT32_MAX - (uint64_t)hdrSz) / elemSize);
    if (numElems > maxElems) {
        numElems = maxElems;
    }
    uint64_t payloadBytes64 = (uint64_t)numElems * (uint64_t)elemSize;
    uint64_t totalSz64 = (uint64_t)hdrSz + payloadBytes64;
    const uint8_t *src = (const uint8_t *)(ah + 1);

    if (totalSz64 <= (uint64_t)HPROF_SEG_BUF_CAP) {
        uint8_t *p = hprofSegReserve(w, (size_t)totalSz64);
        if (p == NULL) {
            return;
        }
        *p++ = HPROF_GC_PRIMITIVE_ARRAY_DUMP;
        putBeId(p, (uintptr_t)obj);
        p += sizeof(uintptr_t);
        putBe32(p, 0U);
        p += 4U;
        putBe32(p, numElems);
        p += 4U;
        *p++ = elemType;
        if (payloadBytes64 > 0ULL) {
            if (redact) {
                memset(p, 0, (size_t)payloadBytes64);
            } else {
                hprofCopyPrimElemsBigEndian(p, src, numElems, elemSize);
            }
        }
        return;
    }

    // Stream oversized primitive array in fixed 4 KiB chunks.
    hprofFlushSegment(w);
    hprofWriteRecordHeader(w, HPROF_TAG_HEAP_DUMP_SEGMENT, (uint32_t)totalSz64);
    uint8_t hdr[1U + sizeof(uintptr_t) + 9U];
    uint8_t *p = hdr;
    *p++ = HPROF_GC_PRIMITIVE_ARRAY_DUMP;
    putBeId(p, (uintptr_t)obj);
    p += sizeof(uintptr_t);
    putBe32(p, 0U);
    p += 4U;
    putBe32(p, numElems);
    p += 4U;
    *p++ = elemType;
    hprofWriteRaw(w, hdr, sizeof(hdr));

    if (redact) {
        memset(s_hprofStreamChunk, 0, HPROF_STREAM_CHUNK_BYTES);
        uint64_t rem = payloadBytes64;
        while (rem > 0ULL && !w->failed) {
            size_t take = rem < (uint64_t)HPROF_STREAM_CHUNK_BYTES
                              ? (size_t)rem
                              : (size_t)HPROF_STREAM_CHUNK_BYTES;
            hprofWriteRaw(w, s_hprofStreamChunk, take);
            rem -= (uint64_t)take;
        }
        return;
    }

    uint32_t chunkElemsCap = HPROF_STREAM_CHUNK_BYTES / elemSize;
    uint32_t idx = 0U;
    while (idx < numElems && !w->failed) {
        uint32_t take = numElems - idx;
        if (take > chunkElemsCap) {
            take = chunkElemsCap;
        }
        hprofCopyPrimElemsBigEndian(s_hprofStreamChunk,
                                    src + (size_t)idx * (size_t)elemSize, take,
                                    elemSize);
        hprofWriteRaw(w, s_hprofStreamChunk, (size_t)take * (size_t)elemSize);
        idx += take;
    }
}

static uintptr_t hprofReadFieldTargetId(HprofObjEmitCtx *ctx, Object *obj,
                                        const HprofFieldDesc *fd) {
    if (fd->kind == (uint8_t)HPROF_FIELD_RAWPTR) {
        // Strictly inside STW: alignment-safe plain copy avoids unaligned
        // _Atomic load UB on 32-bit targets.
        uintptr_t rawWord = 0U;
        memcpy(&rawWord, (const uint8_t *)obj + fd->byteOffset,
               sizeof(rawWord));
        if (!HelixHeap_ContainsAddr(ctx->heap, rawWord)) {
            return 0U;
        }
        Object *baseObj = HelixHeap_FindObjectContainingSTW(ctx->heap, rawWord);
        if (baseObj != NULL &&
            hprofIsEmittedObject(ctx->heap, ctx->committed, ctx->useLivePreTams,
                                 ctx->w, baseObj)) {
            return (uintptr_t)baseObj;
        }
        return 0U;
    }
    uintptr_t val = HelixSlot_Load((void *)((uint8_t *)obj + fd->byteOffset),
                                   fd->isWide, memory_order_relaxed);
    return hprofResolveSlotTargetId(ctx->heap, ctx->committed,
                                    ctx->useLivePreTams, ctx->w, val);
}

static void hprofEmitInstance(HprofObjEmitCtx *ctx, Object *obj,
                              const Rtti *rtti) {
    HprofWriter *w = ctx->w;
    // Compute exact total field count along the identical registered class
    // chain used by `hprofEmitClassDump` (`hprofRegisteredSuperclass`).
    size_t totalFields = 0U;
    const Rtti *cur = rtti;
    for (uint32_t depth = 0U; cur != NULL && depth < HPROF_MAX_HIERARCHY_DEPTH;
         depth++) {
        totalFields +=
            hprofCollectOwnFields(cur, s_hprofOwnFields, HPROF_MAX_OWN_FIELDS);
        cur = hprofRegisteredSuperclass(w, cur);
    }

    size_t payloadBytes = totalFields * sizeof(uintptr_t);
    size_t hdrSz = 1U + 2U * sizeof(uintptr_t) + 8U;
    size_t totalSz = hdrSz + payloadBytes;

    if (totalSz <= HPROF_SEG_BUF_CAP) {
        uint8_t *p = hprofSegReserve(w, totalSz);
        if (p == NULL) {
            return;
        }
        *p++ = HPROF_GC_INSTANCE_DUMP;
        putBeId(p, (uintptr_t)obj);
        p += sizeof(uintptr_t);
        putBe32(p, 0U);
        p += 4U;
        putBeId(p, (uintptr_t)rtti);
        p += sizeof(uintptr_t);
        putBe32(p, (uint32_t)payloadBytes);
        p += 4U;

        cur = rtti;
        for (uint32_t depth = 0U;
             cur != NULL && depth < HPROF_MAX_HIERARCHY_DEPTH; depth++) {
            size_t own = hprofCollectOwnFields(cur, s_hprofOwnFields,
                                               HPROF_MAX_OWN_FIELDS);
            for (size_t i = 0U; i < own; i++) {
                uintptr_t tid =
                    hprofReadFieldTargetId(ctx, obj, &s_hprofOwnFields[i]);
                putBeId(p, tid);
                p += sizeof(uintptr_t);
            }
            cur = hprofRegisteredSuperclass(w, cur);
        }
        return;
    }

    // Standalone segment fallback for unusually huge instances.
    hprofFlushSegment(w);
    hprofWriteRecordHeader(w, HPROF_TAG_HEAP_DUMP_SEGMENT, (uint32_t)totalSz);
    uint8_t hdr[1U + 2U * sizeof(uintptr_t) + 8U];
    uint8_t *p = hdr;
    *p++ = HPROF_GC_INSTANCE_DUMP;
    putBeId(p, (uintptr_t)obj);
    p += sizeof(uintptr_t);
    putBe32(p, 0U);
    p += 4U;
    putBeId(p, (uintptr_t)rtti);
    p += sizeof(uintptr_t);
    putBe32(p, (uint32_t)payloadBytes);
    hprofWriteRaw(w, hdr, sizeof(hdr));

    cur = rtti;
    for (uint32_t depth = 0U;
         cur != NULL && depth < HPROF_MAX_HIERARCHY_DEPTH && !w->failed;
         depth++) {
        size_t own =
            hprofCollectOwnFields(cur, s_hprofOwnFields, HPROF_MAX_OWN_FIELDS);
        for (size_t i = 0U; i < own && !w->failed; i++) {
            uint8_t idBuf[sizeof(uintptr_t)];
            uintptr_t tid =
                hprofReadFieldTargetId(ctx, obj, &s_hprofOwnFields[i]);
            putBeId(idBuf, tid);
            hprofWriteRaw(w, idBuf, sizeof(idBuf));
        }
        cur = hprofRegisteredSuperclass(w, cur);
    }
}

static HELIX_COLD bool hprofEmitObjectCb(Object *obj, uintptr_t header,
                                         uint32_t rIdx, void *rawCtx) {
    (void)rIdx;
    HprofObjEmitCtx *ctx = (HprofObjEmitCtx *)rawCtx;
    if (ctx->w->failed) {
        return false;
    }
    const Rtti *rtti = HelixObject_RttiFromHeader(header);
    if (!hprofHasClass(ctx->w, rtti)) {
        return true; // Truncated extreme-OOM class table fallback
    }
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            hprofEmitObjectArray(ctx, obj, rtti);
        } else {
            hprofEmitPrimitiveArray(ctx, obj, rtti);
        }
    } else {
        hprofEmitInstance(ctx, obj, rtti);
    }
    return !ctx->w->failed;
}

// =============================================================================
// STW Streaming Driver & Public Entrypoints
// =============================================================================
// Strictly executed while holding `gcCycleLock` + full STW (all mutators
// paused at a safepoint), so plain payload copies, `FindObjectContainingSTW`,
// and static BSS scratch buffers are single-threaded and race-free.
static bool hprofStreamUnderSTW(HelixHeap *heap, HprofSink sink, uint32_t flags,
                                HprofScratch *scratch) {
    s_hprofScratch = scratch;
    // Retire all mutator TLABs so r->top & allocBitmap anchors reflect every
    // recently bump-allocated object cleanly without mutating bitmapState.
    HelixMutatorThreads_ForEach(t) { HelixMutatorThread_RetireBuffers(t); }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    bool useLivePreTams =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire) &&
        HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL;

    memset(s_hprofStaticClasses, 0, sizeof(scratch->staticClasses));
    memset(s_hprofFieldUtf8, 0, sizeof(scratch->fieldUtf8));

    HprofWriter w;
    memset(&w, 0, sizeof(w));
    w.sink = sink;
    w.nextUtf8Seq = HPROF_UTF8_FIRST_DYNAMIC_SEQ;
    w.classes = s_hprofStaticClasses;
    w.classCap = HPROF_STATIC_CLASS_CAP;

    // 1. Write 31-byte HPROF 1.0.2 binary header.
    static const char kHprofMagic[19] = "JAVA PROFILE 1.0.2";
    uint8_t hdrTail[12];
    putBe32(hdrTail + 0, (uint32_t)sizeof(uintptr_t));
    putBe64(hdrTail + 4, hprofWallClockMs());
    hprofWriteRaw(&w, kHprofMagic, sizeof(kHprofMagic));
    hprofWriteRaw(&w, hdrTail, sizeof(hdrTail));

    // 2. Pass 1a: Discover all live/allocated RTTI classes & superclasses.
    for (uint32_t rIdx = 0U; rIdx < committed && !w.failed; rIdx++) {
        hprofWalkRegionObjects(heap, rIdx, useLivePreTams, hprofDiscoverClassCb,
                               &w);
    }

    // 3. Pass 1b: Emit shared UTF8 strings, empty stack trace #0, synthetic
    //    root-thread classes, all discovered class names + LOAD_CLASS records,
    //    and deduplicated field-name UTF8 strings BEFORE opening the first
    //    HPROF_HEAP_DUMP_SEGMENT.
    hprofWriteEmptyStackTraceRecord(&w);
    hprofWriteUtf8Record(&w, HPROF_UTF8_REFERENT, "$referent", 9U);
    hprofWriteUtf8Record(&w, HPROF_UTF8_REF_OVERFLOW, "ref_overflow", 12U);
    hprofWriteUtf8Record(&w, HPROF_UTF8_RAWPTR_OVERFLOW, "rawptr_overflow",
                         15U);

    static const char kSynthThreadName[] = "helix/gc/HelixMutatorThread";
    static const char kSynthPermPinName[] = "helix/gc/HelixPermanentPinRoot";
    static const char kSynthCyclePinName[] = "helix/gc/HelixCyclePinRoot";
    hprofWriteUtf8Record(&w, HPROF_UTF8_SYNTH_THREAD, kSynthThreadName,
                         sizeof(kSynthThreadName) - 1U);
    hprofWriteUtf8Record(&w, HPROF_UTF8_SYNTH_PERM_PIN, kSynthPermPinName,
                         sizeof(kSynthPermPinName) - 1U);
    hprofWriteUtf8Record(&w, HPROF_UTF8_SYNTH_CYCLE_PIN, kSynthCyclePinName,
                         sizeof(kSynthCyclePinName) - 1U);

    hprofWriteLoadClassRecord(&w, ++w.nextClassSerial, HPROF_SYNTH_CLASS_THREAD,
                              HPROF_UTF8_SYNTH_THREAD);
    hprofWriteLoadClassRecord(&w, ++w.nextClassSerial,
                              HPROF_SYNTH_CLASS_PERM_PIN,
                              HPROF_UTF8_SYNTH_PERM_PIN);
    hprofWriteLoadClassRecord(&w, ++w.nextClassSerial,
                              HPROF_SYNTH_CLASS_CYCLE_PIN,
                              HPROF_UTF8_SYNTH_CYCLE_PIN);

    for (size_t i = 0U; i < w.classCap && !w.failed; i++) {
        const Rtti *rtti = w.classes[i].rtti;
        if (rtti == NULL) {
            continue;
        }
        char nameBuf[512];
        size_t nlen =
            hprofFormatClassName(rtti, nameBuf, sizeof(nameBuf), true);
        hprofWriteUtf8Record(&w, w.classes[i].nameUtf8Id, nameBuf, nlen);
        hprofWriteLoadClassRecord(&w, w.classes[i].serial, (uintptr_t)rtti,
                                  w.classes[i].nameUtf8Id);
    }

    for (size_t i = 0U; i < w.classCap && !w.failed; i++) {
        const Rtti *rtti = w.classes[i].rtti;
        if (rtti == NULL || Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
            continue;
        }
        size_t own =
            hprofCollectOwnFields(rtti, s_hprofOwnFields, HPROF_MAX_OWN_FIELDS);
        for (size_t f = 0U; f < own && !w.failed; f++) {
            (void)hprofInternFieldUtf8(&w, &s_hprofOwnFields[f], true);
        }
    }

    // 4. Pass 2a (inside HPROF_HEAP_DUMP_SEGMENT): Emit CLASS_DUMP records for
    //    synthetic root-anchor classes and every discovered RTTI class.
    hprofEmitSynthClassDump(&w, HPROF_SYNTH_CLASS_THREAD);
    hprofEmitSynthClassDump(&w, HPROF_SYNTH_CLASS_PERM_PIN);
    hprofEmitSynthClassDump(&w, HPROF_SYNTH_CLASS_CYCLE_PIN);
    for (size_t i = 0U; i < w.classCap && !w.failed; i++) {
        if (w.classes[i].rtti != NULL) {
            hprofEmitClassDump(&w, w.classes[i].rtti);
        }
    }

    // 5. Pass 2b: Emit GC roots (per-thread stacks/registers/TLS, custom static
    //    roots, GCHooks dynamic roots, and optional Helix pin forensics roots).
    uint32_t threadSerial = 0U;
    HelixMutatorThreads_ForEach(thread) {
        if (w.failed) {
            break;
        }
        threadSerial++;
        uintptr_t threadObjId = HPROF_MAKE_THREAD_OBJ_ID(
            HPROF_FIRST_MUTATOR_THREAD_OBJ_SEQ + threadSerial);
        hprofEmitSynthInstanceDump(&w, threadObjId, HPROF_SYNTH_CLASS_THREAD);
        hprofEmitRootThreadObj(&w, threadObjId, threadSerial);

        memset(s_hprofRootDedup, 0, sizeof(s_hprofRootDedup));
        HprofRootEmitCtx rctx = {
            .w = &w,
            .committed = committed,
            .useLivePreTams = useLivePreTams,
            .isThreadFrame = true,
            .threadSerial = threadSerial,
        };
        HelixRootScanCtx sctx = {
            .heap = heap,
            .committed = committed,
            .pinRegions = false,
            .filter = HELIX_ROOT_FILTER_ALL,
            .filterGroupId = -1,
            .onRoot = hprofOnRootObject,
            .userCtx = &rctx,
            .rawYoungStack = NULL,
            .useYoungBits = false,
            .youngBits = NULL,
            .scannedBytes = 0ULL,
        };
        HelixRoots_ScanThreadStack(&sctx, thread);
    }

    // Custom roots (`__sn_globals`, `runtimeClassPool`, `Zone`, C roots) and
    // read-only `GCHooks` dynamic roots (`eh.c` in-flight exceptions, waiting
    // virtual-thread stacks).
    if (!w.failed) {
        memset(s_hprofRootDedup, 0, sizeof(s_hprofRootDedup));
        HprofRootEmitCtx gctx = {
            .w = &w,
            .committed = committed,
            .useLivePreTams = useLivePreTams,
            .isThreadFrame = false,
            .threadSerial = 0U,
        };
        HelixRootScanCtx sctx = {
            .heap = heap,
            .committed = committed,
            .pinRegions = false,
            .filter = HELIX_ROOT_FILTER_ALL,
            .filterGroupId = -1,
            .onRoot = hprofOnRootObject,
            .userCtx = &gctx,
            .rawYoungStack = NULL,
            .useYoungBits = false,
            .youngBits = NULL,
            .scannedBytes = 0ULL,
        };
        HelixCustomRoots *roots = &heap->customRoots;
        mutex_lock(&roots->lock);
        for (HelixRootNode *it = roots->head; it != NULL && !w.failed;
             it = it->next) {
            if (it->high > it->low) {
                HelixRoots_ScanCustomRootRange(&sctx, it->low, it->high);
            }
        }
        mutex_unlock(&roots->lock);
        if (!w.failed) {
            GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &sctx);
        }
        if (!w.failed) {
            HelixStableRef_VisitRootsSTW(heap, hprofOnRootObject, &gctx);
        }
    }

    if (!w.failed && (flags & GC_HPROF_FLAG_PIN_ROOTS) != 0U) {
        hprofEmitPinForensicsRoots(heap, &w, committed, useLivePreTams);
    }

    // 6. Pass 2c: Stream all heap objects (INSTANCE_DUMP, OBJECT_ARRAY_DUMP,
    //    PRIMITIVE_ARRAY_DUMP) across every active region.
    HprofObjEmitCtx octx = {
        .heap = heap,
        .w = &w,
        .committed = committed,
        .useLivePreTams = useLivePreTams,
        .flags = flags,
    };
    for (uint32_t rIdx = 0U; rIdx < committed && !w.failed; rIdx++) {
        hprofWalkRegionObjects(heap, rIdx, useLivePreTams, hprofEmitObjectCb,
                               &octx);
    }

    // 7. Flush remaining buffered segment and terminate with HEAP_DUMP_END.
    hprofFlushSegment(&w);
    if (!w.failed) {
        hprofWriteRecordHeader(&w, HPROF_TAG_HEAP_DUMP_END, 0U);
    }

    if (w.classesHeapOwned) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, w.classes,
                            w.classCap * sizeof(HprofClassEntry));
        w.classes = NULL;
    }
    s_hprofScratch = NULL;
    return !w.failed;
}

static HELIX_COLD bool hprofWriteBody(HelixHeap *heap, const char *path,
                                      uint32_t flags, bool callerManaged) {
    // Allocate scratch buffers and open output file OUTSIDE gcCycleLock / STW
    // so slow I/O or allocator calls never block concurrent safepoints.
    HprofScratch *scratch = (HprofScratch *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, 1U, sizeof(HprofScratch));
    if (scratch == NULL) {
        return false;
    }
    HprofSink sink;
    bool switchedOpen = helix_enterUnmanagedForGcWork(callerManaged);
    bool opened = hprofSinkOpen(&sink, path);
    helix_leaveUnmanagedForGcWork(switchedOpen);
    if (!opened) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, scratch,
                            sizeof(HprofScratch));
        return false;
    }

    // Optional Full STW collection before snapshotting so dead garbage is
    // excluded (while keeping permanent pins intact).
    if ((flags & GC_HPROF_FLAG_LIVE_ONLY) != 0U &&
        !HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        if (!HelixCollector_CollectFullSTW(heap, callerManaged, false)) {
            GC_LOG_WARN("Helix GC: LIVE_ONLY pre-dump Full STW did not run; "
                        "continuing snapshot");
        }
    }

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_PrepareStackMap(callerManaged);
#endif

    // Serialize exclusively against all Old/Young/Full GC cycles and pause all
    // mutators at a clean safepoint (mirroring HelixFullGC.c lock ordering).
    helix_acquireGcCycleLock(heap, callerManaged);
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerManaged);

    HelixSynchronizer_AcquireBlocking(callerManaged);
    bool dumpOk = hprofStreamUnderSTW(heap, sink, flags, scratch);
    HelixSynchronizer_Release(callerManaged);

    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    mutex_unlock(&heap->gcCycleLock);
    HelixHeap_NotifyGcProgress(heap);

    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, scratch,
                        sizeof(HprofScratch));

    // Close outside STW and gcCycleLock; remove truncated file on failure.
    bool switchedClose = helix_enterUnmanagedForGcWork(callerManaged);
    bool closeOk = hprofSinkClose(&sink);
    bool ok = dumpOk && closeOk;
    if (!ok) {
        (void)remove(path);
    }
    helix_leaveUnmanagedForGcWork(switchedClose);

    return ok;
}

// Level 2 of the mutator-dump stack boundary (mirrors `helixEnterMutatorGcBody`
// in HelixCollector.c): publishes `self->gcEntryStackTop` strictly below Level
// 1's prologue-spilled callee-saved registers across `open`, `CollectFullSTW`,
// STW dump, and `close` so concurrent GCs during `Unmanaged` I/O windows never
// miss live Scala references held in caller registers.
static NOINLINE NO_SANITIZE_ADDRESS bool
hprofEnterMutatorDumpBody(MutatorThread *self, HelixHeap *heap,
                          const char *path, uint32_t flags) {
    intptr_t frameTop = HELIX_CURRENT_FRAME_ADDRESS();
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->gcEntryStackTop, frameTop,
                          memory_order_release);
    bool res = hprofWriteBody(heap, path, flags, true);
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_release);
    return res;
}

// Level 1 of the mutator-dump stack boundary: captures hardware callee-saved
// registers into `self->gcEntryRegisters` before entering Level 2, and scrubs
// them on return (also preventing sibling/tail-call collapse).
NOINLINE bool HelixHeapDump_WriteHprof(HelixHeap *heap, const char *path,
                                       uint32_t flags) {
    if (heap == NULL || !heap->initialized || path == NULL || path[0] == '\0') {
        return false;
    }
    MutatorThread *self = currentMutatorThread;
    bool callerManaged =
        (self != NULL &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    if (!callerManaged || atomic_load_explicit(&self->gcEntryStackTop,
                                               memory_order_relaxed) != 0) {
        return hprofWriteBody(heap, path, flags, callerManaged);
    }
    SpillCalleeSavedRegisters();
    RegistersCapture(self->gcEntryRegisters);
    bool res = hprofEnterMutatorDumpBody(self, heap, path, flags);
    memset(&self->gcEntryRegisters, 0, sizeof(self->gcEntryRegisters));
    HelixCollector_InvokePendingWeakRefCallback(heap, true);
    return res;
}

static uint32_t hprofParseFlagsEnv(const char *val) {
    if (val == NULL || val[0] == '\0') {
        return GC_HPROF_FLAG_PIN_ROOTS;
    }
    // Accept non-negative numeric bitmask (decimal or 0x hex) fitting in u32.
    if (val[0] != '-') {
        char *end = NULL;
        errno = 0;
        unsigned long num = strtoul(val, &end, 0);
        if (errno == 0 && end != val && *end == '\0' &&
            num <= (unsigned long)UINT32_MAX) {
            return (uint32_t)num;
        }
    }
    uint32_t flags = 0U;
    const char *p = val;
    while (*p != '\0') {
        while (*p == ',' || *p == '|' || *p == ' ' || *p == '\t') {
            p++;
        }
        if (*p == '\0') {
            break;
        }
        const char *start = p;
        while (*p != '\0' && *p != ',' && *p != '|' && *p != ' ' &&
               *p != '\t') {
            p++;
        }
        size_t len = (size_t)(p - start);
        if (len == 4U && memcmp(start, "omit", 4U) == 0) {
            flags |= GC_HPROF_FLAG_OMIT_PRIMITIVES;
        } else if (len == 6U && memcmp(start, "redact", 6U) == 0) {
            flags |= GC_HPROF_FLAG_REDACT_PRIMITIVES;
        } else if (len == 4U && memcmp(start, "live", 4U) == 0) {
            flags |= GC_HPROF_FLAG_LIVE_ONLY;
        } else if (len == 3U && memcmp(start, "pin", 3U) == 0) {
            flags |= GC_HPROF_FLAG_PIN_ROOTS;
        } else if (len == 13U && memcmp(start, "stall_timeout", 13U) == 0) {
            flags |= GC_HPROF_FLAG_ON_STALL_TIMEOUT;
        }
    }
    return flags;
}

void HelixHeapDump_MaybeDumpOnOomEx(HelixHeap *heap, bool isStallTimeout) {
    if (heap == NULL || !heap->initialized) {
        return;
    }
    const char *oomPath = getenv("GC_HELIX_DUMP_ON_OOM");
    if (oomPath == NULL || oomPath[0] == '\0') {
        return;
    }
    uint32_t flags = hprofParseFlagsEnv(getenv("GC_HELIX_DUMP_FLAGS"));
    if (isStallTimeout && (flags & GC_HPROF_FLAG_ON_STALL_TIMEOUT) == 0U) {
        // Preserve the one-shot HPROF dump latch for genuine heap-exhaustion
        // leaks rather than freezing the process on a transient RPC stall shed.
        return;
    }
    if (atomic_exchange_explicit(&heap->oomHprofDumpTaken, true,
                                 memory_order_acq_rel)) {
        return;
    }
    bool ok = HelixHeapDump_WriteHprof(heap, oomPath, flags);
    GC_LOG_WARN("Helix GC: OOM HPROF dump to '%s' (flags=0x%x): %s", oomPath,
                flags, ok ? "ok" : "failed");
}

void HelixHeapDump_MaybeDumpOnOom(HelixHeap *heap) {
    HelixHeapDump_MaybeDumpOnOomEx(heap, false);
}

#endif // !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#endif // defined(SCALANATIVE_GC_HELIX)
