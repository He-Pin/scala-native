#if defined(SCALANATIVE_COMPILE_ALWAYS) ||                                     \
    defined(__SCALANATIVE_JAVALIB_BULK_OPS)

// Bulk loops over the elements of primitive arrays and strings: position of
// the first difference, search for a substring, and the hash h * 31 + element
// of java.util.Arrays and java.lang.String. They are in C so that they
// vectorize (Scala loops carry safepoint polls).
//
// The search and the hash use the generic vectors of the compiler rather than
// the intrinsics of one architecture, and only instructions that every CPU of
// the target has. Targets without 128-bit vectors run the scalar loops.

#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline uint64_t load8(const uint8_t *p) {
    uint64_t w;
    memcpy(&w, p, 8); // unaligned
    return w;
}

#if (defined(__SSE2__) || defined(__ARM_NEON) || defined(__wasm_simd128__) ||  \
     defined(__riscv_vector)) &&                                               \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define BULK_VECTORS 1

typedef uint32_t U32x4 __attribute__((vector_size(16)));

static inline U32x4 load16(const void *p) {
    U32x4 v;
    memcpy(&v, p, 16); // unaligned
    return v;
}
#else
#define BULK_VECTORS 0
#endif

// Index of the first of the `len` bytes at `a` and `b` that differs, or `len`
size_t scalanative_bulk_mismatch(const uint8_t *a, const uint8_t *b,
                                 size_t len) {
    size_t i = 0;
    for (; i + 64 <= len; i += 64) {
        uint64_t acc = 0;
        for (size_t j = 0; j < 64; j += 8)
            acc |= load8(a + i + j) ^ load8(b + i + j);
        if (acc)
            break;
    }
    for (; i + 8 <= len; i += 8)
        if (load8(a + i) != load8(b + i))
            break;
    // Fewer than 8 bytes left and none of the last 8 differs
    if (len >= 8 && len - i < 8 && load8(a + len - 8) == load8(b + len - 8))
        return len;
    while (i < len && a[i] == b[i])
        i++;
    return i;
}

// The first `i` below `starts` where `s[i]` is `first` and `s[i + distance]` is
// `last`, or `starts`. Looking at both ends of a searched string at once leaves
// few places to compare it with, also when its first char is a common one.
size_t scalanative_bulk_find_ends(const uint8_t *s, size_t starts,
                                  size_t distance, int32_t firstByte,
                                  int32_t lastByte) {
    const uint8_t first = (uint8_t)firstByte, last = (uint8_t)lastByte;
    size_t i = 0;
#if BULK_VECTORS
    typedef uint8_t U8x16 __attribute__((vector_size(16)));
    typedef uint64_t U64x2 __attribute__((vector_size(16)));
    const U8x16 firsts = first - (U8x16){0}, lasts = last - (U8x16){0};
    for (; i + 16 <= starts; i += 16) {
        U64x2 found = (U64x2)(((U8x16)load16(s + i) == firsts) &
                              ((U8x16)load16(s + i + distance) == lasts));
        if (found[0] | found[1])
            break;
    }
#endif
    while (i < starts && (s[i] != first || s[i + distance] != last))
        i++;
    return i;
}

#define P1 31u
#define P2 (P1 * P1)
#define P3 (P2 * P1)
#define P4 (P2 * P2)
#define P8 (P4 * P4)
#define P16 (P8 * P8)
#define P32 (P16 * P16)
#define P64 (P32 * P32)

#if BULK_VECTORS
typedef int32_t I32x4 __attribute__((vector_size(16)));
typedef uint16_t U16x8 __attribute__((vector_size(16)));
typedef int16_t I16x8 __attribute__((vector_size(16)));

// The hash of the elements in each 32-bit lane, starting from 0. The products
// of two bytes with 31 and of a byte pair with 31 * 31 do not overflow the
// lanes they are computed in.
static inline U32x4 lanes_u8(U32x4 x) {
    U16x8 w = (U16x8)x;
    U32x4 pairs = (U32x4)((w & 0xFF) * 31 + (w >> 8));
    return (pairs & 0xFFFF) * P2 + (pairs >> 16);
}

static inline U32x4 lanes_i8(U32x4 x) {
    I16x8 low = (I16x8)((U16x8)x << 8) >> 8;
    U32x4 pairs = (U32x4)(low * 31 + ((I16x8)x >> 8));
    I32x4 first = (I32x4)(pairs << 16) >> 16;
    return (U32x4)(first * (int32_t)P2 + ((I32x4)pairs >> 16));
}

static inline U32x4 lanes_u16(U32x4 x) {
    U32x4 first = x & 0xFFFF;
    return (first << 5) - first + (x >> 16);
}

static inline U32x4 lanes_i16(U32x4 x) {
    U32x4 first = (U32x4)((I32x4)(x << 16) >> 16);
    return (first << 5) - first + (U32x4)((I32x4)x >> 16);
}

static inline U32x4 lanes_i32(U32x4 x) { return x; }

// 64 bytes per step in four vectors, each of which skips over the other three
// by the power of 31 for the elements of a step. LANE: 31 to the number of
// elements in a lane, STEP: in a step.
#define HASH_VECTORS(T, LANES, LANE, STEP)                                     \
    const size_t n = 16 / sizeof(T);                                           \
    if (len >= 4 * n) {                                                        \
        U32x4 a = LANES(load16(s)), b = LANES(load16(s + n));                  \
        U32x4 c = LANES(load16(s + 2 * n)), d = LANES(load16(s + 3 * n));      \
        h *= STEP;                                                             \
        for (i = 4 * n; i + 4 * n <= len; i += 4 * n) {                        \
            a = a * STEP + LANES(load16(s + i));                               \
            b = b * STEP + LANES(load16(s + i + n));                           \
            c = c * STEP + LANES(load16(s + i + 2 * n));                       \
            d = d * STEP + LANES(load16(s + i + 3 * n));                       \
            h *= STEP;                                                         \
        }                                                                      \
        const uint32_t vec = LANE * LANE * LANE * LANE;                        \
        a = ((a * vec + b) * vec + c) * vec + d;                               \
        h += ((a[0] * LANE + a[1]) * LANE + a[2]) * LANE + a[3];               \
    }
#else
#define HASH_VECTORS(T, LANES, LANE, STEP)
#endif

#define HASH(NAME, T, LANES, LANE, STEP)                                       \
    int32_t scalanative_bulk_hash_##NAME(const T *s, size_t len,               \
                                         int32_t initial) {                    \
        uint32_t h = (uint32_t)initial;                                        \
        size_t i = 0;                                                          \
        HASH_VECTORS(T, LANES, LANE, STEP)                                     \
        for (; i + 4 <= len; i += 4)                                           \
            h = h * P4 + (uint32_t)s[i] * P3 + (uint32_t)s[i + 1] * P2 +       \
                (uint32_t)s[i + 2] * P1 + (uint32_t)s[i + 3];                  \
        for (; i < len; i++)                                                   \
            h = h * P1 + (uint32_t)s[i];                                       \
        return (int32_t)h;                                                     \
    }

HASH(u8, uint8_t, lanes_u8, P4, P64)
HASH(i8, int8_t, lanes_i8, P4, P64)
HASH(u16, uint16_t, lanes_u16, P2, P32)
HASH(i16, int16_t, lanes_i16, P2, P32)
HASH(i32, int32_t, lanes_i32, P1, P16)

#endif
