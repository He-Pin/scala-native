// CBMC prelude header: maps Clang C11 `__c11_atomic_*` intrinsics cleanly to
// sequential CPROVER accesses for single-threaded pure-policy/grouping proofs
// (concurrent weak-memory interleavings are separately verified by Layer-6
// GenMC RC11/ARMv8 DPOR).
#ifdef __CPROVER__
#include <stdatomic.h>
#undef atomic_init
#define atomic_init(p, v) (*(p) = (v))
#undef atomic_load_explicit
#define atomic_load_explicit(p, mo) (*(p))
#undef atomic_store_explicit
#define atomic_store_explicit(p, v, mo) (*(p) = (v))
#undef atomic_fetch_add_explicit
#define atomic_fetch_add_explicit(p, v, mo)                                    \
    ({                                                                         \
        __typeof__(*(p)) _old = *(p);                                          \
        *(p) = _old + (v);                                                     \
        _old;                                                                  \
    })
#undef atomic_fetch_sub_explicit
#define atomic_fetch_sub_explicit(p, v, mo)                                    \
    ({                                                                         \
        __typeof__(*(p)) _old = *(p);                                          \
        *(p) = _old - (v);                                                     \
        _old;                                                                  \
    })
#undef atomic_fetch_or_explicit
#define atomic_fetch_or_explicit(p, v, mo)                                     \
    ({                                                                         \
        __typeof__(*(p)) _old = *(p);                                          \
        *(p) = _old | (v);                                                     \
        _old;                                                                  \
    })
#undef atomic_fetch_and_explicit
#define atomic_fetch_and_explicit(p, v, mo)                                    \
    ({                                                                         \
        __typeof__(*(p)) _old = *(p);                                          \
        *(p) = _old & (v);                                                     \
        _old;                                                                  \
    })
#undef atomic_flag_test_and_set_explicit
#define atomic_flag_test_and_set_explicit(p, mo)                               \
    ({                                                                         \
        _Bool *_fp = (_Bool *)(void *)(p);                                     \
        _Bool _old = *_fp;                                                     \
        *_fp = 1;                                                              \
        _old;                                                                  \
    })
#undef atomic_flag_clear_explicit
#define atomic_flag_clear_explicit(p, mo) ((void)(*(_Bool *)(void *)(p) = 0))
#endif
