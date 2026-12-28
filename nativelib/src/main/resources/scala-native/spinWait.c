#include <stdatomic.h>

/* Tells the processor that the calling thread is waiting for a store of another
 * thread. The hints below need no processor feature: where a processor doesn't
 * know them they do nothing. */
void scalanative_spin_wait(void) {
#if defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#elif defined(__aarch64__)
    /* `yield` does nothing on most of these processors. */
    __asm__ __volatile__("isb" ::: "memory");
#elif defined(__arm__) && defined(__ARM_ARCH) && __ARM_ARCH >= 7
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__riscv)
    /* `pause`, spelled as the `fence` that older assemblers and processors
     * without the extension take it for. */
    __asm__ __volatile__(".4byte 0x0100000f" ::: "memory");
#else
    atomic_signal_fence(memory_order_seq_cst);
#endif
}
