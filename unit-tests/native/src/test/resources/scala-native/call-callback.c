// The exception that escapes `fn` unwinds through this frame. The barrier keeps
// the call from becoming a tail call, which would leave no frame to cross.
void scalanative_test_call_callback(void (*fn)(void)) {
    fn();
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("");
#endif
}
