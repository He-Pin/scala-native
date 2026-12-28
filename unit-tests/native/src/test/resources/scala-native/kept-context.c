// A library that keeps the context pointers it is given.

#include <stdint.h>

static void *contexts[256];

int test_library_set_context(int index, void *context) {
    contexts[index] = context;
    return 0;
}

int test_library_set_data(int index, long long data) {
    contexts[index] = (void *)(intptr_t)data;
    return 0;
}

void *test_library_get_context(int index) { return contexts[index]; }
