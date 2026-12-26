/* Internal compiler/runtime entry protocol. Hosts call guarded Scala exports.
 */
#ifndef SCALANATIVE_EXTERNAL_THREADS_H
#define SCALANATIVE_EXTERNAL_THREADS_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef uintptr_t scalanative_thread_scope_t;
enum {
    SCALANATIVE_THREAD_SUCCESS = 0,
    SCALANATIVE_THREAD_NOT_INITIALIZED,
    SCALANATIVE_THREAD_INVALID_OPERATION,
    SCALANATIVE_THREAD_UNSUPPORTED_STACK,
    SCALANATIVE_THREAD_RESOURCE_FAILURE
};
scalanative_thread_scope_t scalanative_enter_managed_automatic(void);
void scalanative_leave_managed(scalanative_thread_scope_t scope);
/* Nonzero while a guarded Scala entry is active on the current OS thread. */
int scalanative_in_managed_scope(void);
/* Gracefully shuts down the Scala Native runtime and GC before dynamic library
 * unload (`dlclose` / `FreeLibrary`). Must be called outside any managed scope
 * once all Scala threads and host calls into the library have quiesced.
 * Returns SCALANATIVE_THREAD_SUCCESS (idempotent on repeated calls) or
 * SCALANATIVE_THREAD_INVALID_OPERATION if called while initializing or inside
 * a managed scope. */
int scalanative_deinit(void);
#ifdef __cplusplus
}
#endif
#endif
