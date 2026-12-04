#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Called only inside LLAM's existing native guard. A local executor may share
 * a Cell between tasks on one M; a snapshot must not be interrupted halfway.
 * No allocation, callback, blocking or task-local state occurs here. */
void cavo_rt_cell_copy(void *output, const void *input, uint64_t size)
{
    if (size != 0) memmove(output, input, (size_t)size);
}

void cavo_rt_cell_replace(void *output, void *storage, const void *input, uint64_t size)
{
    if (size == 0) return;
    memmove(output, storage, (size_t)size);
    memmove(storage, input, (size_t)size);
}
