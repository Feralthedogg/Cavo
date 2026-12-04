#define _POSIX_C_SOURCE 200809L
#include "cavo.h"
#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdbool.h>
#if defined(CAVO_WITH_LLAM)
#include <llam/runtime.h>
#endif
#if defined(_WIN32)
#include <windows.h>
static SRWLOCK sync_mutex = SRWLOCK_INIT;
#else
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
static pthread_mutex_t sync_mutex = PTHREAD_MUTEX_INITIALIZER;
static struct sigaction original_sigpipe;
#endif

/* Published before root admission and cleared only after root/child join. */
static bool io_active;
#if defined(CAVO_WITH_LLAM)
static llam_mutex_t *managed_mutex;
#endif

static int set_pipe_policy(bool enable)
{
#if !defined(_WIN32)
    if (enable) {
        struct sigaction action = {0};
        action.sa_handler = SIG_IGN;
        if (sigemptyset(&action.sa_mask) != 0 ||
            sigaction(SIGPIPE, &action, &original_sigpipe) != 0) return errno;
    } else if (sigaction(SIGPIPE, &original_sigpipe, NULL) != 0) {
        return errno;
    }
#else
    (void)enable;
#endif
    return 0;
}

int32_t cavo_rt_io_initialize(void *runtime)
{
    if (io_active) return EBUSY;
    int error = set_pipe_policy(true);
    if (error != 0) return error;
#if defined(CAVO_WITH_LLAM)
    managed_mutex = llam_runtime_mutex_create((llam_runtime_t *)runtime);
    if (managed_mutex == NULL) {
        error = errno != 0 ? errno : EIO;
        if (set_pipe_policy(false) != 0) cavo_rt_abort();
        return error;
    }
#else
    (void)runtime;
#endif
    io_active = true;
    return 0;
}

int32_t cavo_rt_io_finalize(void)
{
    if (!io_active) return 0;
#if defined(CAVO_WITH_LLAM)
    if (llam_mutex_destroy(managed_mutex) != 0) return errno != 0 ? errno : EIO;
    managed_mutex = NULL;
#endif
    int error = set_pipe_policy(false);
    io_active = false;
    return error;
}

void *cavo_rt_io_mutex(void)
{
#if defined(CAVO_WITH_LLAM)
    return managed_mutex;
#else
    return NULL;
#endif
}

void *cavo_rt_io_handle(int32_t stream)
{
#if defined(_WIN32)
    return GetStdHandle(stream == 1 ? STD_OUTPUT_HANDLE : STD_ERROR_HANDLE);
#else
    (void)stream;
    return NULL;
#endif
}

int32_t cavo_rt_io_validate(int32_t stream, uint64_t length, int32_t newline)
{
    if (stream != 1 && stream != 2) return EINVAL;
    if (length > (uint64_t)INT64_MAX - (newline != 0 ? 1U : 0U)) return EOVERFLOW;
    return 0;
}

int32_t cavo_rt_io_error(int64_t result)
{
    if (result == 0) return EIO;
    return errno != 0 ? errno : EIO;
}

int32_t cavo_rt_io_validate_prefix(uint64_t length, uint64_t available)
{
    return length <= available ? 0 : EINVAL;
}

int32_t cavo_rt_io_error_kind(int32_t error)
{
    if (error == ECANCELED || error == ETIMEDOUT) return 2;
    if (error == EINTR || error == EAGAIN || error == EWOULDBLOCK) return 1;
    return 0;
}

uint64_t cavo_rt_format_i64(int64_t value, void *buffer)
{
    unsigned char *output = buffer;
    unsigned char reversed[20];
    size_t digits = 0;
    uint64_t magnitude = (uint64_t)value;
    /* Unsigned subtraction also handles INT64_MIN without signed overflow. */
    if (value < 0) magnitude = UINT64_C(0) - magnitude;
    do {
        reversed[digits++] = (unsigned char)('0' + magnitude % 10);
        magnitude /= 10;
    } while (magnitude != 0);
    size_t length = 0;
    if (value < 0) output[length++] = '-';
    while (digits != 0) output[length++] = reversed[--digits];
    return (uint64_t)length;
}

static int64_t write_chunk(int32_t stream, const void *data, uint32_t length)
{
#if defined(_WIN32)
    DWORD written = 0;
    if (WriteFile(cavo_rt_io_handle(stream), data, length, &written, NULL)) return written;
    DWORD error = GetLastError();
    errno = error == ERROR_BROKEN_PIPE || error == ERROR_NO_DATA ? EPIPE : EIO;
    return -1;
#else
    return (int64_t)write(stream, data, length);
#endif
}

static int write_segment(int32_t stream, const unsigned char *data,
                         uint64_t length, uint64_t *written)
{
    uint64_t offset = 0;
    while (offset < length) {
        uint64_t remaining = length - offset;
        uint32_t chunk = (uint32_t)(remaining < UINT64_C(1048576)
                                     ? remaining : UINT64_C(1048576));
        int64_t count = write_chunk(stream, data + offset, chunk);
        if (count > 0) {
            if ((uint64_t)count > chunk) return EIO;
            offset += (uint64_t)count;
            *written += (uint64_t)count;
        } else if (count == 0) {
            return EIO;
        } else if (errno != EINTR) {
            return errno != 0 ? errno : EIO;
        }
    }
    return 0;
}

int32_t cavo_rt_io_format_error(int32_t kind)
{
    return kind == 1 ? EOVERFLOW : EINVAL;
}

int32_t cavo_rt_io_lock_sync(void)
{
#if defined(_WIN32)
    AcquireSRWLockExclusive(&sync_mutex);
    return 0;
#else
    return pthread_mutex_lock(&sync_mutex);
#endif
}

int32_t cavo_rt_io_unlock_sync(void)
{
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&sync_mutex);
    return 0;
#else
    return pthread_mutex_unlock(&sync_mutex);
#endif
}

int64_t cavo_rt_io_write_chunk_sync(int32_t stream, const void *data, uint64_t length)
{
    if (length > UINT32_MAX) { errno = EINVAL; return -1; }
    int64_t count;
    do { count = write_chunk(stream, data, (uint32_t)length); }
    while (count < 0 && errno == EINTR);
    return count;
}

int32_t cavo_rt_io_write_sync(int32_t stream, const void *data, uint64_t length,
                            int32_t newline, uint64_t *written)
{
    if (written == NULL) return EINVAL;
    *written = 0;
    int error = cavo_rt_io_validate(stream, length, newline);
    if (error != 0 || (data == NULL && length != 0)) return error != 0 ? error : EINVAL;
#if defined(_WIN32)
    AcquireSRWLockExclusive(&sync_mutex);
#else
    error = pthread_mutex_lock(&sync_mutex);
    if (error != 0) return error;
#endif
    error = write_segment(stream, data, length, written);
    if (error == 0 && newline != 0) {
        error = write_segment(stream, (const unsigned char *)"\n", 1, written);
    }
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&sync_mutex);
#else
    int unlock_error = pthread_mutex_unlock(&sync_mutex);
    if (error == 0) error = unlock_error;
#endif
    return error;
}
