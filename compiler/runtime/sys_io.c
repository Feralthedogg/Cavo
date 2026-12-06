#define _POSIX_C_SOURCE 200809L
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#endif
#include "cavo.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_WIN32)
#include <winsock2.h>
#endif

#if defined(CAVO_WITH_LLAM)
#include <llam/runtime.h>
#endif
#if defined(__APPLE__) && defined(CAVO_WITH_LLAM)
#include <sys/event.h>
#endif

#if !defined(_WIN32)
#include <arpa/inet.h>
#include <dirent.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#if defined(_WIN32)
#include <windows.h>
#include <bcrypt.h>
#elif defined(__APPLE__) || defined(__linux__)
#include <sys/random.h>
#endif

enum { CAVO_PATH_LIMIT = 4096, CAVO_ENV_NAME_LIMIT = 4096 };

int32_t cavo_rt_sys_hash_seed(void *first, void *second)
{
    uint64_t seed[2];
#if defined(__APPLE__)
    if (getentropy(seed, sizeof seed) != 0) return errno;
#elif defined(__linux__)
    ssize_t count = getrandom(seed, sizeof seed, GRND_NONBLOCK);
    if (count < 0) return errno;
    if ((size_t)count != sizeof seed) return EIO;
#elif defined(_WIN32)
    if (BCryptGenRandom(NULL, (PUCHAR)seed, (ULONG)sizeof seed,
                        BCRYPT_USE_SYSTEM_PREFERRED_RNG) != 0) return EIO;
#else
    return ENOTSUP;
#endif
    // Commit both output words only after the OS supplied the full seed.
    memcpy(first, &seed[0], sizeof seed[0]);
    memcpy(second, &seed[1], sizeof seed[1]);
    return 0;
}

int32_t cavo_rt_env_var_len(const char *name, uint64_t name_len, uint64_t *out_len)
{
    if (out_len == NULL) return 0;
    *out_len = 0;
    if (name == NULL || name_len == 0 || name_len >= CAVO_ENV_NAME_LIMIT) return 0;
    if (memchr(name, '\0', (size_t)name_len) != NULL) return 0;
    char key[CAVO_ENV_NAME_LIMIT];
    memcpy(key, name, (size_t)name_len);
    key[name_len] = '\0';
    const char *value = getenv(key);
    if (value == NULL) return 0;
    *out_len = (uint64_t)strlen(value);
    return 1;
}

int32_t cavo_rt_env_var_copy(const char *name, uint64_t name_len, void *dst,
                             uint64_t cap, uint64_t *out_len)
{
    if (out_len == NULL) return 0;
    *out_len = 0;
    if (name == NULL || name_len == 0 || name_len >= CAVO_ENV_NAME_LIMIT) return 0;
    if (memchr(name, '\0', (size_t)name_len) != NULL) return 0;
    char key[CAVO_ENV_NAME_LIMIT];
    memcpy(key, name, (size_t)name_len);
    key[name_len] = '\0';
    const char *value = getenv(key);
    if (value == NULL) return 0;
    size_t len = strlen(value);
    *out_len = (uint64_t)len;
    if (len > cap) return 2;
    if (len != 0 && dst != NULL) memcpy(dst, value, len);
    return 1;
}

int32_t cavo_rt_sys_prepare_path(const char *path, uint64_t len, char *out, uint64_t cap)
{
    if (out == NULL || cap < 2 || (path == NULL && len != 0)) return EINVAL;
    if (len == 0) return ENOENT;
    if (len >= cap) return ENAMETOOLONG;
    if (memchr(path, '\0', (size_t)len) != NULL) return EINVAL;
    memcpy(out, path, (size_t)len);
    out[len] = '\0';
    return 0;
}

int32_t cavo_rt_sys_open_flags(int32_t mode)
{
    int flags;
    switch (mode) {
    case 0: flags = O_RDONLY; break;
    case 1: flags = O_WRONLY | O_CREAT | O_TRUNC; break;
    case 2: flags = O_WRONLY | O_CREAT | O_APPEND; break;
#if !defined(_WIN32)
    case 3: flags = O_RDWR; break;
    case 4: flags = O_RDWR | O_CREAT; break;
#endif
    default: return -1;
    }
#if !defined(_WIN32)
    flags |= O_CLOEXEC;
#endif
    return flags;
}

int32_t cavo_rt_sys_errno(void)
{
    return errno != 0 ? errno : EIO;
}

int32_t cavo_rt_sys_error_kind(int32_t error, int32_t has_deadline)
{
    if (error == ECANCELED) return 2;
    if (error == ETIMEDOUT) return has_deadline != 0 ? 0 : 2;
    if (error == EINTR || error == EAGAIN || error == EWOULDBLOCK) return 1;
    return 0;
}

int32_t cavo_rt_sys_is_timeout(int32_t error)
{
    return error == ETIMEDOUT ? 1 : 0;
}

int32_t cavo_rt_sys_net_disconnected(int32_t error)
{
#if defined(_WIN32)
    if (error == WSAECONNRESET || error == WSAECONNABORTED ||
        error == WSAENOTCONN || error == WSAESHUTDOWN) return 1;
#endif
    return error == EPIPE || error == ECONNRESET || error == ECONNABORTED || error == ENOTCONN;
}

int32_t cavo_rt_sys_net_transient_accept(int32_t error)
{
    enum { ACCEPT_FAIL, ACCEPT_RETRY, ACCEPT_BACKOFF };
    if (error == EMFILE || error == ENFILE || error == ENOBUFS || error == ENOMEM) return ACCEPT_BACKOFF;
    if (error == EINTR || error == EAGAIN || error == EWOULDBLOCK ||
        error == ECONNABORTED || error == ECONNRESET) return ACCEPT_RETRY;
#if defined(__linux__)
    if (error == ENETDOWN || error == EPROTO || error == ENOPROTOOPT ||
        error == EHOSTDOWN || error == ENONET || error == EHOSTUNREACH || error == ENETUNREACH) return ACCEPT_RETRY;
#endif
    return ACCEPT_FAIL;
}

void cavo_rt_sys_unpack_stat(const void *stat_buf, uint64_t *out_size, uint32_t *out_kind)
{
    if (out_size == NULL || out_kind == NULL || stat_buf == NULL) return;
    const unsigned char *raw = stat_buf;
    uint64_t size = 0;
    uint32_t type = 0;
    memcpy(&size, raw, sizeof size);
    memcpy(&type, raw + 36, sizeof type);
    *out_size = size;
    *out_kind = type;
}

#if !defined(_WIN32)
static int host_now_ns(uint64_t *now)
{
    struct timespec value;
    if (clock_gettime(CLOCK_MONOTONIC, &value) != 0) return cavo_rt_sys_errno();
    uint64_t nanos = (uint64_t)value.tv_nsec;
    if (value.tv_sec < 0 || (uint64_t)value.tv_sec > (UINT64_MAX - nanos) / UINT64_C(1000000000)) {
        return EOVERFLOW;
    }
    *now = (uint64_t)value.tv_sec * UINT64_C(1000000000) + nanos;
    return 0;
}

static int deadline_timeout(uint64_t deadline, int *milliseconds)
{
    uint64_t now;
    int error = host_now_ns(&now);
    if (error != 0) return error;
    if (now >= deadline) return ETIMEDOUT;
    uint64_t timeout = (deadline - now - 1) / UINT64_C(1000000) + 1;
    *milliseconds = timeout > (uint64_t)INT_MAX ? INT_MAX : (int)timeout;
    return 0;
}

static int wait_socket(int fd, short events, uint64_t deadline_ns)
{
    for (;;) {
        int timeout = -1;
        if (deadline_ns != UINT64_MAX) {
            int error = deadline_timeout(deadline_ns, &timeout);
            if (error != 0) return error;
        }
        struct pollfd pfd = {.fd = fd, .events = events, .revents = 0};
        int ready = poll(&pfd, 1, timeout);
        if (ready > 0) return 0;
        if (ready < 0 && errno != EINTR) return cavo_rt_sys_errno();
    }
}

static bool stream_would_block(int fd, int error, bool known_socket)
{
    if (error != EAGAIN && error != EWOULDBLOCK) return false;
    if (known_socket) return true;
    int type;
    socklen_t size = sizeof type;
    return getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &size) == 0 && type == SOCK_STREAM;
}

int32_t cavo_rt_sys_read_sync(int64_t fd, void *buf, uint64_t len, int32_t has_deadline,
                              uint64_t deadline_ns, uint64_t *out_n)
{
    if (out_n == NULL) return EINVAL;
    *out_n = 0;
    if (fd < 0 || fd > INT_MAX) return EBADF;
    if (len == 0) return 0;
    if (buf == NULL) return EINVAL;
    size_t chunk = (size_t)(len > UINT64_C(1048576) ? UINT64_C(1048576) : len);
    uint64_t deadline = has_deadline ? deadline_ns : UINT64_MAX;
    if (has_deadline != 0) {
        int wait_err = wait_socket((int)fd, POLLIN, deadline);
        if (wait_err != 0) return wait_err;
    }
    for (;;) {
        ssize_t n = read((int)fd, buf, chunk);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return 0;
        }
        int error = cavo_rt_sys_errno();
        if (error == EINTR && !has_deadline) continue;
        if (error != EINTR && !stream_would_block((int)fd, error, false)) return error;
        int wait_err = wait_socket((int)fd, POLLIN, deadline);
        if (wait_err != 0) return wait_err;
    }
}

static int set_fd_flags(int fd, int flags)
{
    int status;
    do { status = fcntl(fd, F_SETFL, flags); } while (status < 0 && errno == EINTR);
    return status == 0 ? 0 : cavo_rt_sys_errno();
}

static int32_t write_sync(int64_t fd, const void *buf, uint64_t len, uint64_t deadline,
                          uint64_t *out_n, bool stream)
{
    if (out_n == NULL) return EINVAL;
    *out_n = 0;
    if (fd < 0 || fd > INT_MAX) return EBADF;
    if (len == 0) return 0;
    if (buf == NULL) return EINVAL;
    size_t chunk = (size_t)(len > UINT64_C(1048576) ? UINT64_C(1048576) : len);
    int flags = 0;
#if defined(MSG_NOSIGNAL)
    flags |= MSG_NOSIGNAL;
#endif
    for (;;) {
        if (deadline != UINT64_MAX) {
            uint64_t now;
            int error = host_now_ns(&now);
            if (error != 0) return error;
            if (now >= deadline) return ETIMEDOUT;
        }
        // A stream keeps O_NONBLOCK for its lifetime. A successful short
        // write is returned immediately, including after a readiness wait.
        ssize_t n = stream ? send((int)fd, buf, chunk, flags) : write((int)fd, buf, chunk);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return 0;
        }
        int error = cavo_rt_sys_errno();
        if (error == EINTR) continue;
        if (!stream_would_block((int)fd, error, stream)) return error;
        int wait_err = wait_socket((int)fd, POLLOUT, deadline);
        if (wait_err != 0) return wait_err;
    }
}

int32_t cavo_rt_sys_write_sync(int64_t fd, const void *buf, uint64_t len, int32_t has_deadline,
                               uint64_t deadline, uint64_t *out_n)
{
    return write_sync(fd, buf, len, has_deadline ? deadline : UINT64_MAX, out_n, has_deadline != 0);
}

int32_t cavo_rt_sys_net_write_sync(int64_t fd, const void *buf, uint64_t len, int32_t has_deadline,
                                   uint64_t deadline, uint64_t *out_n)
{
    return write_sync(fd, buf, len, has_deadline ? deadline : UINT64_MAX, out_n, true);
}

#if defined(__APPLE__) && defined(CAVO_WITH_LLAM)
// A kqueue descriptor becomes readable when its socket or timer is ready.
// The managed caller can then use LLAM's indefinite kqueue watch without
// occupying a blocking worker for the duration of a socket deadline.
static int32_t watch_darwin_stream(int fd, bool writing, uint64_t deadline, int32_t *out_queue)
{
    struct kevent events[2];
    EV_SET(&events[0], (uintptr_t)fd, writing ? EVFILT_WRITE : EVFILT_READ, EV_ADD | EV_ONESHOT, 0, 0, NULL);
    int count = 1;
    if (deadline != UINT64_MAX) {
        uint64_t now = llam_now_ns();
        if (now >= deadline) return ETIMEDOUT;
        uint64_t left = deadline - now;
        intptr_t remaining = (intptr_t)(left > INT64_MAX ? INT64_MAX : left);
        EV_SET(&events[1], 1, EVFILT_TIMER, EV_ADD | EV_ONESHOT, NOTE_NSECONDS, remaining, NULL);
        count = 2;
    }
    int queue = kqueue();
    if (queue < 0) return cavo_rt_sys_errno();
    if (fcntl(queue, F_SETFD, FD_CLOEXEC) < 0 || kevent(queue, events, count, NULL, 0, NULL) < 0) {
        int error = cavo_rt_sys_errno();
        (void)close(queue);
        return error;
    }
    *out_queue = queue;
    return 0;
}

int32_t cavo_rt_sys_darwin_stream_try(void *context, int32_t fd, void *buffer, uint64_t length,
                                      int32_t writing, uint64_t deadline, uint64_t *out_n, int32_t *out_queue)
{
    *out_queue = -1;
    if (deadline != UINT64_MAX && llam_now_ns() >= deadline) return ETIMEDOUT;
    // Cavo configures SO_NOSIGPIPE on accepted and connected Darwin streams.
    ssize_t amount = writing ? send(fd, buffer, (size_t)length, MSG_DONTWAIT)
                             : recv(fd, buffer, (size_t)length, MSG_DONTWAIT);
    if (amount >= 0) {
        if ((uint64_t)amount > length) cavo_rt_abort();
        *out_n = (uint64_t)amount;
        return 0;
    }
    int error = cavo_rt_sys_errno();
    if (error != EAGAIN && error != EWOULDBLOCK) return error;
    uint64_t inherited = cavo_task_deadline(context);
    return watch_darwin_stream(fd, writing != 0, inherited < deadline ? inherited : deadline, out_queue);
}
#endif

int32_t cavo_rt_sys_close_sync(int64_t fd)
{
    if (fd < 0) return 0;
    if (fd > INT_MAX) return EBADF;
    return close((int)fd) == 0 ? 0 : cavo_rt_sys_errno();
}

int32_t cavo_rt_sys_fs_open_sync(const char *cpath, int32_t mode, int64_t *out_handle)
{
    if (out_handle == NULL || cpath == NULL) return EINVAL;
    *out_handle = -1;
    int flags = cavo_rt_sys_open_flags(mode);
    if (flags < 0) return EINVAL;
    int fd;
    do { fd = open(cpath, flags, (mode_t)0644); } while (fd < 0 && errno == EINTR);
    if (fd < 0) return cavo_rt_sys_errno();
    *out_handle = (int64_t)fd;
    return 0;
}

int32_t cavo_rt_sys_fs_stat_sync(const char *cpath, uint64_t *out_size, uint32_t *out_kind)
{
    if (cpath == NULL || out_size == NULL || out_kind == NULL) return EINVAL;
    *out_size = 0;
    *out_kind = 0;
    struct stat st;
    if (stat(cpath, &st) != 0) return cavo_rt_sys_errno();
    *out_size = st.st_size < 0 ? 0 : (uint64_t)st.st_size;
    if (S_ISREG(st.st_mode)) *out_kind = 1;
    else if (S_ISDIR(st.st_mode)) *out_kind = 2;
    else if (S_ISLNK(st.st_mode)) *out_kind = 3;
    else *out_kind = 4;
    return 0;
}

int32_t cavo_rt_sys_fs_remove(const char *cpath)
{
    if (cpath == NULL) return EINVAL;
    return unlink(cpath) == 0 ? 0 : cavo_rt_sys_errno();
}

static int32_t sync_fd(int fd)
{
    int status;
    do { status = fsync(fd); } while (status < 0 && errno == EINTR);
    return status == 0 ? 0 : cavo_rt_sys_errno();
}

int32_t cavo_rt_sys_fs_sync(int64_t fd)
{
    if (fd < 0 || fd > INT_MAX) return EBADF;
#ifdef F_FULLFSYNC
    // Flush the device cache when the filesystem supports it.
    int status;
    do { status = fcntl((int)fd, F_FULLFSYNC); } while (status < 0 && errno == EINTR);
    if (status == 0) return 0;
    if (errno != ENOTSUP && errno != EINVAL) return cavo_rt_sys_errno();
#endif
    return sync_fd((int)fd);
}

/* These job layouts match the 64-bit native emitter's stack records. */
typedef struct {
    int64_t fd;
    uint64_t value;
    uint64_t *out;
    int32_t operation;
} FileControlJob;

typedef struct {
    int64_t fd;
    uint64_t offset;
    void *buffer;
    uint64_t length;
    uint64_t *count;
} PositionedJob;

_Static_assert(sizeof(off_t) >= 8 && sizeof(void *) == 8, "file I/O native ABI");
_Static_assert(sizeof(FileControlJob) == 32 && offsetof(FileControlJob, operation) == 24,
               "file control job ABI");
_Static_assert(sizeof(PositionedJob) == 40 && offsetof(PositionedJob, count) == 32,
               "positioned I/O job ABI");

static int32_t lock_exclusive(int fd, uint64_t *out)
{
    int status;
    do { status = flock(fd, LOCK_EX | LOCK_NB); } while (status < 0 && errno == EINTR);
    if (status == 0) {
        *out = 1;
        return 0;
    }
    return errno == EWOULDBLOCK || errno == EAGAIN ? 0 : cavo_rt_sys_errno();
}

static int32_t regular_file_size(int fd, uint64_t *out)
{
    struct stat properties;
    if (fstat(fd, &properties) != 0) return cavo_rt_sys_errno();
    if (!S_ISREG(properties.st_mode) || properties.st_size < 0) return EINVAL;
    *out = (uint64_t)properties.st_size;
    return 0;
}

int32_t cavo_rt_sys_fs_control(const void *arg)
{
    const FileControlJob *job = arg;
    *job->out = 0;
    if (job->fd < 0 || job->fd > INT_MAX) return EBADF;
    int fd = (int)job->fd;
    if (job->operation == 2) return lock_exclusive(fd, job->out);
    if (job->operation == 3) return regular_file_size(fd, job->out);
    if (job->value > INT64_MAX) return EOVERFLOW;
    if (job->operation == 0) {
        off_t position = lseek(fd, (off_t)job->value, SEEK_SET);
        if (position < 0) return cavo_rt_sys_errno();
        *job->out = (uint64_t)position;
        return 0;
    }
    if (job->operation != 1) return EINVAL;
    int status;
    do { status = ftruncate(fd, (off_t)job->value); } while (status < 0 && errno == EINTR);
    return status == 0 ? 0 : cavo_rt_sys_errno();
}

static int32_t positioned(const PositionedJob *job, bool write)
{
    *job->count = 0;
    if (job->fd < 0 || job->fd > INT_MAX) return EBADF;
    if (job->offset > INT64_MAX) return EOVERFLOW;
    int fd = (int)job->fd;
    if (write) {
        int flags = fcntl(fd, F_GETFL);
        if (flags < 0) return cavo_rt_sys_errno();
        // Some kernels implement pwrite on an append descriptor as append.
        if ((flags & O_APPEND) != 0) return EINVAL;
    }
    size_t length = job->length > SSIZE_MAX ? (size_t)SSIZE_MAX : (size_t)job->length;
    off_t offset = (off_t)job->offset;
    ssize_t count;
    do {
        count = write ? pwrite(fd, job->buffer, length, offset)
                      : pread(fd, job->buffer, length, offset);
    } while (count < 0 && errno == EINTR);
    if (count < 0) return cavo_rt_sys_errno();
    *job->count = (uint64_t)count;
    return 0;
}

int32_t cavo_rt_sys_fs_read_at(const void *arg) { return positioned(arg, false); }
int32_t cavo_rt_sys_fs_write_at(const void *arg) { return positioned(arg, true); }

int32_t cavo_rt_sys_fs_rename(const void *arg)
{
    const char *const *paths = arg;
    return rename(paths[0], paths[1]) == 0 ? 0 : cavo_rt_sys_errno();
}

int32_t cavo_rt_sys_fs_sync_dir(const void *arg)
{
    int fd;
    do { fd = open(arg, O_RDONLY | O_DIRECTORY | O_CLOEXEC); } while (fd < 0 && errno == EINTR);
    if (fd < 0) return cavo_rt_sys_errno();
    int32_t status = sync_fd(fd);
    int32_t closed = cavo_rt_sys_close_sync(fd);
    return status != 0 ? status : closed;
}

typedef struct {
    const char *name;
    uint64_t length;
} NameJob;

typedef struct {
    NameJob source;
    uint8_t *data;
    uint64_t capacity;
    uint64_t *count;
} NameBufferJob;

typedef struct {
    NameBufferJob buffer;
    uint16_t port;
    uint64_t deadline;
} ResolveJob;

_Static_assert(sizeof(NameJob) == 16 && offsetof(NameJob, length) == 8, "name job ABI");
_Static_assert(sizeof(NameBufferJob) == 40 && offsetof(NameBufferJob, count) == 32,
               "name buffer job ABI");
_Static_assert(sizeof(ResolveJob) == 56 && offsetof(ResolveJob, port) == 40 &&
               offsetof(ResolveJob, deadline) == 48, "resolver job ABI");

int32_t cavo_rt_sys_fs_create_dir(const void *arg)
{
    const NameJob *job = arg;
    char path[CAVO_PATH_LIMIT];
    int error = cavo_rt_sys_prepare_path(job->name, job->length, path, sizeof path);
    if (error != 0) return error;
    return mkdir(path, 0777) == 0 ? 0 : cavo_rt_sys_errno();
}

static int32_t list_names(DIR *dir, const NameBufferJob *job, uint64_t *length)
{
    const uint64_t limit = 1u << 20;
    uint64_t used = 0;
    for (;;) {
        errno = 0;
        const struct dirent *entry = readdir(dir);
        if (entry == NULL) {
            *length = used;
            return errno;
        }
        const char *name = entry->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        size_t bytes = strlen(name) + 1;
        if (bytes > limit - used) return EOVERFLOW;
        if (used + bytes <= job->capacity) memcpy(job->data + used, name, bytes);
        used += bytes;
    }
}

int32_t cavo_rt_sys_fs_read_dir(const void *arg)
{
    const NameBufferJob *job = arg;
    *job->count = 0;
    char path[CAVO_PATH_LIMIT];
    int error = cavo_rt_sys_prepare_path(job->source.name, job->source.length, path, sizeof path);
    if (error != 0) return error;
    DIR *directory = opendir(path);
    if (directory == NULL) return cavo_rt_sys_errno();
    uint64_t length = 0;
    error = list_names(directory, job, &length);
    int closed = closedir(directory);
    if (error != 0) return error;
    if (closed != 0) return cavo_rt_sys_errno();
    *job->count = length;
    return length > job->capacity ? ERANGE : 0;
}

static void *remove_blocking_cb(void *arg)
{
    return (void *)(intptr_t)cavo_rt_sys_fs_remove((const char *)arg);
}

static void *sync_blocking_cb(void *arg)
{
    int64_t fd = *(const int64_t *)arg;
    return (void *)(intptr_t)cavo_rt_sys_fs_sync(fd);
}

static void *fs_control_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_control(arg); }
static void *fs_read_at_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_read_at(arg); }
static void *fs_write_at_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_write_at(arg); }
static void *fs_rename_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_rename(arg); }
static void *fs_sync_dir_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_sync_dir(arg); }
static void *process_status_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_process_status(arg); }
static void *fs_create_dir_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_create_dir(arg); }
static void *fs_read_dir_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_read_dir(arg); }
static void *net_resolve_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_net_resolve(arg); }
static void *process_output_cb(void *arg) { return (void *)(intptr_t)cavo_rt_sys_process_output(arg); }

void *cavo_rt_sys_blocking_cb(int32_t op)
{
    switch (op) {
    case 0: return (void *)(uintptr_t)&remove_blocking_cb;
    case 1: return (void *)(uintptr_t)&sync_blocking_cb;
    case 2: return (void *)(uintptr_t)&fs_control_cb;
    case 3: return (void *)(uintptr_t)&fs_read_at_cb;
    case 4: return (void *)(uintptr_t)&fs_write_at_cb;
    case 5: return (void *)(uintptr_t)&fs_rename_cb;
    case 6: return (void *)(uintptr_t)&fs_sync_dir_cb;
    case 7: return (void *)(uintptr_t)&process_status_cb;
    case 8: return (void *)(uintptr_t)&fs_create_dir_cb;
    case 9: return (void *)(uintptr_t)&fs_read_dir_cb;
    case 10: return (void *)(uintptr_t)&net_resolve_cb;
    case 11: return (void *)(uintptr_t)&process_output_cb;
    default: return NULL;
    }
}

#if !defined(__linux__)
static int set_cloexec(int fd)
{
    int status;
    do { status = fcntl(fd, F_SETFD, FD_CLOEXEC); } while (status < 0 && errno == EINTR);
    return status == 0 ? 0 : cavo_rt_sys_errno();
}

static int finish_socket_open(int fd)
{
    if (fd < 0) return -1;
    int error = set_cloexec(fd);
    if (error == 0) return fd;
    (void)close(fd);
    errno = error;
    return -1;
}
#endif

static int open_socket(int family, int type)
{
#if defined(__linux__)
    return socket(family, type | SOCK_CLOEXEC, 0);
#else
    return finish_socket_open(socket(family, type, 0));
#endif
}

void cavo_rt_sys_net_configure_stream(int32_t fd)
{
    if (fd < 0) return;
#if defined(SO_NOSIGPIPE)
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
}

// Owned streams enter nonblocking mode before publication. Darwin can block
// a send with MSG_DONTWAIT when the descriptor itself is in blocking mode.
int32_t cavo_rt_sys_net_set_nonblocking(int32_t fd)
{
    if (fd < 0) return EBADF;
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0) return cavo_rt_sys_errno();
    if ((flags & O_NONBLOCK) != 0) return 0;
    return set_fd_flags(fd, flags | O_NONBLOCK);
}

union cavo_socket_addr {
    struct sockaddr generic;
    struct sockaddr_in v4;
    struct sockaddr_in6 v6;
};

static socklen_t fill_socket_addr(union cavo_socket_addr *addr, const uint8_t *ip,
                                  uint64_t ip_len, uint16_t port, uint32_t scope)
{
    memset(addr, 0, sizeof *addr);
    if (ip == NULL) return 0;
    if (ip_len == sizeof addr->v4.sin_addr && scope == 0) {
#if defined(__APPLE__)
        addr->v4.sin_len = sizeof addr->v4;
#endif
        addr->v4.sin_family = AF_INET;
        addr->v4.sin_port = htons(port);
        memcpy(&addr->v4.sin_addr, ip, (size_t)ip_len);
        return (socklen_t)sizeof addr->v4;
    }
    if (ip_len == sizeof addr->v6.sin6_addr) {
#if defined(__APPLE__)
        addr->v6.sin6_len = sizeof addr->v6;
#endif
        addr->v6.sin6_family = AF_INET6;
        addr->v6.sin6_port = htons(port);
        addr->v6.sin6_scope_id = scope;
        memcpy(&addr->v6.sin6_addr, ip, (size_t)ip_len);
        return (socklen_t)sizeof addr->v6;
    }
    return 0;
}

int32_t cavo_rt_sys_net_bind(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                           uint32_t scope, int64_t *out_handle)
{
    if (out_handle == NULL) return EINVAL;
    *out_handle = -1;
    union cavo_socket_addr addr;
    socklen_t len = fill_socket_addr(&addr, ip, ip_len, port, scope);
    if (len == 0) return EINVAL;
    int fd = open_socket(addr.generic.sa_family, SOCK_STREAM);
    if (fd < 0) return cavo_rt_sys_errno();
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    cavo_rt_sys_net_configure_stream(fd);
    int error = cavo_rt_sys_net_set_nonblocking(fd);
    if (error == 0 && (bind(fd, &addr.generic, len) != 0 || listen(fd, 128) != 0))
        error = cavo_rt_sys_errno();
    if (error != 0) {
        (void)close(fd);
        return error;
    }
    *out_handle = (int64_t)fd;
    return 0;
}

int32_t cavo_rt_sys_net_local_port(int64_t fd, uint16_t *out_port)
{
    if (out_port == NULL) return EINVAL;
    *out_port = 0;
    if (fd < 0 || fd > INT_MAX) return EBADF;
    union cavo_socket_addr addr = {0};
    socklen_t len = (socklen_t)sizeof addr;
    if (getsockname((int)fd, &addr.generic, &len) != 0) return cavo_rt_sys_errno();
    if (addr.generic.sa_family == AF_INET) {
        *out_port = ntohs(addr.v4.sin_port);
    } else if (addr.generic.sa_family == AF_INET6) {
        *out_port = ntohs(addr.v6.sin6_port);
    } else {
        return EAFNOSUPPORT;
    }
    return 0;
}

int32_t cavo_rt_sys_net_prepare_connect(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                                       uint32_t scope, void *addr_buf, uint32_t *addr_len,
                                       int32_t *fd_out)
{
    if (addr_buf == NULL || addr_len == NULL || fd_out == NULL) return EINVAL;
    *fd_out = -1;
    union cavo_socket_addr addr;
    socklen_t len = fill_socket_addr(&addr, ip, ip_len, port, scope);
    if (len == 0) return EINVAL;
    int fd = open_socket(addr.generic.sa_family, SOCK_STREAM);
    if (fd < 0) return cavo_rt_sys_errno();
    cavo_rt_sys_net_configure_stream(fd);
    _Static_assert(sizeof addr <= 64, "socket address exceeds native connect scratch buffer");
    memcpy(addr_buf, &addr, len);
    *addr_len = (uint32_t)len;
    *fd_out = fd;
    return 0;
}

int32_t cavo_rt_sys_net_accept_try(int32_t listener)
{
#if defined(__linux__)
    return accept4(listener, NULL, NULL, SOCK_CLOEXEC);
#else
    return finish_socket_open(accept(listener, NULL, NULL));
#endif
}

int32_t cavo_rt_sys_net_accept_sync(int64_t listener, uint64_t deadline, int64_t *out_stream)
{
    if (out_stream == NULL) return EINVAL;
    *out_stream = -1;
    if (listener < 0 || listener > INT_MAX) return EBADF;
    for (;;) {
        int error = wait_socket((int)listener, POLLIN, deadline);
        if (error != 0) return error;
        int fd = cavo_rt_sys_net_accept_try((int)listener);
        if (fd >= 0) {
            cavo_rt_sys_net_configure_stream(fd);
            error = cavo_rt_sys_net_set_nonblocking(fd);
            if (error != 0) { close(fd); return error; }
            *out_stream = fd;
            return 0;
        }
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) return cavo_rt_sys_errno();
    }
}

static int connect_with_deadline(int fd, const struct sockaddr *address, socklen_t length, uint64_t deadline)
{
    if (deadline == UINT64_MAX) {
        int status;
        do { status = connect(fd, address, length); } while (status < 0 && errno == EINTR);
        return status == 0 ? cavo_rt_sys_net_set_nonblocking(fd) : cavo_rt_sys_errno();
    }
    int timeout;
    int error = deadline_timeout(deadline, &timeout);
    if (error != 0) return error;
    error = cavo_rt_sys_net_set_nonblocking(fd);
    if (error != 0) return error;
    if (connect(fd, address, length) != 0) {
        if (errno != EINPROGRESS && errno != EALREADY && errno != EINTR)
            return cavo_rt_sys_errno();
        error = wait_socket(fd, POLLOUT, deadline);
        if (error != 0) return error;
        socklen_t size = sizeof error;
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &error, &size) != 0) return cavo_rt_sys_errno();
        if (error != 0) return error;
    }
    return 0;
}

static int finish_sync_connect(int fd, const void *address, uint32_t length,
                               uint64_t deadline, int64_t *out_stream)
{
    int error = connect_with_deadline(fd, address, (socklen_t)length, deadline);
    if (error != 0) { close(fd); return error; }
    *out_stream = fd;
    return 0;
}

int32_t cavo_rt_sys_net_connect_sync(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                                   uint32_t scope, uint64_t deadline, int64_t *out_stream)
{
    if (out_stream == NULL) return EINVAL;
    *out_stream = -1;
    union cavo_socket_addr addr;
    uint32_t addr_len = 0;
    int32_t fd = -1;
    int32_t err = cavo_rt_sys_net_prepare_connect(ip, ip_len, port, scope, &addr, &addr_len, &fd);
    return err != 0 ? err : finish_sync_connect(fd, &addr, addr_len, deadline, out_stream);
}

static int unix_address(struct sockaddr_un *address, const char *path, uint64_t length, uint32_t *used)
{
    memset(address, 0, sizeof *address);
    int error = cavo_rt_sys_prepare_path(path, length, address->sun_path, sizeof address->sun_path);
    if (error != 0) return error;
    address->sun_family = AF_UNIX;
    *used = (uint32_t)(offsetof(struct sockaddr_un, sun_path) + length + 1);
#if defined(__APPLE__) || defined(__FreeBSD__)
    address->sun_len = (uint8_t)*used;
#endif
    return 0;
}

int32_t cavo_rt_sys_net_unix_bind(const char *path, uint64_t length, int64_t *out)
{
    *out = -1;
    struct sockaddr_un address;
    uint32_t used;
    int error = unix_address(&address, path, length, &used);
    if (error != 0) return error;
    int fd = open_socket(AF_UNIX, SOCK_STREAM);
    if (fd < 0) return cavo_rt_sys_errno();
    error = cavo_rt_sys_net_set_nonblocking(fd);
    if (error == 0 && (bind(fd, (const struct sockaddr *)&address, used) != 0 ||
                       listen(fd, 128) != 0)) error = cavo_rt_sys_errno();
    if (error != 0) { close(fd); return error; }
    *out = fd;
    return 0;
}

int32_t cavo_rt_sys_net_unix_prepare(const char *path, uint64_t length, void *address,
                                    uint32_t *used, int32_t *out)
{
    _Static_assert(sizeof(struct sockaddr_un) <= 128, "Unix address scratch size");
    *out = -1;
    struct sockaddr_un endpoint;
    int error = unix_address(&endpoint, path, length, used);
    if (error != 0) return error;
    int fd = open_socket(AF_UNIX, SOCK_STREAM);
    if (fd < 0) return cavo_rt_sys_errno();
    cavo_rt_sys_net_configure_stream(fd);
    memcpy(address, &endpoint, *used);
    *out = fd;
    return 0;
}

int32_t cavo_rt_sys_net_unix_connect(const char *path, uint64_t length, uint64_t deadline, int64_t *out)
{
    *out = -1;
    struct sockaddr_un address;
    uint32_t used;
    int32_t fd;
    int error = cavo_rt_sys_net_unix_prepare(path, length, &address, &used, &fd);
    return error != 0 ? error : finish_sync_connect(fd, &address, used, deadline, out);
}

int32_t cavo_rt_sys_net_control(int64_t fd, int32_t operation, int32_t value)
{
    if (fd < 0 || fd > INT_MAX) return EBADF;
    int status;
    switch (operation) {
    case 0: status = setsockopt((int)fd, IPPROTO_TCP, TCP_NODELAY, &value, sizeof value); break;
    case 1: status = setsockopt((int)fd, SOL_SOCKET, SO_KEEPALIVE, &value, sizeof value); break;
    case 2:
        if (value < 0 || value > 2) return EINVAL;
        status = shutdown((int)fd, value == 0 ? SHUT_RD : value == 1 ? SHUT_WR : SHUT_RDWR);
        break;
    default: return EINVAL;
    }
    return status == 0 ? 0 : cavo_rt_sys_errno();
}

int32_t cavo_rt_sys_udp_bind(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                            uint32_t scope, int64_t *out_handle)
{
    if (out_handle == NULL) return EINVAL;
    *out_handle = -1;
    union cavo_socket_addr addr;
    socklen_t len = fill_socket_addr(&addr, ip, ip_len, port, scope);
    if (len == 0) return EINVAL;
    int fd = open_socket(addr.generic.sa_family, SOCK_DGRAM);
    if (fd < 0) return cavo_rt_sys_errno();
    if (bind(fd, &addr.generic, len) != 0) {
        int error = cavo_rt_sys_errno();
        (void)close(fd);
        return error;
    }
    *out_handle = fd;
    return 0;
}

int32_t cavo_rt_sys_udp_encode(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                              uint32_t scope, void *endpoint, uint32_t *length)
{
    union cavo_socket_addr addr;
    socklen_t len = fill_socket_addr(&addr, ip, ip_len, port, scope);
    if (len == 0) return EINVAL;
    _Static_assert(sizeof addr <= 64 && _Alignof(union cavo_socket_addr) <= 8,
                   "endpoint exceeds native address storage");
    _Static_assert(sizeof(socklen_t) == sizeof(uint32_t), "unexpected socket ABI length");
    memcpy(endpoint, &addr, len);
    *length = (uint32_t)len;
    return 0;
}

int32_t cavo_rt_sys_udp_decode(const void *endpoint, uint32_t length, uint8_t *out, uint64_t capacity)
{
    if (capacity < 23 || length < sizeof(struct sockaddr) || length > 64) return EINVAL;
    const union cavo_socket_addr *address = endpoint;
    uint16_t port;
    uint32_t scope = 0;
    memset(out, 0, 23);
    if (address->generic.sa_family == AF_INET && length >= sizeof address->v4) {
        out[0] = 4;
        memcpy(out + 1, &address->v4.sin_addr, 4);
        port = ntohs(address->v4.sin_port);
    } else if (address->generic.sa_family == AF_INET6 && length >= sizeof address->v6) {
        out[0] = 16;
        memcpy(out + 1, &address->v6.sin6_addr, 16);
        port = ntohs(address->v6.sin6_port);
        scope = address->v6.sin6_scope_id;
    } else {
        return EAFNOSUPPORT;
    }
    out[17] = (uint8_t)port;
    out[18] = (uint8_t)(port >> 8);
    for (unsigned index = 0; index < 4; ++index)
        out[19 + index] = (uint8_t)(scope >> (8 * index));
    return 0;
}

static int32_t resolver_error(int status)
{
    switch (status) {
    case EAI_AGAIN: return EAGAIN;
    case EAI_MEMORY: return ENOMEM;
    case EAI_NONAME: return ENOENT;
    case EAI_SYSTEM: return cavo_rt_sys_errno();
    default: return EIO;
    }
}

int32_t cavo_rt_sys_net_endpoint(int64_t fd, int32_t peer, uint8_t *output, uint64_t capacity)
{
    if (fd < 0 || fd > INT_MAX) return EBADF;
    union cavo_socket_addr address = {0};
    socklen_t length = sizeof address;
    int status = peer ? getpeername((int)fd, &address.generic, &length)
                      : getsockname((int)fd, &address.generic, &length);
    if (status != 0) return cavo_rt_sys_errno();
    return cavo_rt_sys_udp_decode(&address, length, output, capacity);
}

static int32_t collect_addresses(const struct addrinfo *address, const NameBufferJob *job)
{
    enum { ENDPOINT_BYTES = 23 };
    uint64_t used = 0;
    for (; address != NULL; address = address->ai_next) {
        if (address->ai_family != AF_INET && address->ai_family != AF_INET6) continue;
        union cavo_socket_addr endpoint = {0};
        if (address->ai_addrlen > sizeof endpoint) return EIO;
        if (job->capacity - used < ENDPOINT_BYTES) return EOVERFLOW;
        memcpy(&endpoint, address->ai_addr, address->ai_addrlen);
        int32_t error = cavo_rt_sys_udp_decode(&endpoint, address->ai_addrlen,
                                               job->data + used, job->capacity - used);
        if (error != 0) return error;
        used += ENDPOINT_BYTES;
    }
    if (used == 0) return ENOENT;
    *job->count = used;
    return 0;
}

static int resolve_host(const char *host, uint16_t port, const NameBufferJob *output)
{
    char service[6];
    snprintf(service, sizeof service, "%u", (unsigned)port);
    const struct addrinfo hints = {
        .ai_family = AF_UNSPEC,
        .ai_socktype = SOCK_STREAM,
        .ai_protocol = IPPROTO_TCP,
        .ai_flags = AI_NUMERICSERV,
    };
    struct addrinfo *addresses;
    int status = getaddrinfo(host, service, &hints, &addresses);
    if (status != 0) return resolver_error(status);
    int error = collect_addresses(addresses, output);
    freeaddrinfo(addresses);
    return error;
}

// A system resolver can block beyond the socket deadline. A timed lookup
// gives its worker ownership of the name and result, and bounds abandoned
// lookups independently of the number of application connections.
enum { MAX_TIMED_RESOLVERS = 16, DNS_RESULT_BYTES = 64 * 23 };
static _Atomic unsigned running_resolvers;

typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t ready;
    _Atomic unsigned refs;
    bool done;
    int error;
    uint16_t port;
    uint64_t used;
    char host[CAVO_PATH_LIMIT];
    uint8_t data[DNS_RESULT_BYTES];
} TimedResolve;

static int resolver_cond_init(pthread_cond_t *ready)
{
#if defined(__APPLE__)
    return pthread_cond_init(ready, NULL);
#else
    pthread_condattr_t attributes;
    int error = pthread_condattr_init(&attributes);
    if (error != 0) return error;
    error = pthread_condattr_setclock(&attributes, CLOCK_MONOTONIC);
    if (error == 0) error = pthread_cond_init(ready, &attributes);
    pthread_condattr_destroy(&attributes);
    return error;
#endif
}

static void release_resolver(TimedResolve *work)
{
    if (atomic_fetch_sub_explicit(&work->refs, 1, memory_order_acq_rel) != 1) return;
    pthread_cond_destroy(&work->ready);
    pthread_mutex_destroy(&work->lock);
    free(work);
}

static void *run_resolver(void *argument)
{
    TimedResolve *work = argument;
    NameBufferJob output = {.data = work->data, .capacity = sizeof work->data, .count = &work->used};
    int error = resolve_host(work->host, work->port, &output);
    pthread_mutex_lock(&work->lock);
    work->error = error;
    work->done = true;
    pthread_cond_signal(&work->ready);
    pthread_mutex_unlock(&work->lock);
    atomic_fetch_sub_explicit(&running_resolvers, 1, memory_order_relaxed);
    release_resolver(work);
    return NULL;
}

static int start_resolver(TimedResolve *work)
{
    pthread_attr_t attributes;
    int error = pthread_attr_init(&attributes);
    if (error != 0) return error;
    error = pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
    if (error == 0) {
        pthread_t worker;
        atomic_store_explicit(&work->refs, 2, memory_order_relaxed);
        error = pthread_create(&worker, &attributes, run_resolver, work);
        if (error != 0) atomic_store_explicit(&work->refs, 1, memory_order_relaxed);
    }
    pthread_attr_destroy(&attributes);
    return error;
}

static int resolver_now(uint64_t *now)
{
#if defined(CAVO_WITH_LLAM)
    *now = llam_now_ns();
    return 0;
#else
    return host_now_ns(now);
#endif
}

static int wait_resolver(TimedResolve *work, uint64_t deadline)
{
    for (;;) {
        uint64_t now;
        int error = resolver_now(&now);
        if (error != 0) return error;
        if (now >= deadline) return ETIMEDOUT;
        if (work->done) return work->error;
        uint64_t ticks = deadline - now;
#if !defined(__APPLE__)
        uint64_t native_now;
        error = host_now_ns(&native_now);
        if (error != 0) return error;
        if (ticks > UINT64_MAX - native_now) return EOVERFLOW;
        ticks += native_now;
#endif
        struct timespec delay = {.tv_sec = (time_t)(ticks / UINT64_C(1000000000)),
                                 .tv_nsec = (long)(ticks % UINT64_C(1000000000))};
#if defined(__APPLE__)
        error = pthread_cond_timedwait_relative_np(&work->ready, &work->lock, &delay);
#else
        error = pthread_cond_timedwait(&work->ready, &work->lock, &delay);
#endif
        if (error != 0 && error != ETIMEDOUT) return error;
    }
}

static int allocate_resolver(TimedResolve **result, const ResolveJob *job)
{
    TimedResolve *work = calloc(1, sizeof *work);
    if (work == NULL) return ENOMEM;
    const NameJob *name = &job->buffer.source;
    int error = cavo_rt_sys_prepare_path(name->name, name->length, work->host, sizeof work->host);
    if (error == 0) error = pthread_mutex_init(&work->lock, NULL);
    if (error != 0) { free(work); return error; }
    error = resolver_cond_init(&work->ready);
    if (error != 0) { pthread_mutex_destroy(&work->lock); free(work); return error; }
    atomic_init(&work->refs, 1);
    work->port = job->port;
    *result = work;
    return 0;
}

static int timed_resolve(const ResolveJob *job)
{
    uint64_t now;
    int error = resolver_now(&now);
    if (error != 0) return error;
    if (now >= job->deadline) return ETIMEDOUT;
    if (atomic_fetch_add_explicit(&running_resolvers, 1, memory_order_relaxed) >= MAX_TIMED_RESOLVERS) {
        atomic_fetch_sub_explicit(&running_resolvers, 1, memory_order_relaxed);
        return EAGAIN;
    }
    TimedResolve *work = NULL;
    error = allocate_resolver(&work, job);
    if (error == 0) error = start_resolver(work);
    if (error != 0) {
        atomic_fetch_sub_explicit(&running_resolvers, 1, memory_order_relaxed);
        if (work != NULL) release_resolver(work);
        return error;
    }
    pthread_mutex_lock(&work->lock);
    error = wait_resolver(work, job->deadline);
    if (error == 0) {
        if (work->used > job->buffer.capacity) error = EOVERFLOW;
        else {
            memcpy(job->buffer.data, work->data, (size_t)work->used);
            *job->buffer.count = work->used;
        }
    }
    pthread_mutex_unlock(&work->lock);
    release_resolver(work);
    return error;
}

int32_t cavo_rt_sys_net_resolve(const void *arg)
{
    const ResolveJob *job = arg;
    *job->buffer.count = 0;
    if (job->deadline != UINT64_MAX) return timed_resolve(job);
    const NameJob *source = &job->buffer.source;
    char host[CAVO_PATH_LIMIT];
    int error = cavo_rt_sys_prepare_path(source->name, source->length, host, sizeof host);
    return error != 0 ? error : resolve_host(host, job->port, &job->buffer);
}

int64_t cavo_rt_sys_udp_send_sync(int32_t fd, const void *data, uint64_t size, int32_t flags,
                                 const void *address, uint32_t length)
{
    ssize_t n;
    do { n = sendto(fd, data, size, flags, address, (socklen_t)length); }
    while (n < 0 && errno == EINTR);
    return n;
}

int64_t cavo_rt_sys_udp_recv_sync(int32_t fd, void *data, uint64_t size, int32_t flags,
                                 void *address, uint32_t *length)
{
    ssize_t n;
    socklen_t len;
    do {
        len = (socklen_t)*length;
        n = recvfrom(fd, data, size, flags, address, &len);
    } while (n < 0 && errno == EINTR);
    *length = (uint32_t)len;
    return n;
}

enum { CAVO_PROCESS_ARGV = 1025, CAVO_PROCESS_BYTES = 1048576 };

struct cavo_process_job {
    const char *bytes;
    uint64_t length;
    uint32_t *kind;
    int32_t *status;
    const uint8_t *input;
    uint64_t input_length;
    uint32_t feed_input;
};
_Static_assert(sizeof(struct cavo_process_job) == 56 &&
               offsetof(struct cavo_process_job, feed_input) == 48, "process job slot layout");

typedef struct {
    const char *cwd;
    const char *stdin_path;
    char **environment;
} ProcessOptions;

extern char **environ;

static char *process_field(const char **cursor, const char *end)
{
    if (*cursor >= end) return NULL;
    const char *field = *cursor;
    const char *nul = memchr(field, 0, (size_t)(end - field));
    if (nul == NULL) return NULL;
    *cursor = nul + 1;
    return (char *)field;
}

static size_t apply_environment_change(char **environment, size_t used, char *entry)
{
    const char *equal = strchr(entry, '=');
    size_t key_length = equal == NULL ? strlen(entry) : (size_t)(equal - entry);
    size_t kept = 0;
    bool found = false;
    for (size_t index = 0; index < used; ++index) {
        char *current = environment[index];
        if (strncmp(current, entry, key_length) == 0 && current[key_length] == '=') {
            found = true;
            if (equal != NULL) environment[kept++] = entry;
        } else {
            environment[kept++] = current;
        }
    }
    if (equal != NULL && !found) environment[kept++] = entry;
    return kept;
}

static int overlay_environment(ProcessOptions *options, char *const changes[], size_t count)
{
    if (count == 0) return 0;
    size_t used = 0;
    while (environ[used] != NULL) ++used;
    if (used >= SIZE_MAX / sizeof(char *) - count) return E2BIG;
    char **environment = malloc((used + count + 1) * sizeof(*environment));
    if (environment == NULL) return ENOMEM;
    memcpy(environment, environ, used * sizeof(*environment));
    for (size_t change = 0; change < count; ++change)
        used = apply_environment_change(environment, used, changes[change]);
    environment[used] = NULL;
    options->environment = environment;
    return 0;
}

static int process_config(ProcessOptions *options, const char **cursor, const char *end)
{
    ++*cursor;
    options->cwd = process_field(cursor, end);
    options->stdin_path = process_field(cursor, end);
    if (options->cwd == NULL || options->stdin_path == NULL) return EINVAL;
    char *changes[CAVO_PROCESS_ARGV];
    size_t count = 0;
    for (;;) {
        char *field = process_field(cursor, end);
        if (field == NULL) return EINVAL;
        if (*field == 0) return overlay_environment(options, changes, count);
        if (*field == '=') return EINVAL;
        if (count == CAVO_PROCESS_ARGV) return E2BIG;
        changes[count++] = field;
    }
}

static int process_argv(const struct cavo_process_job *job, ProcessOptions *options,
                        char *argv[CAVO_PROCESS_ARGV + 1])
{
    if (job->length == 0 || job->length > CAVO_PROCESS_BYTES) return E2BIG;
    size_t count = 0;
    const char *begin = job->bytes;
    const char *end = begin + job->length;
    if (*begin == 0) {
        int error = process_config(options, &begin, end);
        if (error != 0) return error;
    }
    if (begin == end || *begin == 0) return EINVAL;
    while (begin < end) {
        if (count == CAVO_PROCESS_ARGV) return E2BIG;
        argv[count] = process_field(&begin, end);
        if (argv[count] == NULL) return EINVAL;
        ++count;
    }
    argv[count] = NULL;
    return 0;
}

static int process_wait(pid_t child, uint32_t *kind, int32_t *status)
{
    int state;
    for (;;) {
        if (waitpid(child, &state, 0) < 0) {
            if (errno == EINTR) continue;
            return cavo_rt_sys_errno();
        }
        if (WIFEXITED(state)) {
            *kind = 1;
            *status = WEXITSTATUS(state);
            return 0;
        }
        if (WIFSIGNALED(state)) {
            *kind = 2;
            *status = WTERMSIG(state);
            return 0;
        }
    }
}

// Serialize descriptor setup with both public spawn paths on systems where
// pipe creation cannot set CLOEXEC atomically. Waiting never holds this lock.
static pthread_mutex_t spawn_lock = PTHREAD_MUTEX_INITIALIZER;

static bool redirects_stdin(const ProcessOptions *options)
{
    return options->stdin_path != NULL && *options->stdin_path != 0;
}

static int add_process_actions(posix_spawn_file_actions_t *actions, const ProcessOptions *options)
{
    if (options->cwd != NULL && *options->cwd != 0) {
#if defined(__APPLE__) && __ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__ >= 260000
        int error = posix_spawn_file_actions_addchdir(actions, options->cwd);
        if (error != 0) return error;
#elif defined(__APPLE__) || defined(__GLIBC__)
        int error = posix_spawn_file_actions_addchdir_np(actions, options->cwd);
        if (error != 0) return error;
#else
        return ENOTSUP;
#endif
    }
    if (redirects_stdin(options))
        return posix_spawn_file_actions_addopen(actions, STDIN_FILENO, options->stdin_path, O_RDONLY, 0);
    return 0;
}

typedef struct {
    uint8_t *bytes;
    uint64_t capacity;
    uint64_t *count;
} CaptureBuffer;

typedef struct {
    struct cavo_process_job process;
    CaptureBuffer output;
    CaptureBuffer errors;
} ProcessOutputJob;

_Static_assert(sizeof(ProcessOutputJob) == 104 && offsetof(ProcessOutputJob, errors) == 80,
               "captured process job ABI");

enum { CAPTURE_LIMIT = -1 };

static void close_process_fd(int *fd)
{
    if (*fd >= 0) close(*fd);
    *fd = -1;
}

static int prepare_spawn_fd(int *fd)
{
    if (*fd > STDERR_FILENO) {
#if defined(__linux__)
        return 0; // pipe2 already marked it close-on-exec.
#else
        return set_cloexec(*fd);
#endif
    }
    int replacement = fcntl(*fd, F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
    if (replacement < 0) return cavo_rt_sys_errno();
    close_process_fd(fd);
    *fd = replacement;
    return 0;
}

typedef struct { int parent; int child; } ProcessPipe;

static int open_process_pipe(ProcessPipe *stream, bool input)
{
    int fd[2];
#if defined(__linux__)
    if (pipe2(fd, O_CLOEXEC) != 0) return cavo_rt_sys_errno();
#else
    if (pipe(fd) != 0) return cavo_rt_sys_errno();
#endif
    int error = prepare_spawn_fd(&fd[0]);
    if (error == 0) error = prepare_spawn_fd(&fd[1]);
    stream->parent = fd[input ? 1 : 0];
    stream->child = fd[input ? 0 : 1];
    if (error != 0) return error;
    if (fcntl(stream->parent, F_SETFL, O_NONBLOCK) < 0) return cavo_rt_sys_errno();
#ifdef F_SETNOSIGPIPE
    if (input && fcntl(stream->parent, F_SETNOSIGPIPE, 1) < 0) return cavo_rt_sys_errno();
#endif
    return 0;
}

static int add_stream_action(posix_spawn_file_actions_t *actions, int fd, int child)
{
    if (child >= 0) return posix_spawn_file_actions_adddup2(actions, child, fd);
#if defined(POSIX_SPAWN_CLOEXEC_DEFAULT)
    int flags;
    do { flags = fcntl(fd, F_GETFD); } while (flags < 0 && errno == EINTR);
    if (flags < 0 && errno != EBADF) return cavo_rt_sys_errno();
    if (flags >= 0 && (flags & FD_CLOEXEC) == 0)
        return posix_spawn_file_actions_addinherit_np(actions, fd);
#endif
    return 0;
}

static int spawn_with_actions(pid_t *child, char *const argv[], char *const environment[],
                              const posix_spawn_file_actions_t *actions)
{
#if defined(POSIX_SPAWN_CLOEXEC_DEFAULT)
    // Darwin has no atomic close-on-exec socket creation. Keep other
    // descriptors out of the child even during socket/accept setup.
    posix_spawnattr_t attributes;
    int error = posix_spawnattr_init(&attributes);
    if (error != 0) return error;
    error = posix_spawnattr_setflags(&attributes, POSIX_SPAWN_CLOEXEC_DEFAULT);
    if (error == 0) error = posix_spawn(child, argv[0], actions, &attributes, argv, environment);
    posix_spawnattr_destroy(&attributes);
    return error;
#else
    return posix_spawn(child, argv[0], actions, NULL, argv, environment);
#endif
}

static int spawn_configured(pid_t *child, char *const argv[], const ProcessOptions *options,
                            const ProcessPipe streams[3])
{
    char **environment = options->environment == NULL ? environ : options->environment;
#if !defined(POSIX_SPAWN_CLOEXEC_DEFAULT)
    if ((options->cwd == NULL || *options->cwd == 0) && !redirects_stdin(options) &&
        streams[0].child < 0 && streams[1].child < 0) {
        return posix_spawn(child, argv[0], NULL, NULL, argv, environment);
    }
#endif
    posix_spawn_file_actions_t actions;
    int error = posix_spawn_file_actions_init(&actions);
    if (error != 0) return error;
    error = add_process_actions(&actions, options);
    for (int fd = STDIN_FILENO; fd <= STDERR_FILENO && error == 0; ++fd) {
        if (fd == STDIN_FILENO && streams[fd].child < 0 && redirects_stdin(options)) continue;
        error = add_stream_action(&actions, fd, streams[fd].child);
    }
    if (error == 0) error = spawn_with_actions(child, argv, environment, &actions);
    posix_spawn_file_actions_destroy(&actions);
    return error;
}

static int spawn_process(pid_t *child, char *const argv[], ProcessPipe streams[3],
                         const ProcessOptions *options, bool input, bool capture)
{
    int error = pthread_mutex_lock(&spawn_lock);
    if (error != 0) return error;
    if (input) error = open_process_pipe(&streams[0], true);
    if (error == 0 && capture) error = open_process_pipe(&streams[1], false);
    if (error == 0 && capture) error = open_process_pipe(&streams[2], false);
    if (error == 0) error = spawn_configured(child, argv, options, streams);
    for (size_t index = 0; index < 3; ++index) {
        close_process_fd(&streams[index].child);
        if (error != 0) close_process_fd(&streams[index].parent);
    }
    pthread_mutex_unlock(&spawn_lock);
    return error;
}

static int collect_capture(struct pollfd *stream, const CaptureBuffer *output)
{
    uint8_t chunk[4096];
    ssize_t count = read(stream->fd, chunk, sizeof chunk);
    if (count == 0) {
        close_process_fd(&stream->fd);
    } else if (count < 0) {
        int error = cavo_rt_sys_errno();
        if (error != EINTR && error != EAGAIN && error != EWOULDBLOCK) return error;
    } else {
        uint64_t used = *output->count;
        if ((uint64_t)count > output->capacity - used) return CAPTURE_LIMIT;
        memcpy(output->bytes + used, chunk, (size_t)count);
        *output->count += (uint64_t)count;
    }
    return 0;
}

static int write_process_input(int fd, const uint8_t *bytes, size_t length, ssize_t *written)
{
#ifndef F_SETNOSIGPIPE
    // Leave the process-wide disposition and any pre-existing pending signal alone.
    sigset_t mask, previous, pending;
    sigemptyset(&mask);
    sigaddset(&mask, SIGPIPE);
    int mask_error = pthread_sigmask(SIG_BLOCK, &mask, &previous);
    if (mask_error != 0) return mask_error;
    if (sigpending(&pending) != 0) {
        int error = cavo_rt_sys_errno();
        (void)pthread_sigmask(SIG_SETMASK, &previous, NULL);
        return error;
    }
    bool already_pending = sigismember(&pending, SIGPIPE) == 1;
#endif
    *written = write(fd, bytes, length);
    int error = *written < 0 ? cavo_rt_sys_errno() : 0;
#ifndef F_SETNOSIGPIPE
    if (error == EPIPE && !already_pending) {
        const struct timespec immediate = {0};
        int discarded;
        do { discarded = sigtimedwait(&mask, NULL, &immediate); } while (discarded < 0 && errno == EINTR);
    }
    mask_error = pthread_sigmask(SIG_SETMASK, &previous, NULL);
    if (mask_error != 0) return mask_error;
#endif
    return error;
}

static int feed_process_input(struct pollfd *stream, const struct cavo_process_job *job, uint64_t *offset)
{
    if ((stream->revents & (POLLERR | POLLHUP)) != 0) {
        close_process_fd(&stream->fd);
        return 0;
    }
    uint64_t remaining = job->input_length - *offset;
    size_t count = remaining > 65536 ? 65536 : (size_t)remaining;
    ssize_t written = 0;
    int error = write_process_input(stream->fd, job->input + *offset, count, &written);
    if (error == EINTR || error == EAGAIN || error == EWOULDBLOCK) return 0;
    if (error == EPIPE) {
        close_process_fd(&stream->fd);
        return 0;
    }
    if (error != 0) return error;
    if (written == 0) return EIO;
    *offset += (uint64_t)written;
    if (*offset == job->input_length) close_process_fd(&stream->fd);
    return 0;
}

static int communicate(struct pollfd streams[3], const struct cavo_process_job *job,
                       const CaptureBuffer buffers[2])
{
    uint64_t sent = 0;
    if (job->input_length == 0) close_process_fd(&streams[0].fd);
    while (streams[0].fd >= 0 || streams[1].fd >= 0 || streams[2].fd >= 0) {
        int ready = poll(streams, 3, -1);
        if (ready < 0) {
            if (errno == EINTR) continue;
            return cavo_rt_sys_errno();
        }
        if (streams[0].revents != 0) {
            int error = feed_process_input(&streams[0], job, &sent);
            if (error != 0) return error;
        }
        for (size_t index = 1; index < 3; ++index) {
            if (streams[index].revents == 0) continue;
            int error = collect_capture(&streams[index], &buffers[index - 1]);
            if (error != 0) return error;
        }
    }
    return 0;
}

static int run_process(const struct cavo_process_job *job, const CaptureBuffer buffers[2])
{
    char *argv[CAVO_PROCESS_ARGV + 1];
    ProcessOptions options = {0};
    int error = process_argv(job, &options, argv);
    pid_t child;
    ProcessPipe pipes[3] = {{-1, -1}, {-1, -1}, {-1, -1}};
    if (job->feed_input) options.stdin_path = NULL;
    if (error == 0) error = spawn_process(&child, argv, pipes, &options, job->feed_input != 0, buffers != NULL);
    free(options.environment);
    if (error != 0) return error;
    struct pollfd streams[] = {{.fd = pipes[0].parent, .events = POLLOUT},
                              {.fd = pipes[1].parent, .events = POLLIN},
                              {.fd = pipes[2].parent, .events = POLLIN}};
    error = communicate(streams, job, buffers);
    if (error != 0) kill(child, SIGKILL);
    for (size_t index = 0; index < 3; ++index) close_process_fd(&streams[index].fd);
    int waited = process_wait(child, job->kind, job->status);
    return error != 0 ? error : waited;
}

int32_t cavo_rt_sys_process_status(const void *arg)
{
    return run_process(arg, NULL);
}

int32_t cavo_rt_sys_process_output(const void *arg)
{
    const ProcessOutputJob *job = arg;
    const CaptureBuffer buffers[2] = {job->output, job->errors};
    *job->output.count = 0;
    *job->errors.count = 0;
    return run_process(&job->process, buffers);
}
#endif
