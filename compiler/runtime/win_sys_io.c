static int win_error(DWORD error)
{
    switch (error) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_DRIVE: return ENOENT;
    case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: return EACCES;
    case ERROR_INVALID_HANDLE: return EBADF;
    case ERROR_NO_UNICODE_TRANSLATION: return EILSEQ;
    case ERROR_INVALID_NAME: case ERROR_BAD_PATHNAME: case ERROR_INVALID_PARAMETER: return EINVAL;
    case ERROR_ALREADY_EXISTS: case ERROR_FILE_EXISTS: return EEXIST;
    case ERROR_NOT_ENOUGH_MEMORY: case ERROR_OUTOFMEMORY: return ENOMEM;
    case ERROR_FILENAME_EXCED_RANGE: return ENAMETOOLONG;
    case ERROR_DIRECTORY: return ENOTDIR;
    case ERROR_DIR_NOT_EMPTY: return ENOTEMPTY;
    case ERROR_DISK_FULL: return ENOSPC;
    case ERROR_BROKEN_PIPE: case ERROR_NO_DATA: return EPIPE;
    case ERROR_OPERATION_ABORTED: return ECANCELED;
    case ERROR_NOT_SUPPORTED: case ERROR_INVALID_FUNCTION: return ENOTSUP;
    case ERROR_BAD_EXE_FORMAT: return ENOEXEC;
    default: return EIO;
    }
}

static int win_path(const char *input, wchar_t output[WIN_PATH_LIMIT])
{
    if (input == NULL || *input == '\0') return EINVAL;
    if (strlen(input) >= WIN_PATH_LIMIT) return ENAMETOOLONG;
    return MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, input, -1, output, WIN_PATH_LIMIT)
        ? 0 : win_error(GetLastError());
}

static int socket_transfer(int64_t fd, void *buffer, uint64_t length, uint64_t deadline,
                           uint64_t *used, bool write)
{
    int capacity = length > WIN_TRANSFER_LIMIT ? WIN_TRANSFER_LIMIT : (int)length;
    for (;;) {
        int error = win_wait_socket((SOCKET)fd, write ? POLLOUT : POLLIN, deadline);
        if (error != 0) return error;
        int count = write ? send((SOCKET)fd, buffer, capacity, 0)
                          : recv((SOCKET)fd, buffer, capacity, 0);
        if (count >= 0) { *used = (uint64_t)count; return 0; }
        error = win_socket_error(WSAGetLastError());
        if (error != EAGAIN && error != EINTR) return error;
    }
}

static int console_read(void *buffer, uint64_t length, uint64_t *used)
{
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    if (input == NULL || input == INVALID_HANDLE_VALUE) return EBADF;
    DWORD bound = length > WIN_TRANSFER_LIMIT ? WIN_TRANSFER_LIMIT : (DWORD)length;
    DWORD count = 0;
    if (ReadFile(input, buffer, bound, &count, NULL)) { *used = count; return 0; }
    int error = win_error(GetLastError());
    return error == EPIPE ? 0 : error;
}

static int transfer(int64_t fd, void *buffer, uint64_t length, int32_t bounded,
                    uint64_t deadline, uint64_t *used, bool write)
{
    if (used == NULL) return EINVAL;
    *used = 0;
    if (fd < 0) return EBADF;
    if (length == 0) return 0;
    if (buffer == NULL) return EINVAL;
    if (fd >= WIN_FILE_TAG) {
        return bounded ? ENOTSUP : win_file_transfer(fd, buffer, length, used, write);
    }
    if (fd == 0 && !write) return bounded ? ENOTSUP : console_read(buffer, length, used);
    return socket_transfer(fd, buffer, length, bounded ? deadline : UINT64_MAX, used, write);
}

int32_t cavo_rt_sys_read_sync(int64_t fd, void *buffer, uint64_t length, int32_t has_deadline,
                             uint64_t deadline, uint64_t *used)
{
    return transfer(fd, buffer, length, has_deadline, deadline, used, false);
}

int32_t cavo_rt_sys_write_sync(int64_t fd, const void *buffer, uint64_t length, int32_t has_deadline,
                              uint64_t deadline, uint64_t *used)
{
    return transfer(fd, (void *)buffer, length, has_deadline, deadline, used, true);
}

int32_t cavo_rt_sys_close_sync(int64_t fd)
{
    if (fd < 0) return 0;
    if (fd >= WIN_FILE_TAG) return cavo_rt_sys_close_file_sync(fd);
    if (fd == 0) return EBADF;
#if defined(CAVO_WITH_LLAM)
    return llam_close((llam_fd_t)fd) == 0 ? 0 : cavo_rt_sys_errno();
#else
    return closesocket((SOCKET)fd) == 0 ? 0 : win_socket_error(WSAGetLastError());
#endif
}

typedef struct { const char *path; int32_t mode; int64_t *handle; } WinOpen;
typedef struct { const char *path; uint64_t *size; uint32_t *kind; } WinStat;
typedef struct {
    int64_t fd;
    void *data;
    uint64_t length;
    int32_t bounded;
    uint64_t deadline;
    uint64_t *used;
} WinTransfer;

_Static_assert(sizeof(WinOpen) == 24 && sizeof(WinStat) == 24 &&
               sizeof(WinTransfer) == 48 && offsetof(WinTransfer, bounded) == 24, "win32 file jobs");

static void *win_open_job(void *arg)
{
    const WinOpen *job = arg;
    return (void *)(intptr_t)cavo_rt_sys_fs_open_sync(job->path, job->mode, job->handle);
}

static void *win_stat_job(void *arg)
{
    const WinStat *job = arg;
    return (void *)(intptr_t)cavo_rt_sys_fs_stat_sync(job->path, job->size, job->kind);
}

static void *win_read_job(void *arg)
{
    const WinTransfer *job = arg;
    return (void *)(intptr_t)cavo_rt_sys_read_sync(job->fd, job->data, job->length, job->bounded,
                                                 job->deadline, job->used);
}

static void *win_write_job(void *arg)
{
    const WinTransfer *job = arg;
    return (void *)(intptr_t)cavo_rt_sys_write_sync(job->fd, job->data, job->length, job->bounded,
                                                  job->deadline, job->used);
}

static void *win_remove_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_remove(arg); }
static void *win_sync_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_sync(*(const int64_t *)arg); }
static void *win_control_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_control(arg); }
static void *win_read_at_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_read_at(arg); }
static void *win_write_at_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_write_at(arg); }
static void *win_rename_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_rename(arg); }
static void *win_sync_dir_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_sync_dir(arg); }
static void *win_process_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_process_status(arg); }
static void *win_mkdir_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_create_dir(arg); }
static void *win_readdir_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_fs_read_dir(arg); }
static void *win_resolve_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_net_resolve(arg); }
static void *win_output_job(void *arg) { return (void *)(intptr_t)cavo_rt_sys_process_output(arg); }

void *cavo_rt_sys_blocking_cb(int32_t operation)
{
    static void *(*const callbacks[])(void *) = {
        win_remove_job, win_sync_job, win_control_job, win_read_at_job,
        win_write_at_job, win_rename_job, win_sync_dir_job, win_process_job,
        win_mkdir_job, win_readdir_job, win_resolve_job, win_output_job,
        win_open_job, win_stat_job, win_read_job, win_write_job,
    };
    if (operation < 0 || (size_t)operation >= sizeof callbacks / sizeof callbacks[0]) return NULL;
    return (void *)(uintptr_t)callbacks[operation];
}
