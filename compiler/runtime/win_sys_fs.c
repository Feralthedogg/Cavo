typedef struct {
    HANDLE handle;
    SRWLOCK cursor_lock;
    uint64_t cursor;
    bool append;
} WinFile;

typedef struct {
    int64_t fd;
    uint64_t value;
    uint64_t *out;
    int32_t operation;
} WinFileControl;

typedef struct {
    int64_t fd;
    uint64_t offset;
    void *buffer;
    uint64_t length;
    uint64_t *count;
} WinPositioned;

_Static_assert(sizeof(WinFileControl) == 32 && offsetof(WinFileControl, operation) == 24, "file control ABI");
_Static_assert(sizeof(WinPositioned) == 40 && offsetof(WinPositioned, count) == 32, "file position ABI");

static WinFile *win_file(int64_t fd)
{
    if (fd < WIN_FILE_TAG) return NULL;
    return (WinFile *)(uintptr_t)(fd & ~WIN_FILE_TAG);
}

int32_t cavo_rt_sys_close_file_sync(int64_t fd)
{
    if (fd < 0) return 0;
    WinFile *file = win_file(fd);
    if (file == NULL) return EBADF;
    int error = CloseHandle(file->handle) ? 0 : win_error(GetLastError());
    free(file);
    return error;
}

int32_t cavo_rt_sys_fs_open_sync(const char *path, int32_t mode, int64_t *out)
{
    static const DWORD access[] = {GENERIC_READ, GENERIC_WRITE, FILE_APPEND_DATA | FILE_READ_ATTRIBUTES,
                                   GENERIC_READ | GENERIC_WRITE, GENERIC_READ | GENERIC_WRITE};
    static const DWORD creation[] = {OPEN_EXISTING, CREATE_ALWAYS, OPEN_ALWAYS, OPEN_EXISTING, OPEN_ALWAYS};
    *out = -1;
    if (mode < 0 || mode >= (int)(sizeof access / sizeof access[0])) return EINVAL;
    wchar_t wide[WIN_PATH_LIMIT];
    int error = win_path(path, wide);
    if (error != 0) return error;
    WinFile *file = calloc(1, sizeof(*file));
    if (file == NULL) return ENOMEM;
    uintptr_t bits = (uintptr_t)file;
    if (bits >= WIN_FILE_TAG) { free(file); return EOVERFLOW; }
    file->handle = CreateFileW(wide, access[mode], FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, creation[mode], FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OVERLAPPED, NULL);
    if (file->handle == INVALID_HANDLE_VALUE) {
        error = win_error(GetLastError());
        free(file);
        return error;
    }
    InitializeSRWLock(&file->cursor_lock);
    file->append = mode == 2;
    *out = (int64_t)bits | WIN_FILE_TAG;
    return 0;
}

int32_t cavo_rt_sys_fs_stat_sync(const char *path, uint64_t *size, uint32_t *kind)
{
    *size = 0;
    *kind = 0;
    wchar_t wide[WIN_PATH_LIMIT];
    int error = win_path(path, wide);
    if (error != 0) return error;
    HANDLE file = CreateFileW(wide, FILE_READ_ATTRIBUTES,
                              FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (file == INVALID_HANDLE_VALUE) return win_error(GetLastError());
    BY_HANDLE_FILE_INFORMATION info;
    if (!GetFileInformationByHandle(file, &info)) error = win_error(GetLastError());
    else {
        *size = ((uint64_t)info.nFileSizeHigh << 32) | info.nFileSizeLow;
        *kind = (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0 ? 2 : 1;
    }
    CloseHandle(file);
    return error;
}

static int win_positioned(WinFile *file, uint64_t offset, void *buffer, uint64_t length,
                          uint64_t *used, bool write)
{
    *used = 0;
    if (file == NULL) return EBADF;
    if (offset > INT64_MAX) return EOVERFLOW;
    if (length == 0) return 0;
    if (write && file->append) offset = UINT64_MAX;
    OVERLAPPED operation = {.Offset = (DWORD)offset, .OffsetHigh = (DWORD)(offset >> 32)};
    operation.hEvent = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (operation.hEvent == NULL) return win_error(GetLastError());
    DWORD bound = length > WIN_TRANSFER_LIMIT ? WIN_TRANSFER_LIMIT : (DWORD)length;
    DWORD count = 0;
    BOOL done = write ? WriteFile(file->handle, buffer, bound, &count, &operation)
                      : ReadFile(file->handle, buffer, bound, &count, &operation);
    DWORD status = done ? ERROR_SUCCESS : GetLastError();
    if (status == ERROR_IO_PENDING)
        status = GetOverlappedResult(file->handle, &operation, &count, TRUE) ? ERROR_SUCCESS : GetLastError();
    CloseHandle(operation.hEvent);
    if (!write && status == ERROR_HANDLE_EOF) return 0;
    if (status != ERROR_SUCCESS) return win_error(status);
    *used = count;
    return 0;
}

static int win_file_transfer(int64_t fd, void *buffer, uint64_t length, uint64_t *used, bool write)
{
    WinFile *file = win_file(fd);
    if (file == NULL) return EBADF;
    AcquireSRWLockExclusive(&file->cursor_lock);
    int error = win_positioned(file, file->cursor, buffer, length, used, write);
    if (error == 0) file->cursor += *used;
    ReleaseSRWLockExclusive(&file->cursor_lock);
    return error;
}

int32_t cavo_rt_sys_fs_read_at(const void *arg)
{
    const WinPositioned *job = arg;
    return win_positioned(win_file(job->fd), job->offset, job->buffer, job->length, job->count, false);
}

int32_t cavo_rt_sys_fs_write_at(const void *arg)
{
    const WinPositioned *job = arg;
    return win_positioned(win_file(job->fd), job->offset, job->buffer, job->length, job->count, true);
}

static int32_t try_lock(WinFile *file, uint64_t *locked)
{
    OVERLAPPED operation = {0};
    operation.hEvent = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (operation.hEvent == NULL) return win_error(GetLastError());
    BOOL ok = LockFileEx(file->handle, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0,
                         UINT32_MAX, UINT32_MAX, &operation);
    DWORD status = ok ? ERROR_SUCCESS : GetLastError();
    DWORD ignored;
    if (status == ERROR_IO_PENDING)
        status = GetOverlappedResult(file->handle, &operation, &ignored, TRUE) ? ERROR_SUCCESS : GetLastError();
    CloseHandle(operation.hEvent);
    *locked = status == ERROR_SUCCESS;
    return status == ERROR_SUCCESS || status == ERROR_LOCK_VIOLATION ? 0 : win_error(status);
}

int32_t cavo_rt_sys_fs_control(const void *arg)
{
    const WinFileControl *job = arg;
    *job->out = 0;
    WinFile *file = win_file(job->fd);
    if (file == NULL) return EBADF;
    if (job->operation == 2) return try_lock(file, job->out);
    if (job->operation == 3) {
        LARGE_INTEGER length;
        if (!GetFileSizeEx(file->handle, &length)) return win_error(GetLastError());
        *job->out = (uint64_t)length.QuadPart;
        return 0;
    }
    if (job->value > INT64_MAX) return EOVERFLOW;
    if (job->operation == 0) {
        AcquireSRWLockExclusive(&file->cursor_lock);
        file->cursor = *job->out = job->value;
        ReleaseSRWLockExclusive(&file->cursor_lock);
        return 0;
    }
    if (job->operation != 1) return EINVAL;
    FILE_END_OF_FILE_INFO length = {.EndOfFile.QuadPart = (LONGLONG)job->value};
    return SetFileInformationByHandle(file->handle, FileEndOfFileInfo, &length, sizeof length)
        ? 0 : win_error(GetLastError());
}

int32_t cavo_rt_sys_fs_sync(int64_t fd)
{
    WinFile *file = win_file(fd);
    if (file == NULL) return EBADF;
    return FlushFileBuffers(file->handle) ? 0 : win_error(GetLastError());
}

int32_t cavo_rt_sys_fs_remove(const char *path)
{
    wchar_t wide[WIN_PATH_LIMIT];
    int error = win_path(path, wide);
    if (error != 0) return error;
    return DeleteFileW(wide) ? 0 : win_error(GetLastError());
}

int32_t cavo_rt_sys_fs_rename(const void *arg)
{
    const char *const *paths = arg;
    wchar_t source[WIN_PATH_LIMIT], target[WIN_PATH_LIMIT];
    int error = win_path(paths[0], source);
    if (error == 0) error = win_path(paths[1], target);
    if (error != 0) return error;
    return MoveFileExW(source, target, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)
        ? 0 : win_error(GetLastError());
}

int32_t cavo_rt_sys_fs_sync_dir(const void *arg)
{
    wchar_t path[WIN_PATH_LIMIT];
    int error = win_path(arg, path);
    if (error != 0) return error;
    HANDLE directory = CreateFileW(path, GENERIC_WRITE,
                                   FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                   NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (directory == INVALID_HANDLE_VALUE) return win_error(GetLastError());
    error = FlushFileBuffers(directory) ? 0 : win_error(GetLastError());
    CloseHandle(directory);
    return error;
}

static int job_path(const WinNameJob *job, wchar_t output[WIN_PATH_LIMIT])
{
    char path[WIN_PATH_LIMIT];
    int error = cavo_rt_sys_prepare_path(job->name, job->length, path, sizeof path);
    return error == 0 ? win_path(path, output) : error;
}

int32_t cavo_rt_sys_fs_create_dir(const void *arg)
{
    wchar_t wide[WIN_PATH_LIMIT];
    int error = job_path(arg, wide);
    if (error != 0) return error;
    return CreateDirectoryW(wide, NULL) ? 0 : win_error(GetLastError());
}

static int append_dir_name(const WinNameJob *job, const wchar_t *name, uint64_t *used)
{
    if (wcscmp(name, L".") == 0 || wcscmp(name, L"..") == 0) return 0;
    int bytes = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, name, -1, NULL, 0, NULL, NULL);
    if (bytes == 0) return win_error(GetLastError());
    if ((uint64_t)bytes > WIN_TRANSFER_LIMIT - *used) return EOVERFLOW;
    if (*used + (uint64_t)bytes <= job->capacity &&
        !WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, name, -1,
                             (char *)job->data + *used, bytes, NULL, NULL))
        return win_error(GetLastError());
    *used += (uint64_t)bytes;
    return 0;
}

int32_t cavo_rt_sys_fs_read_dir(const void *arg)
{
    const WinNameJob *job = arg;
    *job->count = 0;
    wchar_t wide[WIN_PATH_LIMIT];
    int error = job_path(job, wide);
    if (error != 0) return error;
    size_t length = wcslen(wide);
    if (length + 3 > WIN_PATH_LIMIT) return ENAMETOOLONG;
    DWORD attributes = GetFileAttributesW(wide);
    if (attributes == INVALID_FILE_ATTRIBUTES) return win_error(GetLastError());
    if (!(attributes & FILE_ATTRIBUTE_DIRECTORY)) return ENOTDIR;
    if (wide[length - 1] != L'/' && wide[length - 1] != L'\\') wide[length++] = L'\\';
    wide[length++] = L'*';
    wide[length] = L'\0';
    WIN32_FIND_DATAW entry;
    HANDLE listing = FindFirstFileW(wide, &entry);
    if (listing == INVALID_HANDLE_VALUE) {
        DWORD status = GetLastError();
        return status == ERROR_FILE_NOT_FOUND ? 0 : win_error(status);
    }
    uint64_t used = 0;
    do {
        error = append_dir_name(job, entry.cFileName, &used);
    } while (error == 0 && FindNextFileW(listing, &entry));
    if (error == 0 && GetLastError() != ERROR_NO_MORE_FILES) error = win_error(GetLastError());
    FindClose(listing);
    if (error != 0) return error;
    *job->count = used;
    return used > job->capacity ? ERANGE : 0;
}
