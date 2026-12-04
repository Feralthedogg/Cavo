#define _POSIX_C_SOURCE 200809L
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#endif
#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_WIN32)
#include <winsock2.h>
#include <windows.h>
#include <winternl.h>
#include <wchar.h>
#else
#include <dirent.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

int32_t cavo_rt_std_system_time(int64_t *seconds, uint32_t *nanoseconds)
{
#if defined(_WIN32)
    FILETIME now;
    GetSystemTimePreciseAsFileTime(&now);
    uint64_t ticks = ((uint64_t)now.dwHighDateTime << 32) | now.dwLowDateTime;
    const uint64_t epoch = UINT64_C(116444736000000000);
    if (ticks < epoch) return ERANGE;
    ticks -= epoch;
    *seconds = (int64_t)(ticks / UINT64_C(10000000));
    *nanoseconds = (uint32_t)(ticks % UINT64_C(10000000)) * 100;
#else
    struct timespec now;
    if (clock_gettime(CLOCK_REALTIME, &now) != 0) return errno;
    *seconds = (int64_t)now.tv_sec;
    *nanoseconds = (uint32_t)now.tv_nsec;
#endif
    return 0;
}

uint64_t cavo_rt_std_system_pid(void)
{
#if defined(_WIN32)
    return GetCurrentProcessId();
#else
    return (uint64_t)getpid();
#endif
}

void cavo_rt_std_system_exit(int32_t status) { _Exit(status); }

typedef struct {
    const char *first;
    uint64_t first_length;
    const char *second;
    uint64_t second_length;
    uint8_t *output;
    uint64_t capacity;
    uint64_t *used;
    int32_t operation;
} PathJob;

_Static_assert(sizeof(PathJob) == 64, "Cavo path job layout");

enum { current_dir, temp_dir, canonical, remove_dir, remove_tree, stat_link, copy_path };
enum { path_limit = 4096, tree_depth_limit = 256 };

static int write_number(const PathJob *job, uint64_t value)
{
    if (job->capacity < 8) return ERANGE;
    for (unsigned byte = 0; byte < 8; ++byte) {
        job->output[byte] = (uint8_t)(value >> (8 * byte));
    }
    *job->used = 8;
    return 0;
}

#if !defined(_WIN32)
static int to_path(const char *source, uint64_t length, char output[path_limit])
{
    if (length >= path_limit) return ENAMETOOLONG;
    if (length == 0 || memchr(source, 0, (size_t)length)) return EINVAL;
    memcpy(output, source, (size_t)length);
    output[length] = 0;
    return 0;
}

static int write_path(const PathJob *job, const char *path)
{
    size_t count = strlen(path);
    if (count > job->capacity) return ERANGE;
    memcpy(job->output, path, count);
    *job->used = count;
    return 0;
}

static int remove_at(int parent, const char *name, unsigned depth);

static int clear_directory(DIR *stream, unsigned depth)
{
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(stream);
        if (entry == NULL) return errno;
        const char *name = entry->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        int error = remove_at(dirfd(stream), name, depth + 1);
        if (error != 0) return error;
    }
}

static int directory_identity(const struct stat *selected, const struct stat *current)
{
    if (!S_ISDIR(current->st_mode) || selected->st_dev != current->st_dev ||
        selected->st_ino != current->st_ino) return EBUSY;
    return 0;
}

static int remove_directory(int parent, const char *name, const struct stat *selected, unsigned depth)
{
    int fd = openat(parent, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return errno;
    struct stat current;
    int error = fstat(fd, &current) == 0 ? directory_identity(selected, &current) : errno;
    if (error != 0) {
        close(fd);
        return error;
    }
    DIR *stream = fdopendir(fd);
    if (stream == NULL) {
        error = errno;
        close(fd);
        return error;
    }
    error = clear_directory(stream, depth);
    if (error == 0) {
        error = fstatat(parent, name, &current, AT_SYMLINK_NOFOLLOW) == 0
            ? directory_identity(selected, &current) : errno;
    }
    if (error == 0 && unlinkat(parent, name, AT_REMOVEDIR) != 0) error = errno;
    if (closedir(stream) != 0 && error == 0) error = errno;
    return error;
}

static int remove_at(int parent, const char *name, unsigned depth)
{
    if (depth >= tree_depth_limit) return ELOOP;
    struct stat info;
    if (fstatat(parent, name, &info, AT_SYMLINK_NOFOLLOW) != 0) return errno;
    if (S_ISDIR(info.st_mode)) return remove_directory(parent, name, &info, depth);
    if (depth == 0 && !S_ISLNK(info.st_mode)) return ENOTDIR;
    return unlinkat(parent, name, 0) == 0 ? 0 : errno;
}

static int remove_posix_tree(char *path)
{
    size_t length = strlen(path);
    while (length > 1 && path[length - 1] == '/') path[--length] = 0;
    char *separator = strrchr(path, '/');
    const char *name = separator == NULL ? path : separator + 1;
    if (*name == 0 || strcmp(name, ".") == 0 || strcmp(name, "..") == 0) return EINVAL;
    const char *directory = ".";
    if (separator == path) directory = "/";
    else if (separator != NULL) {
        *separator = 0;
        directory = path;
    }
    // Resolve the caller's parent path once. All subsequent names are relative
    // to open directory descriptors, including the last unlink.
#if defined(O_SEARCH)
    const int access = O_SEARCH;
#elif defined(O_PATH)
    const int access = O_PATH;
#else
    const int access = O_RDONLY;
#endif
    int parent = open(directory, access | O_DIRECTORY | O_CLOEXEC);
    if (parent < 0) return errno;
    int error = remove_at(parent, name, 0);
    if (close(parent) != 0 && error == 0) error = errno;
    return error;
}

static int link_info(const PathJob *job, const char *path)
{
    if (job->capacity < 9) return ERANGE;
    struct stat info;
    if (lstat(path, &info) != 0) return errno;
    int error = write_number(job, info.st_size < 0 ? 0 : (uint64_t)info.st_size);
    if (error != 0) return error;
    job->output[8] = S_ISREG(info.st_mode) ? 1 : S_ISDIR(info.st_mode) ? 2 : S_ISLNK(info.st_mode) ? 4 : 0;
    *job->used = 9;
    return 0;
}

static int copy_chunks(int source, int destination, uint64_t *total)
{
    unsigned char buffer[16384];
    for (;;) {
        ssize_t count = read(source, buffer, sizeof buffer);
        if (count == 0) return 0;
        if (count < 0) {
            if (errno == EINTR) continue;
            return errno;
        }
        if ((uint64_t)count > UINT64_MAX - *total) return EOVERFLOW;
        ssize_t position = 0;
        while (position < count) {
            ssize_t size = write(destination, buffer + position, (size_t)(count - position));
            if (size == 0) return EIO;
            if (size < 0) {
                if (errno == EINTR) continue;
                return errno;
            }
            position += size;
            *total += (uint64_t)size;
        }
    }
}

static int copy_open(int source, int destination, const struct stat *info, uint64_t *total)
{
    struct stat out;
    if (fstat(destination, &out) != 0) return errno;
    if (!S_ISREG(out.st_mode) || (info->st_dev == out.st_dev && info->st_ino == out.st_ino)) return EINVAL;
    if (ftruncate(destination, 0) != 0) return errno;
    int error = copy_chunks(source, destination, total);
    if (error == 0 && fchmod(destination, info->st_mode & 0777) != 0) return errno;
    return error;
}

static int copy_file(const PathJob *job, const char *from, const char *to)
{
    if (job->capacity < 8) return ERANGE;
    int input = open(from, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (input < 0) return errno;
    struct stat info;
    int error = fstat(input, &info) != 0 ? errno : 0;
    if (error == 0 && !S_ISREG(info.st_mode)) error = EINVAL;
    int output = -1;
    if (error == 0) {
        output = open(to, O_WRONLY | O_CREAT | O_CLOEXEC | O_NONBLOCK, info.st_mode & 0777);
        if (output < 0) error = errno;
    }
    uint64_t copied = 0;
    if (error == 0) error = copy_open(input, output, &info, &copied);
    if (output >= 0 && close(output) != 0 && error == 0) error = errno;
    close(input);
    if (error != 0) return error;
    return write_number(job, copied);
}

static int named_path(const PathJob *job, char path[path_limit])
{
    if (job->operation == current_dir) {
        if (getcwd(path, path_limit) == NULL) return errno;
        return write_path(job, path);
    }
    const char *temp = getenv("TMPDIR");
    return write_path(job, temp != NULL && *temp != 0 ? temp : "/tmp");
}

static int path_action(const PathJob *job)
{
    char first[path_limit];
    if (job->operation == current_dir || job->operation == temp_dir) return named_path(job, first);
    int error = to_path(job->first, job->first_length, first);
    if (error != 0) return error;
    switch (job->operation) {
    case canonical: {
        char *resolved = realpath(first, NULL);
        if (resolved == NULL) return errno;
        error = write_path(job, resolved);
        free(resolved);
        return error;
    }
    case remove_dir: return rmdir(first) == 0 ? 0 : errno;
    case remove_tree: return remove_posix_tree(first);
    case stat_link: return link_info(job, first);
    case copy_path: {
        char second[path_limit];
        error = to_path(job->second, job->second_length, second);
        return error == 0 ? copy_file(job, first, second) : error;
    }
    default: return EINVAL;
    }
}
#else
static int windows_error(DWORD code)
{
    switch (code) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_DRIVE: return ENOENT;
    case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: case ERROR_PRIVILEGE_NOT_HELD: return EACCES;
    case ERROR_NO_UNICODE_TRANSLATION: return EILSEQ;
    case ERROR_INVALID_NAME: case ERROR_BAD_PATHNAME: case ERROR_INVALID_PARAMETER: return EINVAL;
    case ERROR_DIRECTORY: return ENOTDIR;
    case ERROR_DIR_NOT_EMPTY: return ENOTEMPTY;
    case ERROR_NOT_ENOUGH_MEMORY: case ERROR_OUTOFMEMORY: return ENOMEM;
    case ERROR_TOO_MANY_OPEN_FILES: return EMFILE;
    case ERROR_ALREADY_EXISTS: case ERROR_FILE_EXISTS: return EEXIST;
    case ERROR_DISK_FULL: return ENOSPC;
    case ERROR_FILENAME_EXCED_RANGE: return ENAMETOOLONG;
    case ERROR_INSUFFICIENT_BUFFER: return ERANGE;
    case ERROR_NOT_SUPPORTED: case ERROR_INVALID_FUNCTION: return ENOTSUP;
    default: return EIO;
    }
}

static int wide_path(const char *source, uint64_t length, wchar_t output[path_limit])
{
    if (length >= path_limit) return ENAMETOOLONG;
    if (length == 0 || memchr(source, 0, (size_t)length)) return EINVAL;
    int used = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, source, (int)length,
                                   output, path_limit - 1);
    if (used == 0) return windows_error(GetLastError());
    output[used] = 0;
    return 0;
}

static int write_wide_path(const PathJob *job, const wchar_t *path, DWORD length)
{
    if (length == 0) return windows_error(GetLastError());
    if (length >= path_limit) return ENAMETOOLONG;
    int count = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, path, (int)length, NULL, 0, NULL, NULL);
    if (count == 0) return windows_error(GetLastError());
    if ((uint64_t)count > job->capacity) return ERANGE;
    if (WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, path, (int)length,
                           (char *)job->output, count, NULL, NULL) == 0) {
        return windows_error(GetLastError());
    }
    *job->used = (uint64_t)count;
    return 0;
}

static HANDLE open_path(const wchar_t *path, DWORD access, DWORD sharing, DWORD create, DWORD flags)
{
    return CreateFileW(path, access, sharing, NULL, create, flags, NULL);
}

static const DWORD share_path = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
static const DWORD inspect_path = FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT;

static int canonical_path(const PathJob *job, wchar_t path[path_limit])
{
    HANDLE handle = open_path(path, FILE_READ_ATTRIBUTES, share_path, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS);
    if (handle == INVALID_HANDLE_VALUE) return windows_error(GetLastError());
    DWORD length = GetFinalPathNameByHandleW(handle, path, path_limit, FILE_NAME_NORMALIZED | VOLUME_NAME_DOS);
    int error = write_wide_path(job, path, length);
    CloseHandle(handle);
    return error;
}

static int windows_link_info(const PathJob *job, const wchar_t *path)
{
    if (job->capacity < 9) return ERANGE;
    HANDLE handle = open_path(path, FILE_READ_ATTRIBUTES, share_path, OPEN_EXISTING, inspect_path);
    if (handle == INVALID_HANDLE_VALUE) return windows_error(GetLastError());
    BY_HANDLE_FILE_INFORMATION info;
    FILE_ATTRIBUTE_TAG_INFO tag;
    int error = 0;
    if (!GetFileInformationByHandle(handle, &info) ||
        !GetFileInformationByHandleEx(handle, FileAttributeTagInfo, &tag, sizeof tag)) {
        error = windows_error(GetLastError());
    } else {
        error = write_number(job, ((uint64_t)info.nFileSizeHigh << 32) | info.nFileSizeLow);
        if (error == 0) {
            bool link = tag.ReparseTag == IO_REPARSE_TAG_SYMLINK || tag.ReparseTag == IO_REPARSE_TAG_MOUNT_POINT;
            bool directory = (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
            job->output[8] = link ? 4 : directory ? 2 : GetFileType(handle) == FILE_TYPE_DISK ? 1 : 0;
            *job->used = 9;
        }
    }
    CloseHandle(handle);
    return error;
}

static int transfer_windows_file(HANDLE source, HANDLE target, uint64_t *copied)
{
    uint8_t buffer[16384];
    for (;;) {
        DWORD count;
        if (!ReadFile(source, buffer, sizeof buffer, &count, NULL)) return windows_error(GetLastError());
        if (count == 0) return 0;
        DWORD at = 0;
        while (at < count) {
            DWORD size;
            if (!WriteFile(target, buffer + at, count - at, &size, NULL)) return windows_error(GetLastError());
            if (size == 0) return EIO;
            at += size;
        }
        if (count > UINT64_MAX - *copied) return EOVERFLOW;
        *copied += count;
    }
}

static int copy_to_windows_file(HANDLE source, const wchar_t *name, const BY_HANDLE_FILE_INFORMATION *input,
                                uint64_t *copied)
{
    HANDLE target = open_path(name, GENERIC_WRITE, share_path, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL);
    if (target == INVALID_HANDLE_VALUE) return windows_error(GetLastError());
    BY_HANDLE_FILE_INFORMATION output;
    int error;
    if (GetFileType(target) != FILE_TYPE_DISK) error = EINVAL;
    else if (!GetFileInformationByHandle(target, &output)) error = windows_error(GetLastError());
    else if (input->dwVolumeSerialNumber == output.dwVolumeSerialNumber &&
             input->nFileIndexHigh == output.nFileIndexHigh && input->nFileIndexLow == output.nFileIndexLow) {
        error = EINVAL;
    } else if (!SetEndOfFile(target)) error = windows_error(GetLastError());
    else error = transfer_windows_file(source, target, copied);
    if (!CloseHandle(target) && error == 0) error = windows_error(GetLastError());
    return error;
}

static int copy_windows_file(const PathJob *job, const wchar_t *from, const wchar_t *to)
{
    if (job->capacity < 8) return ERANGE;
    HANDLE handle = open_path(from, GENERIC_READ, share_path, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS);
    if (handle == INVALID_HANDLE_VALUE) return windows_error(GetLastError());
    BY_HANDLE_FILE_INFORMATION info;
    uint64_t copied = 0;
    int error;
    if (GetFileType(handle) != FILE_TYPE_DISK) error = EINVAL;
    else if (!GetFileInformationByHandle(handle, &info)) error = windows_error(GetLastError());
    else if ((info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0) error = EINVAL;
    else error = copy_to_windows_file(handle, to, &info, &copied);
    CloseHandle(handle);
    return error == 0 ? write_number(job, copied) : error;
}

static int remove_windows_handle(HANDLE handle, unsigned depth);

static int check_windows_child(HANDLE handle, uint64_t expected_id)
{
    BY_HANDLE_FILE_INFORMATION info;
    if (!GetFileInformationByHandle(handle, &info)) return windows_error(GetLastError());
    uint64_t opened_id = ((uint64_t)info.nFileIndexHigh << 32) | info.nFileIndexLow;
    return opened_id == expected_id ? 0 : EBUSY;
}

static int remove_windows_child(HANDLE parent, FILE_ID_BOTH_DIR_INFO *entry, unsigned depth)
{
    if (entry->FileNameLength > UINT16_MAX || entry->FileNameLength % sizeof(wchar_t) != 0) return EIO;
    size_t count = entry->FileNameLength / sizeof(wchar_t);
    wchar_t *name = entry->FileName;
    if ((count == 1 && name[0] == L'.') || (count == 2 && name[0] == L'.' && name[1] == L'.')) return 0;
    UNICODE_STRING relative = {(USHORT)entry->FileNameLength, (USHORT)entry->FileNameLength, name};
    OBJECT_ATTRIBUTES attributes;
    InitializeObjectAttributes(&attributes, &relative, 0, parent, NULL);
    IO_STATUS_BLOCK result;
    HANDLE handle;
    ACCESS_MASK access = DELETE | FILE_READ_ATTRIBUTES | SYNCHRONIZE;
    if (entry->FileAttributes & FILE_ATTRIBUTE_DIRECTORY) access |= FILE_LIST_DIRECTORY;
    NTSTATUS status = NtOpenFile(&handle, access, &attributes, &result, share_path & ~FILE_SHARE_DELETE,
                                FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT);
    if (status < 0) return windows_error(RtlNtStatusToDosError(status));
    int error = check_windows_child(handle, (uint64_t)entry->FileId.QuadPart);
    if (error == 0) error = remove_windows_handle(handle, depth);
    CloseHandle(handle);
    return error;
}

static int clear_windows_directory(HANDLE parent, unsigned depth)
{
    _Alignas(FILE_ID_BOTH_DIR_INFO) unsigned char buffer[1024];
    while (GetFileInformationByHandleEx(parent, FileIdBothDirectoryInfo, buffer, sizeof buffer)) {
        size_t offset = 0;
        for (;;) {
            FILE_ID_BOTH_DIR_INFO *entry = (FILE_ID_BOTH_DIR_INFO *)(buffer + offset);
            if (entry->FileNameLength > sizeof buffer - offset - offsetof(FILE_ID_BOTH_DIR_INFO, FileName)) return EIO;
            int error = remove_windows_child(parent, entry, depth + 1);
            if (error != 0) return error;
            size_t next = entry->NextEntryOffset;
            if (next == 0) break;
            if (next < offsetof(FILE_ID_BOTH_DIR_INFO, FileName) + entry->FileNameLength ||
                next % _Alignof(FILE_ID_BOTH_DIR_INFO) != 0 ||
                next > sizeof buffer - sizeof *entry - offset) return EIO;
            offset += next;
        }
    }
    DWORD code = GetLastError();
    return code == ERROR_NO_MORE_FILES ? 0 : windows_error(code);
}

static int remove_windows_handle(HANDLE handle, unsigned depth)
{
    if (depth >= tree_depth_limit) return ELOOP;
    FILE_ATTRIBUTE_TAG_INFO info;
    if (!GetFileInformationByHandleEx(handle, FileAttributeTagInfo, &info, sizeof info)) {
        return windows_error(GetLastError());
    }
    bool directory = (info.FileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
    bool reparse = (info.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0;
    if (depth == 0 && !directory && !reparse) return ENOTDIR;
    if (directory && !reparse) {
        int error = clear_windows_directory(handle, depth);
        if (error != 0) return error;
    }
    FILE_DISPOSITION_INFO disposition = {.DeleteFile = TRUE};
    return SetFileInformationByHandle(handle, FileDispositionInfo, &disposition, sizeof disposition)
        ? 0 : windows_error(GetLastError());
}

static bool path_separator(wchar_t value) { return value == L'\\' || value == L'/'; }

static bool unc_share_root(const wchar_t *name)
{
    if (!path_separator(name[0]) || !path_separator(name[1])) return false;
    name += 2;
    if (name[0] == L'?' && path_separator(name[1])) {
        name += 2;
        if (_wcsnicmp(name, L"UNC", 3) != 0 || !path_separator(name[3])) return false;
        name += 4;
    }
    for (unsigned component = 0; component < 2; ++component) {
        while (*name != 0 && !path_separator(*name)) ++name;
        if (*name == 0) return true;
        while (path_separator(*name)) ++name;
    }
    return *name == 0;
}

static int remove_windows_tree(wchar_t path[path_limit])
{
    size_t length = wcslen(path);
    while (length != 0 && path_separator(path[length - 1])) path[--length] = 0;
    size_t last = length;
    while (last != 0 && !path_separator(path[last - 1])) --last;
    if (last == length || wcscmp(path + last, L".") == 0 || wcscmp(path + last, L"..") == 0 ||
        path[length - 1] == L':' || unc_share_root(path)) return EINVAL;
    HANDLE handle = open_path(path, DELETE | FILE_READ_ATTRIBUTES | FILE_LIST_DIRECTORY,
                              share_path & ~FILE_SHARE_DELETE, OPEN_EXISTING, inspect_path);
    if (handle == INVALID_HANDLE_VALUE) return windows_error(GetLastError());
    // Resolve only the opened name to guard roots without dereferencing links.
    DWORD used = GetFinalPathNameByHandleW(handle, path, path_limit, FILE_NAME_OPENED | VOLUME_NAME_NONE);
    int error;
    if (used == 0) error = windows_error(GetLastError());
    else if (used >= path_limit) error = ENAMETOOLONG;
    else if (used == 1 && path_separator(path[0])) error = EINVAL;
    else error = remove_windows_handle(handle, 0);
    if (!CloseHandle(handle) && error == 0) error = windows_error(GetLastError());
    return error;
}

static int path_action(const PathJob *job)
{
    wchar_t first[path_limit];
    if (job->operation == current_dir || job->operation == temp_dir) {
        DWORD length = job->operation == current_dir ? GetCurrentDirectoryW(path_limit, first)
                                                     : GetTempPathW(path_limit, first);
        return write_wide_path(job, first, length);
    }
    int error = wide_path(job->first, job->first_length, first);
    if (error != 0) return error;
    switch (job->operation) {
    case canonical: return canonical_path(job, first);
    case remove_dir: return RemoveDirectoryW(first) ? 0 : windows_error(GetLastError());
    case remove_tree: return remove_windows_tree(first);
    case stat_link: return windows_link_info(job, first);
    case copy_path: {
        wchar_t second[path_limit];
        error = wide_path(job->second, job->second_length, second);
        return error == 0 ? copy_windows_file(job, first, second) : error;
    }
    default: return EINVAL;
    }
}
#endif

int32_t cavo_rt_std_system_path(const void *argument)
{
    const PathJob *job = argument;
    *job->used = 0;
    return path_action(job);
}

static void *path_worker(void *argument)
{
    return (void *)(intptr_t)cavo_rt_std_system_path(argument);
}

void *cavo_rt_std_system_path_callback(void) { return (void *)path_worker; }

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "signal handler needs lock-free atomics");
enum { signal_busy = UINT32_MAX };
static _Atomic uint32_t active_signal_set;
static uint32_t signal_epoch;

static void signal_packet(uint8_t packet[5], uint32_t epoch, uint8_t kind)
{
    for (unsigned byte = 0; byte < 4; ++byte) packet[byte] = (uint8_t)(epoch >> (byte * 8));
    packet[4] = kind;
}

#if defined(_WIN32)
static SOCKET signal_read_end = INVALID_SOCKET;
static SOCKET signal_write_end = INVALID_SOCKET;

static BOOL WINAPI record_console_signal(DWORD control)
{
    if (control != CTRL_C_EVENT && control != CTRL_BREAK_EVENT) return FALSE;
    uint32_t epoch = atomic_load_explicit(&active_signal_set, memory_order_acquire);
    if (epoch == 0 || epoch == signal_busy) return FALSE;
    uint8_t packet[5];
    signal_packet(packet, epoch, control == CTRL_C_EVENT ? 1 : 2);
    (void)send(signal_write_end, (const char *)packet, sizeof packet, 0);
    return TRUE;
}

static int bind_signal_socket(SOCKET *socket, struct sockaddr_in *address)
{
    *socket = WSASocketW(AF_INET, SOCK_DGRAM, IPPROTO_UDP, NULL, 0, WSA_FLAG_NO_HANDLE_INHERIT);
    if (*socket == INVALID_SOCKET) return EIO;
    *address = (struct sockaddr_in){.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    u_long nonblocking = 1;
    int length = sizeof *address;
    if (ioctlsocket(*socket, FIONBIO, &nonblocking) != 0 ||
        bind(*socket, (const struct sockaddr *)address, length) != 0 ||
        getsockname(*socket, (struct sockaddr *)address, &length) != 0) return EIO;
    return 0;
}

static int prepare_console_channel(void)
{
    if (signal_read_end != INVALID_SOCKET) return 0;
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup) != 0) return EIO;
    SOCKET receiver = INVALID_SOCKET, sender = INVALID_SOCKET;
    struct sockaddr_in receive_at, send_from;
    int error = bind_signal_socket(&receiver, &receive_at);
    if (error == 0) error = bind_signal_socket(&sender, &send_from);
    if (error == 0 && (connect(sender, (const struct sockaddr *)&receive_at, sizeof receive_at) != 0 ||
                       connect(receiver, (const struct sockaddr *)&send_from, sizeof send_from) != 0)) error = EIO;
    if (error != 0) {
        if (receiver != INVALID_SOCKET) closesocket(receiver);
        if (sender != INVALID_SOCKET) closesocket(sender);
        WSACleanup();
        return error;
    }
    signal_read_end = receiver;
    signal_write_end = sender;
    return 0;
}

static int start_signal_subscription(int64_t *descriptor)
{
    int error = prepare_console_channel();
    if (error != 0) return error;
    if (!SetConsoleCtrlHandler(record_console_signal, TRUE)) return windows_error(GetLastError());
    uint8_t discarded[5];
    while (recv(signal_read_end, (char *)discarded, sizeof discarded, 0) > 0) {}
    *descriptor = (int64_t)signal_read_end;
    return 0;
}

static void stop_signal_subscription(void) { (void)SetConsoleCtrlHandler(record_console_signal, FALSE); }
#else
static int signal_pipe[2] = {-1, -1};
static struct sigaction previous_int;
static struct sigaction previous_term;

static void record_signal(int signal)
{
    int saved = errno;
    uint32_t epoch = atomic_load_explicit(&active_signal_set, memory_order_acquire);
    if (epoch != 0 && epoch != signal_busy) {
        uint8_t packet[5];
        signal_packet(packet, epoch, signal == SIGINT ? 1 : 2);
        ssize_t written = write(signal_pipe[1], packet, sizeof packet);
        (void)written;
    }
    errno = saved;
}

static int prepare_signal_pipe(void)
{
    if (signal_pipe[0] >= 0) return 0;
    int pair[2];
#if defined(__linux__)
    if (pipe2(pair, O_CLOEXEC | O_NONBLOCK) != 0) return errno;
#else
    if (pipe(pair) != 0) return errno;
    for (unsigned i = 0; i < 2; ++i) {
        if (fcntl(pair[i], F_SETFD, FD_CLOEXEC) < 0 || fcntl(pair[i], F_SETFL, O_NONBLOCK) < 0) {
            int error = errno;
            close(pair[0]);
            close(pair[1]);
            return error;
        }
    }
#endif
    signal_pipe[0] = pair[0];
    signal_pipe[1] = pair[1];
    return 0;
}

static int install_signals(void)
{
    struct sigaction action = {0};
    action.sa_handler = record_signal;
    action.sa_flags = SA_RESTART;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGINT, &action, &previous_int) != 0) return errno;
    if (sigaction(SIGTERM, &action, &previous_term) != 0) {
        int error = errno;
        (void)sigaction(SIGINT, &previous_int, NULL);
        return error;
    }
    return 0;
}

static int start_signal_subscription(int64_t *descriptor)
{
    int error = prepare_signal_pipe();
    if (error == 0) error = install_signals();
    if (error != 0) return error;
    uint8_t discarded[256];
    while (read(signal_pipe[0], discarded, sizeof discarded) > 0) {}
    *descriptor = signal_pipe[0];
    return 0;
}

static void stop_signal_subscription(void)
{
    (void)sigaction(SIGINT, &previous_int, NULL);
    (void)sigaction(SIGTERM, &previous_term, NULL);
}
#endif

int32_t cavo_rt_std_system_signal_open(int64_t *descriptor, uint32_t *epoch)
{
    uint32_t expected = 0;
    if (!atomic_compare_exchange_strong(&active_signal_set, &expected, signal_busy)) return EBUSY;
    int error = start_signal_subscription(descriptor);
    if (error != 0) {
        atomic_store_explicit(&active_signal_set, 0, memory_order_release);
        return error;
    }
    // Keep the endpoints so an in-flight handler never uses a recycled one.
    if (++signal_epoch == signal_busy) signal_epoch = 1;
    *epoch = signal_epoch;
    atomic_store_explicit(&active_signal_set, signal_epoch, memory_order_release);
    return 0;
}

void cavo_rt_std_system_signal_close(uint32_t epoch)
{
    if (!atomic_compare_exchange_strong(&active_signal_set, &epoch, signal_busy)) return;
    stop_signal_subscription();
    atomic_store_explicit(&active_signal_set, 0, memory_order_release);
}
