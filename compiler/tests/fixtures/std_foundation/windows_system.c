#define WIN32_LEAN_AND_MEAN
#include "../../../runtime/std_system.c"
#include "../../../runtime/cavo.h"
#include "../../../runtime/win_sys_io.h"
#include "../../../runtime/win_sys_net.c"
#include "../../../runtime/win_sys_fs.c"
#include "../../../runtime/win_sys_process.c"
#include "../../../runtime/win_sys_io.c"
#include <stdio.h>

#define REQUIRE(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "line %d: %s (Win32 error %lu)\n", __LINE__, #condition, GetLastError()); \
        exit(1); \
    } \
} while (0)

static int check_path(int operation, const char *first, const char *second,
                      uint8_t *output, uint64_t capacity, uint64_t *used)
{
    PathJob job = {first, strlen(first), second, strlen(second), output, capacity, used, operation};
    return cavo_rt_std_system_path(&job);
}

static void write_fixture_file(const wchar_t *name)
{
    HANDLE handle = CreateFileW(name, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
    REQUIRE(handle != INVALID_HANDLE_VALUE);
    const uint8_t bytes[] = {0, 255, 128, 10};
    DWORD written = 0;
    REQUIRE(WriteFile(handle, bytes, sizeof bytes, &written, NULL));
    REQUIRE(written == sizeof bytes && CloseHandle(handle));
}

static void verify_directory_identity(void)
{
    HANDLE expected = open_path(L"keep", FILE_READ_ATTRIBUTES, share_path, OPEN_EXISTING, inspect_path);
    HANDLE parent = open_path(L".", FILE_LIST_DIRECTORY, share_path, OPEN_EXISTING, inspect_path);
    REQUIRE(expected != INVALID_HANDLE_VALUE && parent != INVALID_HANDLE_VALUE);
    BY_HANDLE_FILE_INFORMATION info;
    REQUIRE(GetFileInformationByHandle(expected, &info));
    uint64_t expected_id = ((uint64_t)info.nFileIndexHigh << 32) | info.nFileIndexLow;
    REQUIRE(check_windows_child(expected, expected_id) == 0);
    const wchar_t current[] = L"tree";
    _Alignas(FILE_ID_BOTH_DIR_INFO) unsigned char record[
        sizeof(FILE_ID_BOTH_DIR_INFO) + sizeof current] = {0};
    FILE_ID_BOTH_DIR_INFO *entry = (FILE_ID_BOTH_DIR_INFO *)record;
    entry->FileAttributes = FILE_ATTRIBUTE_DIRECTORY;
    entry->FileId.QuadPart = (LONGLONG)expected_id;
    entry->FileNameLength = sizeof current - sizeof(wchar_t);
    memcpy(entry->FileName, current, sizeof current);
    REQUIRE(remove_windows_child(parent, entry, 0) == EBUSY);
    REQUIRE(GetFileAttributesW(L"tree\\sub") != INVALID_FILE_ATTRIBUTES);
    REQUIRE(CloseHandle(parent) && CloseHandle(expected));
}

static void path_actions(void)
{
    uint8_t data[path_limit];
    uint64_t used = 0;
    REQUIRE(check_path(current_dir, "", "", data, sizeof data, &used) == 0 && used != 0);
    REQUIRE(check_path(temp_dir, "", "", data, sizeof data, &used) == 0 && used != 0);
    REQUIRE(check_path(current_dir, "", "", data, 1, &used) == ERANGE && used == 0);
    REQUIRE(CreateDirectoryW(L"tree", NULL));
    REQUIRE(CreateDirectoryW(L"tree\\sub", NULL));
    write_fixture_file(L"tree\\sub\\\xAC00.txt");
    const char name[] = "tree/sub/\xEA\xB0\x80.txt";
    REQUIRE(check_path(canonical, name, "", data, sizeof data, &used) == 0 && used > strlen(name));
    REQUIRE(check_path(stat_link, name, "", data, sizeof data, &used) == 0);
    REQUIRE(used == 9 && data[0] == 4 && data[8] == 1);
    REQUIRE(check_path(copy_path, name, "tree/copy.txt", data, sizeof data, &used) == 0);
    REQUIRE(used == 8 && data[0] == 4);
    REQUIRE(check_path(copy_path, name, name, data, sizeof data, &used) == EINVAL && used == 0);
    REQUIRE(check_path(stat_link, name, "", data, sizeof data, &used) == 0 && data[0] == 4);
    REQUIRE(check_path(remove_tree, ".", "", data, sizeof data, &used) == EINVAL);
    REQUIRE(check_path(remove_tree, "tree/sub/..", "", data, sizeof data, &used) == EINVAL);
    REQUIRE(check_path(remove_tree, "\\\\server\\share\\", "", data, sizeof data, &used) == EINVAL);
    REQUIRE(check_path(remove_tree, "\\\\?\\UNC\\server\\share\\", "", data, sizeof data, &used) == EINVAL);
    REQUIRE(check_path(remove_dir, "tree", "", data, sizeof data, &used) == ENOTEMPTY);
    REQUIRE(check_path(stat_link, "bad\xFF", "", data, sizeof data, &used) == EILSEQ);

    for (int index = 0; index < 32; ++index) {
        wchar_t name_buffer[32];
        REQUIRE(swprintf(name_buffer, 32, L"tree\\child-%d", index) > 0);
        write_fixture_file(name_buffer);
    }
    REQUIRE(CreateDirectoryW(L"keep", NULL));
    write_fixture_file(L"keep\\file.txt");
    verify_directory_identity();
    wchar_t absolute[path_limit];
    REQUIRE(GetFullPathNameW(L"keep", path_limit, absolute, NULL) < path_limit);
    DWORD link_flags = SYMBOLIC_LINK_FLAG_DIRECTORY;
    if (CreateSymbolicLinkW(L"tree\\shortcut", absolute, link_flags | SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE) ||
        CreateSymbolicLinkW(L"tree\\shortcut", absolute, link_flags)) {
        REQUIRE(check_path(stat_link, "tree/shortcut", "", data, sizeof data, &used) == 0 && data[8] == 4);
    } else {
        REQUIRE(getenv("CAVO_WINDOWS_REQUIRE_REPARSE") == NULL);
        fputs("Windows symlink fixture unavailable\n", stderr);
    }
    REQUIRE(check_path(remove_tree, "tree/", "", data, sizeof data, &used) == 0);
    REQUIRE(GetFileAttributesW(L"tree") == INVALID_FILE_ATTRIBUTES);
    REQUIRE(GetFileAttributesW(L"keep\\file.txt") != INVALID_FILE_ATTRIBUTES);
    REQUIRE(DeleteFileW(L"keep\\file.txt"));
    REQUIRE(check_path(remove_dir, "keep", "", data, sizeof data, &used) == 0);
}

static void require_packet(int64_t descriptor, uint32_t epoch, uint8_t kind)
{
    uint8_t data[5], expected[5];
    uint64_t used;
    REQUIRE(cavo_rt_sys_read_sync(descriptor, data, sizeof data, 0, 0, &used) == 0);
    signal_packet(expected, epoch, kind);
    REQUIRE(used == sizeof data && memcmp(data, expected, sizeof data) == 0);
}

static void console_subscription(void)
{
    int64_t receiver = -1, duplicate;
    uint32_t epoch = 0, other;
    REQUIRE(cavo_rt_std_system_signal_open(&receiver, &epoch) == 0 && epoch != 0);
    REQUIRE(cavo_rt_std_system_signal_open(&duplicate, &other) == EBUSY);
    uint8_t data[5];
    uint64_t used = 99;
    REQUIRE(cavo_rt_sys_read_sync(receiver, data, sizeof data, 1, 0, &used) == ETIMEDOUT && used == 0);
    REQUIRE(!record_console_signal(CTRL_CLOSE_EVENT));
    REQUIRE(record_console_signal(CTRL_C_EVENT));
    require_packet(receiver, epoch, 1);
    REQUIRE(record_console_signal(CTRL_BREAK_EVENT));
    require_packet(receiver, epoch, 2);
    REQUIRE(record_console_signal(CTRL_BREAK_EVENT));
    cavo_rt_std_system_signal_close(epoch);
    REQUIRE(!record_console_signal(CTRL_C_EVENT));
    REQUIRE(cavo_rt_std_system_signal_open(&receiver, &other) == 0 && other != epoch);
    REQUIRE(recv((SOCKET)receiver, (char *)data, sizeof data, 0) == SOCKET_ERROR);
    REQUIRE(WSAGetLastError() == WSAEWOULDBLOCK);
    cavo_rt_std_system_signal_close(other);
}

int main(void)
{
    path_actions();
    console_subscription();
    puts("Windows paths and console handler channel passed");
    return 0;
}
