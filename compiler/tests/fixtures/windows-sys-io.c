/* Appended to the Windows runtime translation unit for the adapter smoke. */
#define EXPECT(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "%d: %s (errno %d, Win32 %lu)\n", __LINE__, #condition, errno, GetLastError()); \
        exit(1); \
    } \
} while (0)

static void check_files(void)
{
    static const char original[] = "cavo-\xc3\xa9.tmp";
    static const char renamed[] = "cavo-\xc3\xa9-renamed.tmp";
    const unsigned char data[] = {1, 0, 255, 9};
    unsigned char result[4];
    int64_t handle, second;
    uint64_t count;
    EXPECT(cavo_rt_sys_fs_open_sync(original, 4, &handle) == 0);
    EXPECT(cavo_rt_sys_write_sync(handle, data, sizeof data, 0, 0, &count) == 0 && count == sizeof data);
    WinPositioned read = {.fd = handle, .buffer = result, .length = sizeof result, .count = &count};
    EXPECT(cavo_rt_sys_fs_read_at(&read) == 0 && count == sizeof result && memcmp(data, result, count) == 0);
    EXPECT(cavo_rt_sys_read_sync(handle, result, sizeof result, 0, 0, &count) == 0 && count == 0);
    EXPECT(cavo_rt_sys_fs_sync(handle) == 0);

    WinFileControl control = {.fd = handle, .value = 3, .out = &count, .operation = 1};
    EXPECT(cavo_rt_sys_fs_control(&control) == 0);
    control.operation = 2;
    EXPECT(cavo_rt_sys_fs_control(&control) == 0 && count == 1);
    EXPECT(cavo_rt_sys_fs_open_sync(original, 3, &second) == 0);
    control.fd = second;
    EXPECT(cavo_rt_sys_fs_control(&control) == 0 && count == 0);
    EXPECT(cavo_rt_sys_close_sync(second) == 0);
    EXPECT(cavo_rt_sys_close_sync(handle) == 0);

    const char *paths[] = {original, renamed};
    EXPECT(cavo_rt_sys_fs_rename(paths) == 0);
    uint32_t kind;
    EXPECT(cavo_rt_sys_fs_stat_sync(renamed, &count, &kind) == 0 && count == 3 && kind == 1);
    uint8_t names[4096];
    WinNameJob listing = {.name = ".", .length = 1, .data = names, .capacity = sizeof names, .count = &count};
    EXPECT(cavo_rt_sys_fs_read_dir(&listing) == 0);
    bool found = false;
    for (uint64_t at = 0; at < count; at += strlen((char *)names + at) + 1)
        found |= strcmp((char *)names + at, renamed) == 0;
    EXPECT(found && cavo_rt_sys_fs_remove(renamed) == 0);
}

static void check_tcp(void)
{
    const uint8_t loopback[] = {127, 0, 0, 1};
    int64_t listener, client, server;
    uint16_t port;
    EXPECT(cavo_rt_sys_net_bind(loopback, sizeof loopback, 0, 0, &listener) == 0);
    EXPECT(cavo_rt_sys_net_local_port(listener, &port) == 0 && port != 0);
    EXPECT(cavo_rt_sys_net_accept_sync(listener, win_socket_clock(), &server) == ETIMEDOUT && server < 0);
    uint64_t deadline = win_socket_clock() + UINT64_C(3000000000);
    EXPECT(cavo_rt_sys_net_connect_sync(loopback, sizeof loopback, port, 0, deadline, &client) == 0);
    EXPECT(cavo_rt_sys_net_accept_sync(listener, deadline, &server) == 0);
    EXPECT(cavo_rt_sys_net_control(client, 0, 1) == 0);
    uint64_t count;
    char byte = 0;
    EXPECT(cavo_rt_sys_write_sync(client, "x", 1, 1, deadline, &count) == 0 && count == 1);
    EXPECT(cavo_rt_sys_read_sync(server, &byte, 1, 1, deadline, &count) == 0 && count == 1 && byte == 'x');
    EXPECT(cavo_rt_sys_net_control(client, 2, SD_SEND) == 0);
    EXPECT(cavo_rt_sys_read_sync(server, &byte, 1, 1, deadline, &count) == 0 && count == 0);
    EXPECT(cavo_rt_sys_close_sync(client) == 0 && cavo_rt_sys_close_sync(server) == 0);
    EXPECT(cavo_rt_sys_close_sync(listener) == 0);
}

static void check_udp_and_dns(void)
{
    const uint8_t loopback[] = {127, 0, 0, 1};
    int64_t left, right;
    uint16_t port;
    EXPECT(cavo_rt_sys_udp_bind(loopback, 4, 0, 0, &left) == 0);
    EXPECT(cavo_rt_sys_udp_bind(loopback, 4, 0, 0, &right) == 0);
    EXPECT(cavo_rt_sys_net_local_port(right, &port) == 0);
    WinAddress address;
    uint32_t size;
    EXPECT(cavo_rt_sys_udp_encode(loopback, 4, port, 0, &address, &size) == 0);
    EXPECT(cavo_rt_sys_udp_send_sync(left, "\0!", 2, 0, &address, size) == 2);
    uint64_t deadline = win_socket_clock() + UINT64_C(3000000000);
    EXPECT(win_wait_socket((SOCKET)right, POLLIN, deadline) == 0);
    size = sizeof address;
    char bytes[2];
    EXPECT(cavo_rt_sys_udp_recv_sync(right, bytes, sizeof bytes, 0, &address, &size) == 2);
    EXPECT(bytes[0] == '\0' && bytes[1] == '!');
    EXPECT(cavo_rt_sys_close_sync(left) == 0 && cavo_rt_sys_close_sync(right) == 0);
    uint8_t endpoints[184];
    uint64_t count;
    WinNameJob job = {.name = "127.0.0.1", .length = 9, .data = endpoints, .capacity = sizeof endpoints,
                       .count = &count, .port = 4312, .deadline = deadline};
    EXPECT(cavo_rt_sys_net_resolve(&job) == 0 && count == 23 && endpoints[0] == 4 &&
           memcmp(loopback, endpoints + 1, 4) == 0);
}

static int child_process(int argc, wchar_t **argv)
{
    EXPECT(argc == 4 && wcscmp(argv[2], L"a & b \"q\" \\") == 0 && *argv[3] == '\0');
    wchar_t value[16];
    EXPECT(GetEnvironmentVariableW(L"CAVO_SMOKE_ENV", value, 16) == 5 && wcscmp(value, L"child") == 0);
    EXPECT(GetEnvironmentVariableW(L"CAVO_SMOKE_GONE", value, 16) == 0);
    wchar_t cwd[WIN_PATH_LIMIT];
    EXPECT(GetCurrentDirectoryW(WIN_PATH_LIMIT, cwd) > 0 && wcsstr(cwd, L"test-child") != NULL);
    DWORD count;
    char bytes[3];
    EXPECT(ReadFile(GetStdHandle(STD_INPUT_HANDLE), bytes, sizeof bytes, &count, NULL) &&
           count == sizeof bytes && memcmp(bytes, "a\0b", count) == 0);
    EXPECT(WriteFile(GetStdHandle(STD_OUTPUT_HANDLE), bytes, count, &count, NULL) && count == sizeof bytes);
    EXPECT(WriteFile(GetStdHandle(STD_ERROR_HANDLE), "error", 5, &count, NULL) && count == 5);
    return 42;
}

static void check_process(void)
{
    wchar_t absolute[WIN_PATH_LIMIT];
    EXPECT(GetModuleFileNameW(NULL, absolute, WIN_PATH_LIMIT) > 0);
    char executable[WIN_PATH_LIMIT];
    EXPECT(WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, absolute, -1,
                               executable, sizeof executable, NULL, NULL) > 0);
    EXPECT(CreateDirectoryW(L"test-child", NULL));
    EXPECT(SetEnvironmentVariableW(L"CAVO_SMOKE_GONE", L"parent"));
    const char fields[] = "\0test-child\0\0CAVO_SMOKE_ENV=child\0cavo_smoke_gone\0\0";
    const char args[] = "--child\0a & b \"q\" \\\0\0";
    char combined[WIN_PATH_LIMIT + sizeof fields + sizeof args];
    size_t length = sizeof fields - 1;
    memcpy(combined, fields, length);
    size_t path = strlen(executable) + 1;
    memcpy(combined + length, executable, path);
    length += path;
    memcpy(combined + length, args, sizeof args - 1);
    length += sizeof args - 1;
    const uint8_t input[] = {'a', 0, 'b'};
    uint8_t stdout_data[16], stderr_data[16];
    uint32_t kind;
    int32_t code;
    uint64_t sent, errors;
    WinOutputJob job = {.process = {combined, length, &kind, &code, input, sizeof input, 1},
        .output = {stdout_data, sizeof stdout_data, &sent}, .error = {stderr_data, sizeof stderr_data, &errors}};
    EXPECT(cavo_rt_sys_process_output(&job) == 0 && kind == 1 && code == 42);
    EXPECT(sent == 3 && errors == 5 && memcmp(stdout_data, input, 3) == 0 && memcmp(stderr_data, "error", 5) == 0);
    wchar_t unchanged[16];
    EXPECT(GetEnvironmentVariableW(L"CAVO_SMOKE_GONE", unchanged, 16) == 6);
    EXPECT(RemoveDirectoryW(L"test-child"));
    const char batch[] = "denied.cmd\0";
    WinProcessJob command = {.bytes = batch, .length = sizeof batch - 1, .kind = &kind, .status = &code};
    EXPECT(cavo_rt_sys_process_status(&command) == ENOEXEC);
}

int wmain(int argc, wchar_t **argv)
{
    if (argc > 1) return child_process(argc, argv);
    check_files();
    check_tcp();
    check_udp_and_dns();
    check_process();
    puts("Windows file, TCP/UDP/DNS, direct process and byte pipes passed");
    return 0;
}
