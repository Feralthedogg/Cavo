enum { PROCESS_ARGS = 1025, PROCESS_BYTES = 1048576, COMMAND_CHARS = 32767 };

typedef struct {
    const char *bytes;
    uint64_t length;
    uint32_t *kind;
    int32_t *status;
    const uint8_t *input;
    uint64_t input_length;
    uint32_t feed_input;
} WinProcessJob;

typedef struct {
    uint8_t *data;
    uint64_t capacity;
    uint64_t *count;
} WinCapture;

typedef struct {
    WinProcessJob process;
    WinCapture output;
    WinCapture error;
} WinOutputJob;

typedef struct {
    const char *arguments[PROCESS_ARGS + 1];
    const char *changes[PROCESS_ARGS + 1];
    const char *cwd;
    const char *stdin_path;
} WinProcessOptions;

_Static_assert(sizeof(WinProcessJob) == 56 && offsetof(WinProcessJob, feed_input) == 48 &&
               sizeof(WinOutputJob) == 104 && offsetof(WinOutputJob, error) == 80, "process jobs");

static const char *next_field(const char **cursor, const char *end)
{
    const char *value = *cursor;
    if (value >= end) return NULL;
    const char *nul = memchr(value, 0, (size_t)(end - value));
    if (nul == NULL) return NULL;
    *cursor = nul + 1;
    return value;
}

static int process_options(const WinProcessJob *job, WinProcessOptions *options)
{
    if (job->length == 0 || job->length > PROCESS_BYTES) return E2BIG;
    const char *cursor = job->bytes, *end = cursor + job->length;
    if (*cursor == 0) {
        ++cursor;
        options->cwd = next_field(&cursor, end);
        options->stdin_path = next_field(&cursor, end);
        if (options->cwd == NULL || options->stdin_path == NULL) return EINVAL;
        for (size_t index = 0;; ++index) {
            const char *change = next_field(&cursor, end);
            if (change == NULL || *change == '=') return EINVAL;
            if (*change == '\0') break;
            if (index == PROCESS_ARGS) return E2BIG;
            options->changes[index] = change;
        }
    }
    for (size_t index = 0; cursor < end; ++index) {
        if (index == PROCESS_ARGS) return E2BIG;
        options->arguments[index] = next_field(&cursor, end);
        if (options->arguments[index] == NULL) return EINVAL;
    }
    return options->arguments[0] != NULL && *options->arguments[0] != '\0' ? 0 : EINVAL;
}

static wchar_t *wide_string(const char *input, int *error)
{
    int count = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, input, -1, NULL, 0);
    if (count == 0) { *error = win_error(GetLastError()); return NULL; }
    wchar_t *output = malloc((size_t)count * sizeof(*output));
    if (output == NULL) { *error = ENOMEM; return NULL; }
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, input, -1, output, count)) {
        *error = win_error(GetLastError());
        free(output);
        return NULL;
    }
    return output;
}

typedef struct { wchar_t data[COMMAND_CHARS]; size_t length; } WinCommand;

static bool append_argument_char(WinCommand *command, wchar_t value, size_t count)
{
    if (count >= COMMAND_CHARS - command->length) return false;
    for (size_t i = 0; i < count; ++i) command->data[command->length++] = value;
    return true;
}

static int quote_argument(WinCommand *command, const wchar_t *text)
{
    if (command->length != 0 && !append_argument_char(command, L' ', 1)) return E2BIG;
    if (!append_argument_char(command, L'"', 1)) return E2BIG;
    while (true) {
        size_t slashes = 0;
        while (*text == L'\\') { ++text; ++slashes; }
        bool end = *text == L'\0';
        if (end || *text == L'"') slashes = slashes * 2 + !end;
        if (!append_argument_char(command, L'\\', slashes)) return E2BIG;
        if (end) break;
        if (!append_argument_char(command, *text++, 1)) return E2BIG;
    }
    return append_argument_char(command, L'"', 1) ? 0 : E2BIG;
}

static int command_line(const WinProcessOptions *options, WinCommand *command,
                        wchar_t application[WIN_PATH_LIMIT])
{
    int error = win_path(options->arguments[0], application);
    if (error != 0) return error;
    size_t length = wcslen(application);
    if (length < 4 || _wcsicmp(application + length - 4, L".exe") != 0) return ENOEXEC;
    for (size_t i = 0; options->arguments[i] != NULL; ++i) {
        wchar_t *argument = wide_string(options->arguments[i], &error);
        if (argument == NULL) return error;
        error = quote_argument(command, argument);
        free(argument);
        if (error != 0) return error;
    }
    command->data[command->length] = L'\0';
    return 0;
}

static size_t replace_env(wchar_t **entries, size_t count, wchar_t *change)
{
    const wchar_t *equal = wcschr(change, L'=');
    size_t key = equal == NULL ? wcslen(change) : (size_t)(equal - change);
    size_t used = 0;
    for (size_t index = 0; index < count; ++index) {
        wchar_t *entry = entries[index];
        wchar_t *entry_equal = wcschr(entry, L'=');
        if (entry_equal == NULL || (size_t)(entry_equal - entry) != key ||
            CompareStringOrdinal(entry, (int)key, change, (int)key, TRUE) != CSTR_EQUAL)
            entries[used++] = entry;
    }
    if (equal != NULL) entries[used++] = change;
    return used;
}

static int compare_env(const void *a, const void *b)
{
    return CompareStringOrdinal(*(wchar_t *const *)a, -1, *(wchar_t *const *)b, -1, TRUE) - CSTR_EQUAL;
}

static int pack_env(wchar_t **entries, size_t count, wchar_t **output)
{
    size_t total = 2;
    for (size_t i = 0; i < count; ++i) {
        size_t length = wcslen(entries[i]) + 1;
        if (length > WIN_TRANSFER_LIMIT - total) return E2BIG;
        total += length;
    }
    wchar_t *block = calloc(total, sizeof(*block));
    if (block == NULL) return ENOMEM;
    qsort(entries, count, sizeof(*entries), compare_env);
    wchar_t *cursor = block;
    for (size_t i = 0; i < count; ++i) {
        size_t length = wcslen(entries[i]) + 1;
        memcpy(cursor, entries[i], length * sizeof(*cursor));
        cursor += length;
    }
    *output = block;
    return 0;
}

static int env_overlay(const WinProcessOptions *options, wchar_t **output)
{
    if (options->changes[0] == NULL) return 0;
    wchar_t *parent = GetEnvironmentStringsW();
    if (parent == NULL) return win_error(GetLastError());
    size_t count = 0;
    for (wchar_t *entry = parent; *entry != L'\0'; entry += wcslen(entry) + 1) ++count;
    wchar_t **entries = malloc((count + PROCESS_ARGS) * sizeof(*entries));
    wchar_t *changes[PROCESS_ARGS] = {0};
    int error = entries == NULL ? ENOMEM : 0;
    if (entries != NULL) {
        wchar_t *entry = parent;
        for (size_t i = 0; i < count; ++i, entry += wcslen(entry) + 1) entries[i] = entry;
        for (size_t i = 0; options->changes[i] != NULL && error == 0; ++i) {
            changes[i] = wide_string(options->changes[i], &error);
            if (changes[i] != NULL) count = replace_env(entries, count, changes[i]);
        }
        if (error == 0) error = pack_env(entries, count, output);
    }
    for (size_t i = 0; i < PROCESS_ARGS; ++i) free(changes[i]);
    free(entries);
    FreeEnvironmentStringsW(parent);
    return error;
}

typedef struct {
    HANDLE parent, child, thread;
    const uint8_t *input;
    uint64_t input_length;
    WinCapture capture;
    bool feed, truncated;
    int error;
} WinPipe;

static void close_win_handle(HANDLE *handle)
{
    if (*handle != NULL && *handle != INVALID_HANDLE_VALUE) CloseHandle(*handle);
    *handle = NULL;
}

static int open_pipe(WinPipe *pipe, bool input, SECURITY_ATTRIBUTES *security)
{
    HANDLE *read = input ? &pipe->child : &pipe->parent;
    HANDLE *write = input ? &pipe->parent : &pipe->child;
    if (!CreatePipe(read, write, security, 0) ||
        !SetHandleInformation(pipe->parent, HANDLE_FLAG_INHERIT, 0))
        return win_error(GetLastError());
    return 0;
}

static int inherited_stream(WinPipe *pipe, DWORD selector, SECURITY_ATTRIBUTES *security)
{
    HANDLE stream = GetStdHandle(selector);
    if (stream != NULL && stream != INVALID_HANDLE_VALUE) {
        HANDLE self = GetCurrentProcess();
        return DuplicateHandle(self, stream, self, &pipe->child, 0, TRUE, DUPLICATE_SAME_ACCESS)
            ? 0 : win_error(GetLastError());
    }
    DWORD access = selector == STD_INPUT_HANDLE ? GENERIC_READ : GENERIC_WRITE;
    pipe->child = CreateFileW(L"NUL", access, FILE_SHARE_READ | FILE_SHARE_WRITE,
                              security, OPEN_EXISTING, 0, NULL);
    return pipe->child == INVALID_HANDLE_VALUE ? win_error(GetLastError()) : 0;
}

static int prepare_process_pipes(WinPipe pipes[3], const WinProcessOptions *options,
                                 const WinProcessJob *job, const WinCapture *capture)
{
    SECURITY_ATTRIBUTES inherit = {.nLength = sizeof inherit, .bInheritHandle = TRUE};
    int error;
    if (job->feed_input) {
        pipes[0].input = job->input;
        pipes[0].input_length = job->input_length;
        pipes[0].feed = true;
        error = open_pipe(&pipes[0], true, &inherit);
    } else if (options->stdin_path != NULL && *options->stdin_path != '\0') {
        wchar_t path[WIN_PATH_LIMIT];
        error = win_path(options->stdin_path, path);
        if (error == 0) {
            pipes[0].child = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, &inherit, OPEN_EXISTING, 0, NULL);
            if (pipes[0].child == INVALID_HANDLE_VALUE) error = win_error(GetLastError());
        }
    } else {
        error = inherited_stream(&pipes[0], STD_INPUT_HANDLE, &inherit);
    }
    for (unsigned i = 1; i < 3 && error == 0; ++i) {
        if (capture != NULL) {
            pipes[i].capture = capture[i - 1];
            error = open_pipe(&pipes[i], false, &inherit);
        } else {
            error = inherited_stream(&pipes[i], i == 1 ? STD_OUTPUT_HANDLE : STD_ERROR_HANDLE, &inherit);
        }
    }
    return error;
}

static int spawn_windows(WinPipe pipes[3], WinCommand *command, const wchar_t *application,
                          const wchar_t *cwd, wchar_t *environment, PROCESS_INFORMATION *process)
{
    STARTUPINFOEXW startup = {.StartupInfo.cb = sizeof startup, .StartupInfo.dwFlags = STARTF_USESTDHANDLES};
    HANDLE inherited[] = {pipes[0].child, pipes[1].child, pipes[2].child};
    startup.StartupInfo.hStdInput = inherited[0];
    startup.StartupInfo.hStdOutput = inherited[1];
    startup.StartupInfo.hStdError = inherited[2];
    SIZE_T size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    startup.lpAttributeList = malloc(size);
    if (startup.lpAttributeList == NULL) return ENOMEM;
    bool ready = InitializeProcThreadAttributeList(startup.lpAttributeList, 1, 0, &size) != 0;
    int error = 0;
    if (!ready || !UpdateProcThreadAttribute(startup.lpAttributeList, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                                              inherited, sizeof inherited, NULL, NULL))
        error = win_error(GetLastError());
    if (error == 0 && !CreateProcessW(application, command->data, NULL, NULL, TRUE,
                                      CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT,
                                      environment, cwd, &startup.StartupInfo, process))
        error = win_error(GetLastError());
    if (ready) DeleteProcThreadAttributeList(startup.lpAttributeList);
    free(startup.lpAttributeList);
    return error;
}

static int feed_process_pipe(WinPipe *pipe)
{
    uint64_t sent = 0;
    while (sent < pipe->input_length) {
        uint64_t remaining = pipe->input_length - sent;
        DWORD bound = remaining > WIN_TRANSFER_LIMIT ? WIN_TRANSFER_LIMIT : (DWORD)remaining;
        DWORD count;
        if (!WriteFile(pipe->parent, pipe->input + sent, bound, &count, NULL)) {
            int error = win_error(GetLastError());
            return error == EPIPE ? 0 : error;
        }
        if (count == 0) return EIO;
        sent += count;
    }
    return 0;
}

static int drain_process_pipe(WinPipe *pipe)
{
    uint8_t block[4096];
    for (;;) {
        DWORD count;
        if (!ReadFile(pipe->parent, block, sizeof block, &count, NULL)) {
            int error = win_error(GetLastError());
            return error == EPIPE ? 0 : error;
        }
        if (count == 0) return 0;
        uint64_t at = *pipe->capture.count;
        uint64_t remaining = pipe->capture.capacity - at;
        uint64_t stored = remaining < count ? remaining : count;
        if (stored != 0) memcpy(pipe->capture.data + at, block, (size_t)stored);
        *pipe->capture.count = at + stored;
        pipe->truncated |= stored != count;
    }
}

static DWORD WINAPI process_pipe_worker(void *argument)
{
    WinPipe *pipe = argument;
    pipe->error = pipe->feed ? feed_process_pipe(pipe) : drain_process_pipe(pipe);
    close_win_handle(&pipe->parent);
    return 0;
}

static int reap_process(PROCESS_INFORMATION *process, WinPipe pipes[3], const WinProcessJob *job)
{
    int error = 0;
    for (size_t i = 0; i < 3; ++i) {
        if (pipes[i].parent == NULL) continue;
        pipes[i].thread = CreateThread(NULL, 0, process_pipe_worker, &pipes[i], 0, NULL);
        if (pipes[i].thread == NULL) { error = win_error(GetLastError()); break; }
    }
    if (error != 0) TerminateProcess(process->hProcess, 1);
    DWORD status;
    if (WaitForSingleObject(process->hProcess, INFINITE) != WAIT_OBJECT_0 ||
        !GetExitCodeProcess(process->hProcess, &status)) {
        if (error == 0) error = win_error(GetLastError());
    } else {
        *job->kind = 1;
        *job->status = (int32_t)status;
    }
    bool truncated = false;
    for (size_t i = 0; i < 3; ++i) {
        if (pipes[i].thread == NULL) continue;
        if (error != 0) CancelSynchronousIo(pipes[i].thread);
        if (WaitForSingleObject(pipes[i].thread, INFINITE) != WAIT_OBJECT_0) abort();
        if (error == 0) error = pipes[i].error;
        truncated |= pipes[i].truncated;
        close_win_handle(&pipes[i].thread);
    }
    return error != 0 ? error : truncated ? -1 : 0;
}

static int run_windows_process(const WinProcessJob *job, const WinCapture *capture)
{
    WinProcessOptions options = {0};
    WinCommand command = {0};
    wchar_t application[WIN_PATH_LIMIT], cwd[WIN_PATH_LIMIT], *environment = NULL;
    int error = process_options(job, &options);
    if (error == 0) error = command_line(&options, &command, application);
    bool has_cwd = options.cwd != NULL && *options.cwd != '\0';
    if (error == 0 && has_cwd) error = win_path(options.cwd, cwd);
    if (error == 0) error = env_overlay(&options, &environment);
    WinPipe pipes[3] = {0};
    if (error == 0) error = prepare_process_pipes(pipes, &options, job, capture);
    PROCESS_INFORMATION process = {0};
    if (error == 0) error = spawn_windows(pipes, &command, application, has_cwd ? cwd : NULL,
                                          environment, &process);
    free(environment);
    for (size_t i = 0; i < 3; ++i) close_win_handle(&pipes[i].child);
    if (error == 0) error = reap_process(&process, pipes, job);
    for (size_t i = 0; i < 3; ++i) close_win_handle(&pipes[i].parent);
    close_win_handle(&process.hThread);
    close_win_handle(&process.hProcess);
    return error;
}

int32_t cavo_rt_sys_process_status(const void *arg) { return run_windows_process(arg, NULL); }

int32_t cavo_rt_sys_process_output(const void *arg)
{
    const WinOutputJob *job = arg;
    const WinCapture capture[] = {job->output, job->error};
    *capture[0].count = 0;
    *capture[1].count = 0;
    return run_windows_process(&job->process, capture);
}
