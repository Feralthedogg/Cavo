#define _POSIX_C_SOURCE 200809L
#include "cavo.h"
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

static int initialize_io(void *runtime)
{
#if defined(CAVO_WITH_IO)
    if (cavo_rt_io_initialize(runtime) != 0) {
        fputs("cavoite / E-RUNTIME-IO\nCould not initialize standard output.\n", stderr);
        return 125;
    }
#else
    (void)runtime;
#endif
    return 0;
}

static void finalize_io(void)
{
#if defined(CAVO_WITH_IO)
    if (cavo_rt_io_finalize() != 0) cavo_rt_abort();
#endif
}

#if defined(CAVO_WITH_LLAM)
#include <llam/managed.h>
#if LLAM_VERSION_MAJOR != 3 || LLAM_VERSION_MINOR != 1 || LLAM_VERSION_PATCH > 1
#error Cavo requires a pinned LLAM 3.1 SDK
#endif
#if LLAM_ABI_VERSION_MAJOR != 2 || LLAM_ABI_VERSION_MINOR != 7 + LLAM_VERSION_PATCH
#error The selected LLAM public ABI disagrees with the pinned SDK
#endif
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#if defined(_WIN32)
#include <io.h>
#include <sys/stat.h>
#else
#include <unistd.h>
#endif
#ifdef CAVO_TEST_YIELD_EVERY
#define CAVO_PREEMPT_POLICY LLAM_PREEMPT_POLICY_COOPERATIVE
#else
#define CAVO_PREEMPT_POLICY LLAM_PREEMPT_POLICY_ASYNC_REQUIRED
#endif

/* The native task lowering uses this pinned LP64 prefix, never an inferred C
 * layout. Fail SDK qualification before emitting calls against a changed ABI. */
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8, "Cavo requires LP64 task lowering");
_Static_assert(sizeof(llam_spawn_opts_t) == 40, "LLAM spawn option size changed");
_Static_assert(offsetof(llam_spawn_opts_t, task_class) == 0 &&
               offsetof(llam_spawn_opts_t, stack_class) == 4 &&
               offsetof(llam_spawn_opts_t, flags) == 8 &&
               offsetof(llam_spawn_opts_t, reserved0) == 12 &&
               offsetof(llam_spawn_opts_t, deadline_ns) == 16,
               "LLAM spawn option fields changed");
_Static_assert(offsetof(llam_spawn_opts_t, cancel_token) == 24, "LLAM cancel token offset changed");
_Static_assert(offsetof(llam_spawn_opts_t, local_executor) == 32, "LLAM executor offset changed");
_Static_assert(sizeof(llam_select_op_t)==40 && offsetof(llam_select_op_t, result_errno)==32 && offsetof(llam_select_op_t, channel)==8 && offsetof(llam_select_op_t, recv_out)==24, "LLAM select ABI changed");
_Static_assert(sizeof(llam_task_group_opts_t) == 8, "LLAM task group option size changed");
_Static_assert(LLAM_TASK_GROUP_F_LINK_CANCEL == 1, "LLAM linked cancellation flag changed");
_Static_assert(LLAM_TASK_CLASS_DEFAULT == 1, "LLAM default task class changed");
_Static_assert(LLAM_STACK_CLASS_DEFAULT == 0, "LLAM default stack class changed");
_Static_assert(sizeof(llam_runtime_resources_t) == 64 &&
               _Alignof(llam_runtime_resources_t) == 8 &&
               offsetof(llam_runtime_resources_t, flags) == 60 &&
               LLAM_RUNTIME_RESOURCE_F_DRAINING == 2,
               "LLAM runtime drain observation ABI changed");
_Static_assert(sizeof(llam_file_stat_t) == 48 &&
               offsetof(llam_file_stat_t, size) == 0 &&
               offsetof(llam_file_stat_t, type) == 36 &&
               LLAM_FILE_TYPE_REGULAR == 1 &&
               LLAM_FILE_TYPE_DIRECTORY == 2,
               "LLAM file stat ABI changed");
#if !defined(_WIN32)
_Static_assert(sizeof(llam_fd_t) == 4 && sizeof(llam_handle_t) == 4,
               "POSIX LLAM descriptor ABI changed");
#endif

/* Published before admission, immutable until every managed entry has joined.
 * This is the image's one host runtime, never OS-thread-local state. */
static llam_runtime_t *active_runtime;
void *cavo_rt_runtime_handle(void){return active_runtime;}

static FILE *open_trace_file(void)
{
#if defined(_WIN32)
    const wchar_t *path = _wgetenv(L"CAVO_RUNTIME_TRACE");
#else
    const char *path = getenv("CAVO_RUNTIME_TRACE");
#endif
    if (path == NULL) {
        errno = 0;
        return NULL;
    }
#if LLAM_ABI_VERSION_MINOR >= 8
#if defined(_WIN32)
    int fd = _wopen(path, _O_WRONLY | _O_CREAT | _O_EXCL | _O_BINARY | _O_NOINHERIT,
                    _S_IREAD | _S_IWRITE);
    if (fd < 0) return NULL;
    FILE *file = _fdopen(fd, "wb");
    if (file == NULL) {
        int saved_errno = errno;
        (void)_close(fd);
        errno = saved_errno;
    }
#else
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd < 0) return NULL;
    FILE *file = fdopen(fd, "wb");
    if (file == NULL) {
        int saved_errno = errno;
        (void)close(fd);
        errno = saved_errno;
    }
#endif
    return file;
#else
    errno = ENOTSUP;
    return NULL;
#endif
}

static int write_trace_header(FILE *file)
{
    const char *image = getenv("CAVO_RUNTIME_TRACE_IMAGE");
    if (image == NULL || strlen(image) != 64 || strspn(image, "0123456789abcdef") != 64) {
        errno = EINVAL;
        return -1;
    }
    return fprintf(file, "{\"type\":\"cavo\",\"schema\":1,\"image\":\"sha256:%s\"}\n", image) < 0
        || fflush(file) != 0 ? -1 : 0;
}

static int write_runtime_trace(llam_runtime_t *runtime, FILE *file)
{
    if (file == NULL) return 0;
#if LLAM_ABI_VERSION_MINOR >= 8
#if defined(_WIN32)
    return llam_runtime_write_trace_json_handle(runtime, _fileno(file));
#else
    return llam_runtime_write_trace_json_handle(runtime, fileno(file));
#endif
#else
    (void)runtime;
    errno = ENOTSUP;
    return -1;
#endif
}

static llam_runtime_t *start_managed(void)
{
    llam_runtime_opts_t options;
    llam_preempt_opts_t preemption;
    llam_runtime_t *runtime = NULL;
    if (llam_abi_version() != LLAM_ABI_VERSION) {
        fprintf(stderr, "cavoite / E-RUNTIME-ABI\nLoaded LLAM library does not match public ABI %u.%u.\n",
                LLAM_ABI_VERSION_MAJOR, LLAM_ABI_VERSION_MINOR);
        return NULL;
    }
    if (llam_runtime_opts_init(&options, sizeof options) != 0 ||
        llam_preempt_opts_init(&preemption, sizeof preemption) != 0) {
        perror("cavoite / E-RUNTIME-OPTIONS");
        return NULL;
    }
    preemption.policy = CAVO_PREEMPT_POLICY;
#if defined(CAVO_ONE_PORTABLE_WORKER)
    options.worker_count = 1;
#endif
#ifdef CAVO_TEST_YIELD_EVERY
    options.worker_count = 1;
    options.deterministic = 1;
    options.forced_yield_every = CAVO_TEST_YIELD_EVERY;
#endif
    if (llam_runtime_create_managed(&options, sizeof options, &preemption,
                                    sizeof preemption, &runtime) != 0) {
        perror("cavoite / E-RUNTIME-START: selected runtime policy unavailable");
        return NULL;
    }
    if (initialize_io(runtime) != 0) {
        llam_runtime_destroy(runtime);
        return NULL;
    }
#if defined(CAVO_WITH_CHANNEL)
    llam_preempt_info_t startup_info;
    if (llam_runtime_preempt_info_ex(runtime, &startup_info, sizeof startup_info) == 0) {
        cavo_rt_channel_set_processors(startup_info.portable_processors);
    }
#endif
    active_runtime=runtime;
    return runtime;
}

static int run_managed(cavo_result *result, FILE *trace)
{
    llam_runtime_t *runtime = start_managed();
    if (runtime == NULL) return 125;
    llam_task_t *task = llam_runtime_spawn_ex(runtime, cavo_program_entry, result, NULL, 0);
    if (task == NULL) {
        perror("cavoite / E-RUNTIME-ADMISSION");
        finalize_io();
        llam_runtime_destroy(runtime);
        return 125;
    }
    /* A failed run/join does not prove that the host stack is no longer used.
     * Stop the process rather than returning through live borrowed storage. */
    if (llam_runtime_run_handle(runtime) != 0 || llam_join(task) != 0) {
        perror("cavoite / E-RUNTIME-RECLAIM");
        cavo_rt_abort();
    }
    llam_preempt_info_t info;
    if (llam_runtime_preempt_info_ex(runtime, &info, sizeof info) != 0 ||
        info.effective_policy != CAVO_PREEMPT_POLICY ||
        (CAVO_PREEMPT_POLICY == LLAM_PREEMPT_POLICY_ASYNC_REQUIRED &&
         (info.reason != LLAM_PREEMPT_REASON_NONE || info.registered_entries == 0))) {
        fputs("cavoite / E-RUNTIME-POLICY\nThe selected LLAM policy was not established.\n", stderr);
        cavo_rt_abort();
    }
    if (getenv("CAVO_RUNTIME_STATS") != NULL) {
        (void)llam_runtime_write_stats_json_handle(runtime, 2);
    }
    int trace_failed = write_runtime_trace(runtime, trace) != 0;
    if (trace_failed) perror("cavoite / E-RUNTIME-TRACE");
    finalize_io();
    active_runtime=NULL;
    llam_runtime_destroy(runtime);
    return trace_failed ? 125 : 0;
}
#endif

int main(int argc, char **argv)
{
    cavo_rt_env_init(argc, argv);
    cavo_result result = {0, 0};
#if defined(CAVO_WITH_LLAM)
    FILE *trace = open_trace_file();
    if (trace == NULL && errno != 0) {
        perror("cavoite / E-RUNTIME-TRACE");
        return 125;
    }
    if (trace != NULL && write_trace_header(trace) != 0) {
        perror("cavoite / E-RUNTIME-TRACE");
        (void)fclose(trace);
        return 125;
    }
    int failure = run_managed(&result, trace);
    if (trace != NULL && fclose(trace) != 0 && failure == 0) {
        perror("cavoite / E-RUNTIME-TRACE");
        return 125;
    }
    if (failure != 0) return failure;
#else
    if (initialize_io(NULL) != 0) return 125;
    cavo_program_entry(&result);
    finalize_io();
#endif
    if (result.status != 0) {
        fprintf(stderr, "cavoite / E-RUNTIME-TASK\nRoot task %s.\n",
                result.status == 2 ? "was cancelled" : "panicked");
        return 125;
    }
    return result.exit_code;
}
