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
#if LLAM_VERSION_MAJOR != 3 || LLAM_VERSION_MINOR != 0 || LLAM_VERSION_PATCH != 1
#error Cavo requires the pinned LLAM 3.0.1 runtime SDK
#endif
#if LLAM_ABI_VERSION_MAJOR != 2 || LLAM_ABI_VERSION_MINOR != 7
#error Cavo requires LLAM public ABI 2.7
#endif
#define CAVO_PREEMPT_POLICY LLAM_PREEMPT_POLICY_ASYNC_REQUIRED

/* The native task lowering uses this pinned LP64 prefix, never an inferred C
 * layout. Fail SDK qualification before emitting calls against a changed ABI. */
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8, "Cavo requires LP64 task lowering");
_Static_assert(sizeof(llam_spawn_opts_t) == 40, "LLAM spawn option size changed");
_Static_assert(offsetof(llam_spawn_opts_t, cancel_token) == 24, "LLAM cancel token offset changed");
_Static_assert(offsetof(llam_spawn_opts_t, local_executor) == 32, "LLAM executor offset changed");
_Static_assert(sizeof(llam_select_op_t)==40 && offsetof(llam_select_op_t, result_errno)==32 && offsetof(llam_select_op_t, channel)==8 && offsetof(llam_select_op_t, recv_out)==24, "LLAM select ABI changed");
_Static_assert(sizeof(llam_task_group_opts_t) == 8, "LLAM task group option size changed");
_Static_assert(LLAM_TASK_GROUP_F_LINK_CANCEL == 1, "LLAM linked cancellation flag changed");
_Static_assert(LLAM_TASK_CLASS_DEFAULT == 1, "LLAM default task class changed");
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
static llam_runtime_t *start_managed(void)
{
    llam_runtime_opts_t options;
    llam_preempt_opts_t preemption;
    llam_runtime_t *runtime = NULL;
    if (llam_abi_version() != LLAM_ABI_VERSION) {
        fputs("cavoite / E-RUNTIME-ABI\nLoaded LLAM library does not match public ABI 2.7.\n", stderr);
        return NULL;
    }
    if (llam_runtime_opts_init(&options, sizeof options) != 0 ||
        llam_preempt_opts_init(&preemption, sizeof preemption) != 0) {
        perror("cavoite / E-RUNTIME-OPTIONS");
        return NULL;
    }
    preemption.policy = CAVO_PREEMPT_POLICY;
    if (llam_runtime_create_managed(&options, sizeof options, &preemption,
                                    sizeof preemption, &runtime) != 0) {
        perror("cavoite / E-RUNTIME-START: selected runtime policy unavailable");
        return NULL;
    }
    if (initialize_io(runtime) != 0) {
        llam_runtime_destroy(runtime);
        return NULL;
    }
    active_runtime=runtime;
    return runtime;
}

static int run_managed(cavo_result *result)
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
    finalize_io();
    active_runtime=NULL;
    llam_runtime_destroy(runtime);
    return 0;
}
#endif

int main(int argc, char **argv)
{
    cavo_rt_env_init(argc, argv);
    cavo_result result = {0, 0};
#if defined(CAVO_WITH_LLAM)
    int failure = run_managed(&result);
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
