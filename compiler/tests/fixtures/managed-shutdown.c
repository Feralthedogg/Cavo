/* Loaded into the native host of a test image. LLAM still owns every wait,
 * wake, cancel and retirement operation. The probe only observes milestones. */
#include <pthread.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#ifndef CAVO_TEST_EXECUTOR
#define CAVO_TEST_EXECUTOR 0
#endif

enum {
    MAX_PARKED = 5,
    PARKED_COUNT = CAVO_TEST_EXECUTOR ? 3 : MAX_PARKED,
    QUEUED_LEFT = 6,
    QUEUED_RIGHT = 7,
    PENDING_LEFT = 8,
    PENDING_RIGHT = 9,
    CHECKED_LOCAL = 10,
    UNEXPECTED_RETURN = 11,
    LAST_EVENT = UNEXPECTED_RETURN
};

static const uint64_t HOST_TIMEOUT_NS = UINT64_C(5000000000);
static _Atomic(llam_task_t *) waiters[MAX_PARKED];
static atomic_uint events[LAST_EVENT + 1];

static _Noreturn void stop_fixture_failed(const char *message)
{
    fprintf(stderr, "stop fixture: %s\n", message);
    _Exit(101);
}

/* Called through the checked fixture's atomic observation sites. This leaf
 * never waits, publishes a new LLAM task, or touches a captured owner. */
uint64_t cavo_test_stop_marker(llam_task_t *task, uint64_t event, uint64_t expected,
                               uint32_t operation, uint32_t success, uint32_t failure,
                               uint8_t *matched)
{
    (void)expected;
    (void)operation;
    (void)success;
    (void)failure;
    (void)matched;
    if (event == 0 || event > LAST_EVENT) stop_fixture_failed("invalid event");
    if (event <= PARKED_COUNT) {
        if (task == NULL) stop_fixture_failed("marker outside a managed task");
        atomic_store_explicit(&waiters[event - 1], task, memory_order_release);
    }
    if (event == QUEUED_LEFT || event == QUEUED_RIGHT) {
        if (atomic_load_explicit(&events[PENDING_LEFT], memory_order_acquire) != 1 ||
            atomic_load_explicit(&events[PENDING_RIGHT], memory_order_acquire) != 1) {
            stop_fixture_failed("queue dropped before the select captures");
        }
    }
    return atomic_fetch_add_explicit(&events[event], 1, memory_order_release);
}

static bool every_waiter_parked(void)
{
    for (size_t index = 0; index < PARKED_COUNT; ++index) {
        llam_task_t *task = atomic_load_explicit(&waiters[index], memory_order_acquire);
        if (task == NULL || strcmp(llam_task_state_name(task), "PARKED") != 0) {
            return false;
        }
    }
    return true;
}

static void *stop_when_parked(void *handle)
{
    const uint64_t deadline = llam_now_ns() + HOST_TIMEOUT_NS;
    const struct timespec pause = {.tv_nsec = 1000000L};
    while (!every_waiter_parked()) {
        if (llam_now_ns() >= deadline) stop_fixture_failed("waiters did not all park");
        (void)nanosleep(&pause, NULL);
    }
    fprintf(stderr, "stop fixture: parked=%d\n", PARKED_COUNT);

    llam_runtime_resources_t resources;
    if (llam_runtime_drain_until(handle, llam_now_ns() + HOST_TIMEOUT_NS,
                                 &resources, sizeof resources) != 0) {
        perror("stop fixture: host drain");
        _Exit(102);
    }
    if ((resources.flags & LLAM_RUNTIME_RESOURCE_F_QUIESCENT) == 0 ||
        resources.live_tasks != 0 || resources.blocking_jobs != 0 ||
        resources.bound_native_workers != 0) {
        stop_fixture_failed("host drain returned before quiescence");
    }
    return NULL;
}

static void stop_fixture_finish(pthread_t thread, llam_runtime_t *runtime, const cavo_result *result)
{
    if (pthread_join(thread, NULL) != 0) stop_fixture_failed("join of stop thread failed");
    llam_runtime_resources_t resources;
    if (llam_runtime_get_resources_ex(runtime, &resources, sizeof resources) != 0 ||
        resources.admitted_tasks != 0 || resources.bound_native_workers != 0) {
        stop_fixture_failed("tasks or native workers remain after join");
    }
    for (unsigned event = 1; event <= LAST_EVENT; ++event) {
        bool expected = event <= PARKED_COUNT ||
            (CAVO_TEST_EXECUTOR ? event == CHECKED_LOCAL
                                : event >= QUEUED_LEFT && event <= PENDING_RIGHT);
        unsigned actual = atomic_load_explicit(&events[event], memory_order_relaxed);
        if (actual != (unsigned)expected) {
            fprintf(stderr, "stop fixture: event %u count=%u expected=%u\n",
                    event, actual, (unsigned)expected);
            _Exit(103);
        }
    }
    if (CAVO_TEST_EXECUTOR ? result->status != 2 : result->status != 0) {
        stop_fixture_failed("unexpected root status");
    }
    fprintf(stderr, "stop fixture: quiescent, exact cleanup, root_status=%d\n", result->status);
}
