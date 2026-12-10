#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <limits.h>
#include <errno.h>
#include <stdlib.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#endif

extern void *cavo_rt_allocate(uint64_t, uint64_t, uint64_t);
extern void cavo_rt_free(void *);
extern _Noreturn void cavo_rt_abort(void);

/* A caller holds an endpoint reference through every operation. A last role
 * closes and acknowledges the LLAM channel before releasing its total ref.
 * The last total ref therefore owns an idle, closed queue and all its values. */
struct channel_control {
    _Atomic(uint64_t) refs;
    _Atomic(uint64_t) senders;
    _Atomic(uint64_t) receivers;
    void *handle;
    _Atomic(uint32_t) receive_misses;
    uint32_t parallel_receive_probes;
};
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2 && ATOMIC_LONG_LOCK_FREE == 2,
               "channel references require lock-free counters");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "channel probes require lock-free counters");
_Static_assert(sizeof(struct channel_control) == 40, "channel layout changed");
_Static_assert(offsetof(struct channel_control, handle) == 24 &&
               offsetof(struct channel_control, parallel_receive_probes) == 36 &&
               _Alignof(struct channel_control) >= 8,
               "channel fields must match managed loads");

/* The host sets this before it admits any tasks. */
static bool parallel_probes;

enum {
    PROBE_WARM_MISSES = 4,
    PROBE_SAMPLE_INTERVAL = 8,
};

void cavo_rt_channel_set_processors(uint32_t processors)
{
    /* In a small portable pool a two-task exchange can yield to its peer
     * without searching idle processors. Long probes target larger pools. */
    parallel_probes = processors > 2;
}

void *cavo_rt_channel_control(void *handle, uint64_t capacity)
{
    struct channel_control *c = cavo_rt_allocate(1, sizeof *c, _Alignof(struct channel_control));
    if (c == NULL) return NULL;
    atomic_init(&c->refs, 2);
    atomic_init(&c->senders, 1);
    atomic_init(&c->receivers, 1);
    c->handle = handle;
    // The first receive on a new channel may be its only receive.
    atomic_init(&c->receive_misses, PROBE_SAMPLE_INTERVAL - 1);
    c->parallel_receive_probes = parallel_probes && capacity == 1;
    return c;
}

uint32_t cavo_rt_channel_probe_receive(void *pointer)
{
    struct channel_control *c = pointer;
    if (!c->parallel_receive_probes ||
        atomic_load_explicit(&c->senders, memory_order_relaxed) != 1 ||
        atomic_load_explicit(&c->receivers, memory_order_relaxed) != 1) return 0;

    /* Try early in a burst. After repeated misses, sample occasionally so
     * a receiver can recognize new traffic without spinning on every wait. */
    uint32_t misses = atomic_fetch_add_explicit(&c->receive_misses, 1,
                                                memory_order_relaxed);
    return misses < PROBE_WARM_MISSES || misses % PROBE_SAMPLE_INTERVAL == 0;
}

void cavo_rt_channel_probe_ready(void *pointer)
{
    struct channel_control *c = pointer;
    atomic_store_explicit(&c->receive_misses, 0, memory_order_relaxed);
}

static uint32_t acquire(_Atomic(uint64_t) *counter)
{
    uint64_t n = atomic_load_explicit(counter, memory_order_relaxed);
    if (n == 0 || n >= INT64_MAX) cavo_rt_abort();
    return atomic_compare_exchange_strong_explicit(counter, &n, n + 1,
                   memory_order_relaxed, memory_order_relaxed) ? 1 : 2;
}

/* One bounded CAS attempt. The managed caller retries and polls. The source
 * endpoint pins a total ref while a failed role acquisition rolls back. */
uint32_t cavo_rt_channel_clone_try(void *pointer, uint32_t receiver)
{
    struct channel_control *c = pointer;
    if (acquire(&c->refs) != 1) return 2;
    uint32_t status = acquire(receiver ? &c->receivers : &c->senders);
    if (status != 1) atomic_fetch_sub_explicit(&c->refs, 1, memory_order_relaxed);
    return status;
}

static uint32_t release(_Atomic(uint64_t) *counter)
{
    uint64_t n = atomic_fetch_sub_explicit(counter, 1, memory_order_release);
    if (n == 0) cavo_rt_abort();
    if (n != 1) return 0;
    atomic_thread_fence(memory_order_acquire);
    return 1;
}

uint32_t cavo_rt_channel_close_role(void *pointer, uint32_t receiver)
{
    struct channel_control *c = pointer;
    return release(receiver ? &c->receivers : &c->senders);
}

uint32_t cavo_rt_channel_release(void *pointer)
{
    return release(&((struct channel_control *)pointer)->refs);
}

/* Classify the explicit per-operation code, never portable-task TLS errno. */
uint32_t cavo_rt_channel_closed(uint32_t code)
{
    return code == EPIPE;
}

/* Coordination waiters observing the same address share a one-shot LLAM
 * channel. Closing it wakes the group and also covers wake-before-receive.
 * The waiter registers and rechecks under the same lock used to detach it.
 * A borrowed Atomic pins the key throughout both kinds of operations. */
struct wait_group {
    const _Atomic(uint64_t) *state;
    void *channel;
    size_t refs;
    struct wait_group *next;
    bool attached;
};

#if defined(_WIN32)
static SRWLOCK wait_lock = SRWLOCK_INIT;
static void lock_waits(void) { AcquireSRWLockExclusive(&wait_lock); }
static void unlock_waits(void) { ReleaseSRWLockExclusive(&wait_lock); }
#else
static pthread_mutex_t wait_lock = PTHREAD_MUTEX_INITIALIZER;
static void lock_waits(void) { if (pthread_mutex_lock(&wait_lock) != 0) cavo_rt_abort(); }
static void unlock_waits(void) { if (pthread_mutex_unlock(&wait_lock) != 0) cavo_rt_abort(); }
#endif

struct wait_bucket {
    _Atomic bool waiting;
    struct wait_group *groups;
};

static struct wait_bucket wait_buckets[64];

static struct wait_bucket *wait_bucket(const void *state)
{
    size_t index = ((uintptr_t)state >> 3) % (sizeof wait_buckets / sizeof wait_buckets[0]);
    return &wait_buckets[index];
}

static struct wait_group **find_wait_group(struct wait_bucket *bucket, const _Atomic(uint64_t) *state)
{
    struct wait_group **link = &bucket->groups;
    while (*link != NULL && (*link)->state != state) link = &(*link)->next;
    return link;
}

static void clear_wait_hint(struct wait_bucket *bucket)
{
    if (bucket->groups == NULL) atomic_store_explicit(&bucket->waiting, false, memory_order_relaxed);
}

/* Return 1 to request a candidate channel. Every attachment rechecks the
 * state under the lock. An installed group takes the candidate; otherwise
 * the caller retains it and can destroy it. */
uint32_t cavo_rt_channel_wait_register(const _Atomic(uint64_t) *state, uint64_t observed,
                                       void *candidate, void **ticket, void **channel)
{
    *ticket = NULL;
    *channel = NULL;
    if (atomic_load_explicit(state, memory_order_acquire) != observed) return 0;
    struct wait_bucket *bucket = wait_bucket(state);
    // A stale hint here can only request an extra candidate. The second
    // attempt will still share an installed group or see a changed state.
    if (candidate == NULL && !atomic_load_explicit(&bucket->waiting, memory_order_relaxed)) return 1;

    struct wait_group *new_group = candidate == NULL ? NULL : malloc(sizeof *new_group);
    uint32_t needs_channel = 0;
    lock_waits();
    // The full fences pair with detach. Either a waiter observes the state
    // change here or the notifier observes the hint before skipping the lock.
    atomic_store_explicit(&bucket->waiting, true, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    if (atomic_load_explicit(state, memory_order_acquire) == observed) {
        struct wait_group **link = find_wait_group(bucket, state);
        if (*link == NULL && candidate != NULL) {
            if (new_group == NULL) cavo_rt_abort();
            *new_group = (struct wait_group){.state = state, .channel = candidate, .attached = true};
            *link = new_group;
            new_group = NULL;
        }
        struct wait_group *group = *link;
        if (group != NULL) {
            ++group->refs;
            *ticket = group;
            *channel = group->channel;
        } else {
            needs_channel = 1;
        }
    }
    clear_wait_hint(bucket);
    unlock_waits();
    if (new_group != NULL) free(new_group);
    return needs_channel;
}

void *cavo_rt_channel_wait_detach(const void *state, void **channel)
{
    struct wait_bucket *bucket = wait_bucket(state);
    atomic_thread_fence(memory_order_seq_cst);
    if (!atomic_load_explicit(&bucket->waiting, memory_order_relaxed)) return NULL;
    lock_waits();
    struct wait_group **link = find_wait_group(bucket, state);
    struct wait_group *group = *link;
    if (group != NULL) {
        *link = group->next;
        group->attached = false;
        ++group->refs;
        *channel = group->channel;
    }
    clear_wait_hint(bucket);
    unlock_waits();
    return group;
}

/* Receive acknowledges cancellation before release. The detached group is
 * also pinned until close finishes; either side can retire the last ref. */
void *cavo_rt_channel_wait_release(void *ticket)
{
    struct wait_group *group = ticket;
    lock_waits();
    if (--group->refs != 0) {
        unlock_waits();
        return NULL;
    }
    if (group->attached) {
        struct wait_bucket *bucket = wait_bucket(group->state);
        *find_wait_group(bucket, group->state) = group->next;
        clear_wait_hint(bucket);
    }
    void *channel = group->channel;
    unlock_waits();
    free(group);
    return channel;
}
