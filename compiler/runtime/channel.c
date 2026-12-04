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
};
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2 && ATOMIC_LONG_LOCK_FREE == 2,
               "channel references require lock-free counters");
_Static_assert(sizeof(struct channel_control) == 32, "channel layout changed");

void *cavo_rt_channel_control(void *handle)
{
    struct channel_control *c = cavo_rt_allocate(1, sizeof *c, _Alignof(struct channel_control));
    if (c == NULL) return NULL;
    atomic_init(&c->refs, 2);
    atomic_init(&c->senders, 1);
    atomic_init(&c->receivers, 1);
    c->handle = handle;
    return c;
}

void *cavo_rt_channel_handle(void *pointer)
{
    return ((struct channel_control *)pointer)->handle;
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

void *cavo_rt_channel_wait_attach(const void *state, uint64_t observed, void *candidate, void **channel)
{
    *channel = NULL;
    struct wait_group *new_group = candidate == NULL ? NULL : malloc(sizeof *new_group);
    struct wait_group *group = NULL;
    struct wait_bucket *bucket = wait_bucket(state);
    lock_waits();
    // The full fences pair with detach. Either a waiter observes the state
    // change here or the notifier observes the hint before skipping the lock.
    atomic_store_explicit(&bucket->waiting, true, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    if (atomic_load_explicit((const _Atomic(uint64_t) *)state, memory_order_acquire) == observed) {
        struct wait_group **link = find_wait_group(bucket, state);
        group = *link;
        if (group == NULL) {
            if (new_group == NULL) cavo_rt_abort();
            group = new_group;
            *group = (struct wait_group){.state = state, .channel = candidate, .attached = true};
            *link = group;
            new_group = NULL;
        }
        ++group->refs;
        *channel = group->channel;
    }
    clear_wait_hint(bucket);
    unlock_waits();
    free(new_group);
    return group;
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
