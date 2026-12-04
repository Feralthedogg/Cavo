#include <stdint.h>
#include <stddef.h>
#include <stdatomic.h>
#include <limits.h>

extern void *cavo_rt_allocate(uint64_t count, uint64_t size, uint64_t alignment);
extern void cavo_rt_free(void *pointer);
extern _Noreturn void cavo_rt_abort(void);

/* A strong count owns the initialized payload. The implicit weak count is held
 * until the last strong owner's payload destructor has completed, including
 * while strong is already zero. These leaves run in the native guard. */
struct shared_control {
    _Atomic(uint64_t) strong;
    _Atomic(uint64_t) weak;
    uint64_t payload_offset;
};

_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2 && ATOMIC_LONG_LOCK_FREE == 2,
               "shared counters require lock-free 64-bit atomics");
_Static_assert(sizeof(struct shared_control) == 24,
               "shared control layout changed");

void *cavo_rt_shared_allocate(uint64_t size, uint64_t alignment)
{
    if (alignment == 0 || (alignment & (alignment - 1)) != 0) return NULL;
    if (alignment < _Alignof(struct shared_control)) alignment = _Alignof(struct shared_control);
    uint64_t header = sizeof(struct shared_control);
    if (alignment > INT64_MAX || header > INT64_MAX - (alignment - 1)) return NULL;
    uint64_t offset = (header + alignment - 1) & ~(alignment - 1);
    if (size > INT64_MAX - offset) return NULL;
    struct shared_control *control = cavo_rt_allocate(1, offset + size, alignment);
    if (control == NULL) return NULL;
    atomic_init(&control->strong, 1);
    atomic_init(&control->weak, 1);
    control->payload_offset = offset;
    return control;
}

void *cavo_rt_shared_payload(void *pointer)
{
    struct shared_control *control = pointer;
    return (unsigned char *)control + control->payload_offset;
}

/* Never allow even a transient wrap: another task could otherwise observe a
 * false zero before a subsequent overflow trap. Zero strong is terminal. */
/* Status: 0 dead, 1 acquired, 2 contention. The managed caller owns retry
 * control, so no unbounded software loop is hidden inside a native guard. */
static uint32_t increment(_Atomic(uint64_t) *counter, memory_order success)
{
    uint64_t observed = atomic_load_explicit(counter, memory_order_relaxed);
    if (observed == 0) return 0;
    if (observed >= INT64_MAX) cavo_rt_abort();
    return atomic_compare_exchange_strong_explicit(counter, &observed, observed + 1,
                                                   success, memory_order_relaxed) ? 1 : 2;
}

uint32_t cavo_rt_shared_clone_try(void *pointer)
{
    struct shared_control *control = pointer;
    return increment(&control->strong, memory_order_relaxed);
}

uint32_t cavo_rt_weak_clone_try(void *pointer)
{
    struct shared_control *control = pointer;
    return increment(&control->weak, memory_order_relaxed);
}

uint32_t cavo_rt_weak_upgrade_try(void *pointer)
{
    struct shared_control *control = pointer;
    return increment(&control->strong, memory_order_acquire);
}

/* On one, the caller must drop T before releasing the implicit weak. No other
 * strong owner can appear after this transition; weak upgrades now fail. */
uint32_t cavo_rt_shared_release(void *pointer)
{
    struct shared_control *control = pointer;
    uint64_t previous = atomic_fetch_sub_explicit(&control->strong, 1, memory_order_release);
    if (previous == 0) cavo_rt_abort();
    if (previous != 1) return 0;
    atomic_thread_fence(memory_order_acquire);
    return 1;
}

void cavo_rt_weak_release(void *pointer)
{
    struct shared_control *control = pointer;
    uint64_t previous = atomic_fetch_sub_explicit(&control->weak, 1, memory_order_release);
    if (previous == 0) cavo_rt_abort();
    if (previous != 1) return;
    atomic_thread_fence(memory_order_acquire);
    cavo_rt_free(control);
}
