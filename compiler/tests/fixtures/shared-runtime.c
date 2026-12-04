#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <assert.h>
#include <pthread.h>

extern void *cavo_rt_shared_allocate(uint64_t, uint64_t);
extern void *cavo_rt_shared_payload(void *);
extern uint32_t cavo_rt_shared_clone_try(void *);
extern uint32_t cavo_rt_weak_clone_try(void *);
extern uint32_t cavo_rt_weak_upgrade_try(void *);
extern uint32_t cavo_rt_shared_release(void *);
extern void cavo_rt_weak_release(void *);

static _Atomic(uint64_t) allocations, frees, drops;
static int fail_next;

void *cavo_rt_allocate(uint64_t count, uint64_t size, uint64_t alignment)
{
    assert(count == 1);
    if (fail_next) { fail_next = 0; return NULL; }
    void *pointer = NULL;
    if (posix_memalign(&pointer, (size_t)alignment, (size_t)size) != 0) return NULL;
    atomic_fetch_add(&allocations, 1);
    return pointer;
}

void cavo_rt_free(void *pointer)
{
    atomic_fetch_add(&frees, 1);
    free(pointer);
}

_Noreturn void cavo_rt_abort(void) { abort(); }

/* Test-only retry drivers. Production Cavo lowering must keep these loops in
 * managed code, with its own effect/cancellation and result-publication rules. */
static void cavo_rt_shared_clone(void *pointer)
{
    uint32_t result;
    do { result = cavo_rt_shared_clone_try(pointer); } while (result == 2);
    assert(result == 1);
}

static void cavo_rt_weak_clone(void *pointer)
{
    uint32_t result;
    do { result = cavo_rt_weak_clone_try(pointer); } while (result == 2);
    assert(result == 1);
}

static void *cavo_rt_weak_upgrade(void *pointer)
{
    uint32_t result;
    do { result = cavo_rt_weak_upgrade_try(pointer); } while (result == 2);
    assert(result <= 1);
    return result == 1 ? pointer : NULL;
}

static void release(void *pointer)
{
    if (!cavo_rt_shared_release(pointer)) return;
    assert(*(uint64_t *)cavo_rt_shared_payload(pointer) == 42);
    atomic_fetch_add(&drops, 1);
    cavo_rt_weak_release(pointer);
}

static void *clones(void *pointer)
{
    for (unsigned i = 0; i < 10000; ++i) {
        cavo_rt_shared_clone(pointer);
        void *upgraded = cavo_rt_weak_upgrade(pointer);
        assert(upgraded == pointer);
        release(upgraded);
        release(pointer);
        cavo_rt_weak_clone(pointer);
        cavo_rt_weak_release(pointer);
    }
    release(pointer);
    return NULL;
}

static void count_and_lifetime(void)
{
    void *pointer = cavo_rt_shared_allocate(sizeof(uint64_t), 64);
    assert(pointer != NULL);
    assert((uintptr_t)cavo_rt_shared_payload(pointer) % 64 == 0);
    *(uint64_t *)cavo_rt_shared_payload(pointer) = 42;
    cavo_rt_weak_clone(pointer);
    pthread_t workers[4];
    for (size_t i = 0; i < 4; ++i) {
        cavo_rt_shared_clone(pointer);
        assert(pthread_create(&workers[i], NULL, clones, pointer) == 0);
    }
    for (size_t i = 0; i < 4; ++i) assert(pthread_join(workers[i], NULL) == 0);
    assert(atomic_load(&drops) == 0);
    release(pointer);
    assert(atomic_load(&drops) == 1 && atomic_load(&frees) == 0);
    assert(cavo_rt_weak_upgrade(pointer) == NULL);
    cavo_rt_weak_release(pointer);
    assert(atomic_load(&frees) == 1);
}

static void boundaries(void)
{
    fail_next = 1;
    assert(cavo_rt_shared_allocate(8, 8) == NULL);
    assert(cavo_rt_shared_allocate(UINT64_MAX, 8) == NULL);
    assert(cavo_rt_shared_allocate(8, 3) == NULL);
    void *zero = cavo_rt_shared_allocate(0, 1);
    assert(zero != NULL && cavo_rt_shared_release(zero) == 1);
    cavo_rt_weak_release(zero);
    assert(atomic_load(&allocations) == atomic_load(&frees));
}

static _Atomic(uint32_t) go;

static void *upgrade_race(void *pointer)
{
    while (!atomic_load_explicit(&go, memory_order_acquire)) {}
    for (unsigned i = 0; i < 1000; ++i) {
        void *upgraded = cavo_rt_weak_upgrade(pointer);
        if (upgraded != NULL) {
            assert(*(uint64_t *)cavo_rt_shared_payload(upgraded) == 42);
            release(upgraded);
        }
    }
    cavo_rt_weak_release(pointer);
    return NULL;
}

static void final_strong_race(void)
{
    for (unsigned run = 0; run < 20; ++run) {
        uint64_t before = atomic_load(&drops);
        void *pointer = cavo_rt_shared_allocate(sizeof(uint64_t), 8);
        assert(pointer != NULL);
        *(uint64_t *)cavo_rt_shared_payload(pointer) = 42;
        atomic_store(&go, 0);
        cavo_rt_weak_clone(pointer);
        pthread_t workers[4];
        for (size_t i = 0; i < 4; ++i) {
            cavo_rt_weak_clone(pointer);
            assert(pthread_create(&workers[i], NULL, upgrade_race, pointer) == 0);
        }
        atomic_store_explicit(&go, 1, memory_order_release);
        release(pointer);
        for (size_t i = 0; i < 4; ++i) assert(pthread_join(workers[i], NULL) == 0);
        assert(atomic_load(&drops) == before + 1);
        assert(cavo_rt_weak_upgrade(pointer) == NULL);
        cavo_rt_weak_release(pointer);
    }
    assert(atomic_load(&allocations) == atomic_load(&frees));
}

int main(void)
{
    count_and_lifetime();
    boundaries();
    final_strong_race();
    return 0;
}
