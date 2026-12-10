#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <string.h>
#include <pthread.h>

extern void *cavo_rt_channel_control(void *, uint64_t);
extern uint32_t cavo_rt_channel_clone_try(void *,uint32_t);
extern uint32_t cavo_rt_channel_close_role(void *,uint32_t);
extern uint32_t cavo_rt_channel_release(void *);
extern void cavo_rt_channel_set_processors(uint32_t);
extern uint32_t cavo_rt_channel_probe_receive(void *);
extern void cavo_rt_channel_probe_ready(void *);
extern uint32_t cavo_rt_channel_wait_register(const _Atomic(uint64_t) *, uint64_t,
                                              void *, void **, void **);
extern void *cavo_rt_channel_wait_detach(const void *, void **);
extern void *cavo_rt_channel_wait_release(void *);

static _Atomic(unsigned) allocations;
static _Atomic(unsigned) releases;
void *cavo_rt_allocate(uint64_t count,uint64_t size,uint64_t alignment)
{
    (void)alignment;
    assert(count == 1 && size == 40);
    void *value = malloc((size_t)size);
    if (value) atomic_fetch_add(&allocations,1);
    return value;
}
void cavo_rt_free(void *p) { free(p); atomic_fetch_add(&releases,1); }
_Noreturn void cavo_rt_abort(void) { abort(); }

static void *clone_release(void *control)
{
    for (unsigned n=0;n<10000;n++) {
        while (cavo_rt_channel_clone_try(control,n&1) != 1) {}
        assert(cavo_rt_channel_close_role(control,n&1) == 0);
        assert(cavo_rt_channel_release(control) == 0);
    }
    return NULL;
}

static void check_receive_probes(void *control)
{
    assert(!cavo_rt_channel_probe_receive(control));
    assert(cavo_rt_channel_probe_receive(control));
    cavo_rt_channel_probe_ready(control);
    for (unsigned i = 0; i < 4; ++i) assert(cavo_rt_channel_probe_receive(control));
    for (unsigned i = 0; i < 4; ++i) assert(!cavo_rt_channel_probe_receive(control));
    assert(cavo_rt_channel_probe_receive(control));
    cavo_rt_channel_probe_ready(control);
    assert(cavo_rt_channel_probe_receive(control));

    assert(cavo_rt_channel_clone_try(control, 0) == 1);
    assert(!cavo_rt_channel_probe_receive(control));
    assert(cavo_rt_channel_close_role(control, 0) == 0);
    assert(cavo_rt_channel_release(control) == 0);
}

static void check_probe_eligibility(void *handle)
{
    cavo_rt_channel_set_processors(2);
    void *small_pool = cavo_rt_channel_control(handle, 1);
    assert(small_pool && !cavo_rt_channel_probe_receive(small_pool));
    cavo_rt_free(small_pool);

    cavo_rt_channel_set_processors(3);
    void *buffered = cavo_rt_channel_control(handle, 2);
    assert(buffered && !cavo_rt_channel_probe_receive(buffered));
    cavo_rt_free(buffered);
}

static void check_wait_rechecks_state(void)
{
    _Atomic(uint64_t) state = 1;
    int candidate;
    void *ticket = &candidate;
    void *channel = &candidate;
    assert(cavo_rt_channel_wait_register(&state, 0, NULL, &ticket, &channel) == 0);
    assert(ticket == NULL && channel == NULL);
    assert(cavo_rt_channel_wait_register(&state, 1, NULL, &ticket, &channel) == 1);
    assert(ticket == NULL && channel == NULL);

    atomic_store_explicit(&state, 2, memory_order_release);
    assert(cavo_rt_channel_wait_detach(&state, &channel) == NULL);
    assert(cavo_rt_channel_wait_register(&state, 1, &candidate, &ticket, &channel) == 0);
    assert(ticket == NULL && channel == NULL);
    assert(cavo_rt_channel_wait_detach(&state, &channel) == NULL);
}

static void check_wait_shares_channel(void)
{
    _Atomic(uint64_t) state = 1;
    int candidate, unused;
    void *owner, *joined, *channel;
    assert(cavo_rt_channel_wait_register(&state, 1, &candidate, &owner, &channel) == 0);
    assert(owner != NULL && channel == &candidate);
    assert(cavo_rt_channel_wait_register(&state, 1, NULL, &joined, &channel) == 0);
    assert(joined == owner && channel == &candidate);
    assert(cavo_rt_channel_wait_release(joined) == NULL);
    assert(cavo_rt_channel_wait_register(&state, 1, &unused, &joined, &channel) == 0);
    assert(joined == owner && channel == &candidate);

    atomic_store_explicit(&state, 2, memory_order_release);
    void *notify = cavo_rt_channel_wait_detach(&state, &channel);
    assert(notify == owner && channel == &candidate);
    assert(cavo_rt_channel_wait_release(owner) == NULL);
    assert(cavo_rt_channel_wait_release(notify) == NULL);
    assert(cavo_rt_channel_wait_release(joined) == &candidate);
    assert(cavo_rt_channel_wait_detach(&state, &channel) == NULL);
}

int main(void)
{
    int handle=42;
    check_probe_eligibility(&handle);
    check_wait_rechecks_state();
    check_wait_shares_channel();
    void *control=cavo_rt_channel_control(&handle, 1);
    assert(control);
    void *stored_handle;
    memcpy(&stored_handle, (const unsigned char *)control + 24, sizeof stored_handle);
    assert(stored_handle == &handle);
    check_receive_probes(control);
    pthread_t workers[4];
    for (unsigned i=0;i<4;i++) assert(pthread_create(&workers[i],NULL,clone_release,control)==0);
    for (unsigned i=0;i<4;i++) assert(pthread_join(workers[i],NULL)==0);
    assert(cavo_rt_channel_close_role(control,0)==1);
    assert(cavo_rt_channel_release(control)==0);
    assert(cavo_rt_channel_close_role(control,1)==1);
    assert(cavo_rt_channel_release(control)==1);
    cavo_rt_free(control);
    assert(atomic_load(&allocations)==3 && atomic_load(&releases)==3);
    return 0;
}
