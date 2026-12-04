#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <pthread.h>

extern void *cavo_rt_channel_control(void *);
extern void *cavo_rt_channel_handle(void *);
extern uint32_t cavo_rt_channel_clone_try(void *,uint32_t);
extern uint32_t cavo_rt_channel_close_role(void *,uint32_t);
extern uint32_t cavo_rt_channel_release(void *);

static _Atomic(unsigned) allocations;
static _Atomic(unsigned) releases;
void *cavo_rt_allocate(uint64_t count,uint64_t size,uint64_t alignment)
{
    (void)alignment;
    assert(count == 1 && size == 32);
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
int main(void)
{
    int handle=42;
    void *control=cavo_rt_channel_control(&handle);
    assert(control && cavo_rt_channel_handle(control)==&handle);
    pthread_t workers[4];
    for (unsigned i=0;i<4;i++) assert(pthread_create(&workers[i],NULL,clone_release,control)==0);
    for (unsigned i=0;i<4;i++) assert(pthread_join(workers[i],NULL)==0);
    assert(cavo_rt_channel_close_role(control,0)==1);
    assert(cavo_rt_channel_release(control)==0);
    assert(cavo_rt_channel_close_role(control,1)==1);
    assert(cavo_rt_channel_release(control)==1);
    cavo_rt_free(control);
    assert(atomic_load(&allocations)==1 && atomic_load(&releases)==1);
    return 0;
}
