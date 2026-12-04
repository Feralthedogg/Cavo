#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <pthread.h>
#include <assert.h>

struct local_node;
struct task_context {
    _Atomic(uint32_t) cancelled;
    uint32_t local_count;
    struct local_node *locals;
    uint64_t deadline;
    void *executor;
};
extern uint32_t cavo_rt_local_key_try(uint64_t *);
extern void *cavo_rt_local_make(void *,uint64_t,uint64_t,uint64_t,uint32_t);
extern void *cavo_rt_local_replace(void *,void *);
extern void *cavo_rt_local_find(void *,uint64_t);
extern void *cavo_rt_local_take(void *,uint64_t);
extern void *cavo_rt_local_pop(void *);
extern void *cavo_rt_local_value(void *);
extern uint32_t cavo_rt_local_glue(void *);
static unsigned allocations;
static unsigned releases;
void *cavo_rt_allocate(uint64_t count,uint64_t size,uint64_t alignment)
{
    assert(count==1);
    void *pointer=NULL;
    if (posix_memalign(&pointer,(size_t)alignment,(size_t)size)!=0) return NULL;
    allocations++;
    return pointer;
}
void cavo_rt_free(void *pointer) {free(pointer);releases++;}
_Noreturn void cavo_rt_abort(void) {abort();}

static uint64_t keys[4000];
static void *new_keys(void *argument)
{
    uintptr_t index=(uintptr_t)argument;
    for (unsigned i=0;i<1000;i++) {
        while (cavo_rt_local_key_try(&keys[index*1000+i])!=1) {}
    }
    return NULL;
}
static int compare_key(const void *a,const void *b)
{
    uint64_t left=*(const uint64_t *)a,right=*(const uint64_t *)b;
    return (left>right)-(left<right);
}
static void check_keys(void)
{
    pthread_t workers[4];
    for (uintptr_t i=0;i<4;i++) assert(pthread_create(&workers[i],NULL,new_keys,(void *)i)==0);
    for (unsigned i=0;i<4;i++) assert(pthread_join(workers[i],NULL)==0);
    qsort(keys,4000,sizeof(uint64_t),compare_key);
    const uint64_t *sorted=keys;
    assert(sorted[0]!=0);
    for (unsigned i=1;i<4000;i++) assert(sorted[i]>sorted[i-1]);
}
static void check_storage(void)
{
    struct task_context first={0},second={0};
    for (unsigned i=0;i<128;i++) {
        void *node=cavo_rt_local_make(&first,keys[i],0,64,i);
        assert(node && (uintptr_t)cavo_rt_local_value(node)%64==0);
        assert(cavo_rt_local_glue(node)==i);
        assert(cavo_rt_local_replace(&first,node)==NULL);
        assert(cavo_rt_local_find(&second,keys[i])==NULL);
    }
    assert(cavo_rt_local_make(&first,keys[1000],8,8,0)==NULL);
    void *replacement=cavo_rt_local_make(&first,keys[0],8,8,2);
    assert(replacement);
    void *previous=cavo_rt_local_replace(&first,replacement);
    assert(previous);
    cavo_rt_free(previous);
    void *taken=cavo_rt_local_take(&first,keys[0]);
    assert(taken==replacement && cavo_rt_local_take(&first,keys[0])==NULL);
    cavo_rt_free(taken);
    void *node;
    while ((node=cavo_rt_local_pop(&first))!=NULL) cavo_rt_free(node);
    assert(first.local_count==0 && allocations==releases);
}
int main(void) {check_keys();check_storage();return 0;}
