#include <stdint.h>
#include <stddef.h>
#include <stdatomic.h>
#include <limits.h>

extern void *cavo_rt_allocate(uint64_t,uint64_t,uint64_t);
extern _Noreturn void cavo_rt_abort(void);

struct local_node {
    struct local_node *next;
    uint64_t key;
    uint32_t glue;
    uint32_t reserved;
    void *value;
};
/* Internal Cavo context ABI v2. A context has exactly one executing logical
 * task. Its list is never shared with another task, even after worker migration.
 * Deadline/domain are reserved here; no OS TLS or native destructor is used. */
struct task_context {
    _Atomic(uint32_t) cancelled;
    uint32_t local_count;
    struct local_node *locals;
    uint64_t deadline;
    void *executor;
};
_Static_assert(sizeof(struct task_context)==32 && offsetof(struct task_context,locals)==8,
               "task context ABI changed");
_Static_assert(sizeof(struct local_node)==32,"local node ABI changed");
_Static_assert(ATOMIC_LLONG_LOCK_FREE==2 && ATOMIC_LONG_LOCK_FREE==2,"keys require lock-free counters");
static _Atomic(uint64_t) next_key=1;

uint32_t cavo_rt_local_key_try(uint64_t *output)
{
    uint64_t key=atomic_load_explicit(&next_key,memory_order_relaxed);
    if (key>=INT64_MAX) cavo_rt_abort();
    if (!atomic_compare_exchange_strong_explicit(&next_key,&key,key+1,
                    memory_order_relaxed,memory_order_relaxed)) return 2;
    *output=key;
    return 1;
}

static struct local_node **find_slot(struct task_context *context,uint64_t key)
{
    if (key==0) cavo_rt_abort();
    struct local_node **slot=&context->locals;
    for (unsigned n=0;*slot!=NULL;n++) {
        if (n>=128) cavo_rt_abort();
        if ((*slot)->key==key) break;
        slot=&(*slot)->next;
    }
    return slot;
}
void *cavo_rt_local_find(void *pointer,uint64_t key)
{
    if (pointer==NULL) return NULL;
    return *find_slot(pointer,key);
}
void *cavo_rt_local_make(void *pointer,uint64_t key,uint64_t size,uint64_t alignment,uint32_t glue)
{
    if (pointer==NULL) return NULL;
    struct task_context *context=pointer;
    if (context->local_count>=128 && *find_slot(context,key)==NULL) return NULL;
    if (alignment==0 || (alignment&(alignment-1))!=0) return NULL;
    if (alignment<_Alignof(struct local_node)) alignment=_Alignof(struct local_node);
    uint64_t header=sizeof(struct local_node);
    if (alignment>INT64_MAX || header>INT64_MAX-(alignment-1)) return NULL;
    uint64_t offset=(header+alignment-1)&~(alignment-1);
    if (size==0) size=1;
    if (size>INT64_MAX-offset) return NULL;
    struct local_node *node=cavo_rt_allocate(1,offset+size,alignment);
    if (node==NULL) return NULL;
    node->next=NULL;node->key=key;node->glue=glue;node->reserved=0;
    node->value=(unsigned char *)node+offset;
    return node;
}
void *cavo_rt_local_replace(void *pointer,void *value)
{
    struct task_context *context=pointer;
    struct local_node *node=value;
    struct local_node **slot=find_slot(context,node->key);
    struct local_node *old=*slot;
    if (old!=NULL) {node->next=old->next;old->next=NULL;}
    else {if (context->local_count>=128) cavo_rt_abort();context->local_count++;}
    *slot=node;
    return old;
}
void *cavo_rt_local_take(void *pointer,uint64_t key)
{
    if (pointer==NULL) return NULL;
    struct task_context *context=pointer;
    struct local_node **slot=find_slot(context,key);
    struct local_node *node=*slot;
    if (node!=NULL) {
        if (context->local_count==0) cavo_rt_abort();
        *slot=node->next;node->next=NULL;context->local_count--;
    }
    return node;
}
void *cavo_rt_local_pop(void *pointer)
{
    if (pointer==NULL) return NULL;
    struct task_context *context=pointer;
    struct local_node *node=context->locals;
    if (node==NULL) {if (context->local_count!=0) cavo_rt_abort();return NULL;}
    return cavo_rt_local_take(context,node->key);
}
void *cavo_rt_local_value(void *pointer) {return ((struct local_node *)pointer)->value;}
uint32_t cavo_rt_local_glue(void *pointer) {return ((struct local_node *)pointer)->glue;}
