#include "../../runtime/cavo.h"
#include "../../runtime/supervised.h"
#include <assert.h>
#include <stddef.h>
#include <stdlib.h>
#include <pthread.h>
#include <sched.h>
extern void cavo_rt_supervised_begin(void);
extern void *cavo_rt_supervised_create(void *,void *);
extern void *cavo_rt_supervised_seal(void);
extern int32_t cavo_rt_supervised_enter(cavo_supervisor *);
extern void cavo_rt_supervised_leave(cavo_supervisor *,void *);
extern void cavo_rt_supervised_close(cavo_supervisor *,uint32_t);
extern int32_t cavo_rt_supervised_idle(cavo_supervisor *);
extern int32_t cavo_rt_supervised_drain_claim(cavo_supervisor *);
extern void cavo_rt_supervised_drain_done(cavo_supervisor *,uint32_t);
extern void *cavo_rt_supervised_handle_release(cavo_supervisor *);
extern void *cavo_rt_supervised_obs_release(void *);
struct record{
    struct record *next;
    unsigned char pad[72];
    void *domain;
};
_Static_assert(offsetof(struct record, domain) == 80, "test record domain offset");
static void *publish(void *arg)
{
    cavo_supervisor *c=arg;
    for(unsigned i=0;i<500;i++){
        int32_t status;
        do{status=cavo_rt_supervised_enter(c);}while(status==2);
        assert(status==1);
        struct record *r=calloc(1,sizeof *r);assert(r!=NULL);
        r->domain=(void *)&c->cancelled;
        cavo_rt_supervised_leave(c,r);
    }
    return NULL;
}
static void test_reclaim_and_cap(void)
{
    cavo_rt_supervised_begin();
    /* 1500 sequential drained+released controls must reclaim slots beyond MAX_CONTROLS=1024. */
    for(unsigned i=0;i<1500;i++){
        cavo_supervisor *c=cavo_rt_supervised_create((void *)1,NULL);
        assert(c!=NULL);
        assert(cavo_rt_supervised_enter(c)==1);
        struct record *r=calloc(1,sizeof *r);assert(r!=NULL);
        r->domain=(void *)&c->cancelled;
        cavo_rt_supervised_leave(c,r);
        cavo_rt_supervised_close(c,1);
        assert(cavo_rt_supervised_idle(c));
        assert(cavo_rt_supervised_drain_claim(c)==1);
        assert(cavo_rt_supervised_drain_claim(c)==0);
        cavo_rt_supervised_drain_done(c,0);
        assert(cavo_rt_supervised_drain_claim(c)==1);
        cavo_rt_supervised_drain_done(c,1);
        assert(cavo_rt_supervised_drain_claim(c)==2);
        /* Release handle first, then observation: observation must claim reclaim. */
        assert(cavo_rt_supervised_handle_release(c)==NULL);
        assert(cavo_rt_supervised_obs_release(r)==c);
        free(r);
        cavo_rt_free(c);
    }
    /* Concurrent live cap of 1024 must still hold. */
    cavo_supervisor *live[1024];
    for(unsigned i=0;i<1024;i++){
        live[i]=cavo_rt_supervised_create((void *)1,NULL);
        assert(live[i]!=NULL);
    }
    assert(cavo_rt_supervised_create((void *)1,NULL)==NULL);
    cavo_supervisor *list=cavo_rt_supervised_seal();
    unsigned sealed_count=0;
    while(list!=NULL){cavo_supervisor *next=list->next;cavo_rt_free(list);list=next;sealed_count++;}
    assert(sealed_count==1024);
}

struct create_race {
    _Atomic(unsigned int) ready;
    _Atomic(unsigned int) running;
};

struct creator {
    struct create_race *race;
    unsigned int published;
};

static void *create_while_sealing(void *arg)
{
    struct creator *worker = arg;
    assert(cavo_rt_supervised_create((void *)1, NULL) != NULL);
    worker->published = 1;
    atomic_fetch_add_explicit(&worker->race->ready, 1, memory_order_release);
    while (atomic_load_explicit(&worker->race->running, memory_order_acquire) == 0) {
        sched_yield();
    }
    for (unsigned int i = 0; i < 32; i++) {
        if (cavo_rt_supervised_create((void *)1, NULL) == NULL) break;
        worker->published++;
    }
    return NULL;
}

static void test_create_concurrent_with_seal(void)
{
    enum { WORKERS = 4 };
    for (unsigned int round = 0; round < 64; round++) {
        struct create_race race;
        atomic_init(&race.ready, 0);
        atomic_init(&race.running, 0);
        pthread_t threads[WORKERS];
        struct creator creators[WORKERS];
        cavo_rt_supervised_begin();
        for (unsigned int i = 0; i < WORKERS; i++) {
            creators[i] = (struct creator){ .race = &race, .published = 0 };
            assert(pthread_create(&threads[i], NULL, create_while_sealing, &creators[i]) == 0);
        }
        while (atomic_load_explicit(&race.ready, memory_order_acquire) < WORKERS) {
            sched_yield();
        }
        atomic_store_explicit(&race.running, 1, memory_order_release);
        cavo_supervisor *list = cavo_rt_supervised_seal();
        unsigned int published = 0;
        for (unsigned int i = 0; i < WORKERS; i++) {
            assert(pthread_join(threads[i], NULL) == 0);
            published += creators[i].published;
        }
        unsigned int sealed = 0;
        while (list != NULL) {
            cavo_supervisor *next = list->next;
            cavo_rt_free(list);
            list = next;
            sealed++;
        }
        assert(sealed == published);
        assert(cavo_rt_supervised_create((void *)1, NULL) == NULL);
    }
}

int main(void)
{
    cavo_rt_supervised_begin();
    cavo_supervisor *c=cavo_rt_supervised_create((void *)1,NULL);assert(c!=NULL);
    pthread_t workers[4];
    for(unsigned i=0;i<4;i++)assert(pthread_create(&workers[i],NULL,publish,c)==0);
    for(unsigned i=0;i<4;i++)assert(pthread_join(workers[i],NULL)==0);
    cavo_rt_supervised_close(c,1);assert(cavo_rt_supervised_idle(c));
    assert(cavo_rt_supervised_enter(c)==0&&atomic_load(&c->cancelled)==1);
    assert(cavo_rt_supervised_drain_claim(c)==1);
    assert(cavo_rt_supervised_drain_claim(c)==0);
    cavo_rt_supervised_drain_done(c,0);assert(cavo_rt_supervised_drain_claim(c)==1);
    cavo_rt_supervised_drain_done(c,1);assert(cavo_rt_supervised_drain_claim(c)==2);
    assert(cavo_rt_supervised_seal()==c);
    assert(cavo_rt_supervised_create((void *)1,NULL)==NULL);
    unsigned count=0;struct record *r=atomic_load(&c->records);
    while(r!=NULL){struct record *next=r->next;free(r);r=next;count++;}
    assert(count==2000);cavo_rt_free(c);
    test_reclaim_and_cap();
    test_create_concurrent_with_seal();
    return 0;
}
