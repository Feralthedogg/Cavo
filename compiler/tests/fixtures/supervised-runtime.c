#include "../../runtime/supervised.h"
#include <assert.h>
#include <stdlib.h>
#include <pthread.h>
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
_Noreturn void cavo_rt_abort(void){abort();}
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
        cavo_rt_supervised_drain_done(c,1);
        /* Release handle first, then observation: observation must claim reclaim. */
        assert(cavo_rt_supervised_handle_release(c)==NULL);
        assert(cavo_rt_supervised_obs_release(r)==c);
        free(r);
        free(c);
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
    while(list!=NULL){cavo_supervisor *next=list->next;free(list);list=next;sealed_count++;}
    assert(sealed_count==1024);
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
    assert(count==2000);free(c);
    test_reclaim_and_cap();
    return 0;
}
