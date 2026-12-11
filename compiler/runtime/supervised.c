#include "cavo.h"
#include "supervised.h"
#include <limits.h>
#include <stddef.h>
#include <string.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <sched.h>
#endif

#define CLOSED (UINT64_C(1) << 63)
#define DRAINED_BIT (UINT64_C(1) << 62)
#define HANDLE_DROPPED_BIT (UINT64_C(1) << 63)
#define OBS_COUNT_MASK (DRAINED_BIT - UINT64_C(1))
#define MAX_CONTROLS UINT64_C(1024)
#define MAX_RECORDS UINT64_C(4096)
#define RECORD_DOMAIN_OFFSET 80U
#define CONTEXT_DEADLINE_OFFSET 16U
#define CONTEXT_DOMAIN_OFFSET 24U

extern void *cavo_rt_allocate(uint64_t count, uint64_t size, uint64_t alignment);
extern void cavo_rt_free(void *pointer);

static _Atomic(cavo_supervisor *) registry[MAX_CONTROLS];
static _Atomic(uint32_t) sealed = 1;
static _Atomic(uint64_t) creating;
static _Atomic(uint64_t) cursor;

_Static_assert(sizeof(cavo_supervisor) == 72, "supervisor size ABI");
_Static_assert(offsetof(cavo_supervisor, next) == 0, "supervisor next offset");
_Static_assert(offsetof(cavo_supervisor, records) == 8, "supervisor records offset");
_Static_assert(offsetof(cavo_supervisor, group) == 16, "supervisor group offset");
_Static_assert(offsetof(cavo_supervisor, admissions) == 24, "supervisor admissions offset");
_Static_assert(offsetof(cavo_supervisor, slots) == 32, "supervisor slots offset");
_Static_assert(offsetof(cavo_supervisor, cancelled) == 40, "supervisor cancelled offset");
_Static_assert(offsetof(cavo_supervisor, drainer) == 44, "supervisor drainer offset");
_Static_assert(offsetof(cavo_supervisor, executor) == 48, "supervisor executor offset");
_Static_assert(offsetof(cavo_supervisor, lifecycle) == 56, "supervisor lifecycle offset");
_Static_assert(offsetof(cavo_supervisor, slot_index) == 64, "supervisor slot_index offset");

static void *try_claim_reclaim(cavo_supervisor *c, uint32_t slot)
{
    if (slot >= MAX_CONTROLS) return NULL;
    cavo_supervisor *expected = c;
    if (atomic_compare_exchange_strong_explicit(
            &registry[slot], &expected, NULL,
            memory_order_acq_rel, memory_order_acquire)) {
        return c;
    }
    return NULL;
}

void cavo_rt_supervised_begin(void)
{
    uint32_t expected = 1;
    if (!atomic_compare_exchange_strong_explicit(
            &sealed, &expected, 2, memory_order_acq_rel, memory_order_acquire)) {
        cavo_rt_abort();
    }
    for (uint64_t i = 0; i < MAX_CONTROLS; i++) {
        atomic_store_explicit(&registry[i], NULL, memory_order_relaxed);
    }
    atomic_store_explicit(&creating, 0, memory_order_relaxed);
    atomic_store_explicit(&cursor, 0, memory_order_relaxed);
    atomic_store_explicit(&sealed, 0, memory_order_release);
}

/* Publish into one of MAX_CONTROLS reusable slots. Drained controls whose
 * handles and observations have all been released vacate their slot early;
 * any remaining live controls are claimed atomically by root sealing. */
void *cavo_rt_supervised_create(void *group, void *executor)
{
    if (atomic_load_explicit(&sealed, memory_order_acquire) != 0) return NULL;
    /* A creator that observes an open registry must precede seal's close in
     * the SC order. Its lease then also precedes seal's wait for zero. */
    atomic_fetch_add_explicit(&creating, 1, memory_order_seq_cst);
    if (atomic_load_explicit(&sealed, memory_order_seq_cst) != 0) {
        atomic_fetch_sub_explicit(&creating, 1, memory_order_release);
        return NULL;
    }
    /* The generated drain releases published controls through cavo_rt_free. */
    cavo_supervisor *c = cavo_rt_allocate(1, sizeof *c, _Alignof(cavo_supervisor));
    if (c == NULL) {
        atomic_fetch_sub_explicit(&creating, 1, memory_order_release);
        return NULL;
    }
    memset(c, 0, sizeof *c);
    c->group = group;
    c->executor = executor;
    c->slot_index = UINT32_MAX;
    atomic_init(&c->records, NULL);
    atomic_init(&c->admissions, 0);
    atomic_init(&c->slots, 0);
    atomic_init(&c->cancelled, 0);
    atomic_init(&c->drainer, 0);
    atomic_init(&c->lifecycle, 0);
    uint64_t start = atomic_fetch_add_explicit(&cursor, 1, memory_order_relaxed) % MAX_CONTROLS;
    for (uint64_t step = 0; step < MAX_CONTROLS; step++) {
        uint32_t slot = (uint32_t)((start + step) % MAX_CONTROLS);
        cavo_supervisor *empty = NULL;
        if (atomic_load_explicit(&registry[slot], memory_order_relaxed) != NULL) continue;
        c->slot_index = slot;
        if (atomic_compare_exchange_strong_explicit(
                &registry[slot], &empty, c, memory_order_release, memory_order_relaxed)) {
            atomic_fetch_sub_explicit(&creating, 1, memory_order_release);
            return c;
        }
    }
    cavo_rt_free(c);
    atomic_fetch_sub_explicit(&creating, 1, memory_order_release);
    return NULL;
}

void *cavo_rt_supervised_seal(void)
{
    uint32_t expected = 0;
    if (!atomic_compare_exchange_strong_explicit(
            &sealed, &expected, 1, memory_order_seq_cst, memory_order_acquire)) {
        cavo_rt_abort();
    }
    unsigned spins = 0;
    while (atomic_load_explicit(&creating, memory_order_seq_cst) != 0) {
        if (++spins < 64) continue;
        spins = 0;
#if defined(_WIN32)
        SwitchToThread();
#else
        sched_yield();
#endif
    }
    cavo_supervisor *list = NULL;
    for (uint64_t i = 0; i < MAX_CONTROLS; i++) {
        cavo_supervisor *c = atomic_exchange_explicit(&registry[i], NULL, memory_order_acq_rel);
        if (c != NULL) {
            c->next = list;
            list = c;
        }
    }
    return list;
}

/* One bounded native attempt; any contention retries on the managed side.
 * Closing the high bit prevents new leases before join waits for active=0. */
int32_t cavo_rt_supervised_enter(cavo_supervisor *c)
{
    uint64_t active = atomic_load_explicit(&c->admissions, memory_order_acquire);
    if ((active & CLOSED) != 0 || active >= MAX_RECORDS) return 0;
    if (!atomic_compare_exchange_strong(&c->admissions, &active, active + 1)) return 2;
    uint64_t slots = atomic_load(&c->slots);
    if (slots >= MAX_RECORDS || !atomic_compare_exchange_strong(&c->slots, &slots, slots + 1)) {
        atomic_fetch_sub(&c->admissions, 1);
        return slots >= MAX_RECORDS ? 0 : 2;
    }
    return 1;
}

void cavo_rt_supervised_leave(cavo_supervisor *c, void *record)
{
    if (record == NULL) {
        atomic_fetch_sub(&c->slots, 1);
    } else {
        atomic_fetch_add_explicit(&c->lifecycle, 1, memory_order_acq_rel);
        void *head = atomic_load_explicit(&c->records, memory_order_acquire);
        uint64_t attempt = 0;
        do {
            if (attempt++ >= MAX_RECORDS) cavo_rt_abort();
            *(void **)record = head;
        } while (!atomic_compare_exchange_strong_explicit(
            &c->records, &head, record, memory_order_release, memory_order_acquire));
    }
    /* Every failed strong CAS observes a unique insertion, bounded by MAX_RECORDS. */
    atomic_fetch_sub_explicit(&c->admissions, 1, memory_order_release);
}

void cavo_rt_supervised_close(cavo_supervisor *c, uint32_t cancel)
{
    atomic_fetch_or_explicit(&c->admissions, CLOSED, memory_order_acq_rel);
    if (cancel) atomic_store_explicit(&c->cancelled, 1, memory_order_release);
}

int32_t cavo_rt_supervised_idle(cavo_supervisor *c)
{
    return (atomic_load_explicit(&c->admissions, memory_order_acquire) & ~CLOSED) == 0;
}

/* 0=another drainer, 1=caller owns join, 2=already joined. */
int32_t cavo_rt_supervised_drain_claim(cavo_supervisor *c)
{
    uint32_t state = 0;
    if (atomic_compare_exchange_strong_explicit(
            &c->drainer, &state, 1, memory_order_acq_rel, memory_order_acquire)) {
        return 1;
    }
    return (atomic_load_explicit(&c->lifecycle, memory_order_acquire) & DRAINED_BIT) != 0 ? 2 : 0;
}

void cavo_rt_supervised_drain_done(cavo_supervisor *c, uint32_t success)
{
    if (success) {
        // Completion and reclaim eligibility have one publication point.
        // The lifecycle update must be the final access to the control.
        atomic_fetch_or_explicit(&c->lifecycle, DRAINED_BIT, memory_order_acq_rel);
        return;
    }
    atomic_store_explicit(&c->drainer, 0, memory_order_release);
}

void *cavo_rt_supervised_handle_release(cavo_supervisor *c)
{
    if (c == NULL) return NULL;
    uint32_t slot = c->slot_index;
    uint64_t prev = atomic_fetch_or_explicit(
        &c->lifecycle, HANDLE_DROPPED_BIT, memory_order_acq_rel);
    if ((prev | HANDLE_DROPPED_BIT) == (HANDLE_DROPPED_BIT | DRAINED_BIT)) {
        return try_claim_reclaim(c, slot);
    }
    return NULL;
}

void *cavo_rt_supervised_obs_release(void *record)
{
    if (record == NULL) return NULL;
    unsigned char *domain = *(void **)((unsigned char *)record + RECORD_DOMAIN_OFFSET);
    if (domain == NULL) return NULL;
    cavo_supervisor *c = (cavo_supervisor *)(domain - offsetof(cavo_supervisor, cancelled));
    uint32_t slot = c->slot_index;
    uint64_t prev = atomic_fetch_sub_explicit(&c->lifecycle, 1, memory_order_acq_rel);
    if ((prev & OBS_COUNT_MASK) == 0) cavo_rt_abort();
    if ((prev - 1) == (HANDLE_DROPPED_BIT | DRAINED_BIT)) {
        return try_claim_reclaim(c, slot);
    }
    return NULL;
}

/* Context domain stores the address of the owner's cancellation word. */
int32_t cavo_rt_supervised_self(void *context, cavo_supervisor *c)
{
    if (context == NULL) return 0;
    return *(void **)((unsigned char *)context + CONTEXT_DOMAIN_OFFSET) == &c->cancelled;
}

uint64_t cavo_rt_supervised_deadline(void *context, uint64_t requested)
{
    uint64_t inherited = cavo_task_deadline(context);
    uint64_t deadline = requested < inherited ? requested : inherited;
    /* In LLAM spawn options zero disables a budget, unlike wait-until(0). */
    return deadline == 0 ? 1 : deadline;
}

void *cavo_rt_supervised_domain(void *context)
{
    return context == NULL ? NULL : *(void **)((unsigned char *)context + CONTEXT_DOMAIN_OFFSET);
}

void *cavo_rt_supervised_current(void *context)
{
    if (context == NULL) return NULL;
    unsigned char *domain = *(void **)((unsigned char *)context + CONTEXT_DOMAIN_OFFSET);
    if (domain == NULL) return NULL;
    cavo_supervisor *c = (cavo_supervisor *)(domain - offsetof(cavo_supervisor, cancelled));
    return c->executor == NULL ? NULL : c;
}

void *cavo_rt_supervised_executor(void *context)
{
    cavo_supervisor *c = cavo_rt_supervised_current(context);
    return c == NULL ? NULL : c->executor;
}
