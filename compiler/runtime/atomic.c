#include <stdint.h>
#include <stdatomic.h>
#include <stdlib.h>

/* These leaves run inside the existing native guard: the pinned LLAM machine
 * profile excludes exclusive-load/store RMW sequences in capturable code. No
 * allocation, parking, callback or access to worker TLS occurs in this boundary. */
enum atomic_operation { EXCHANGE, ADD, SUB, AND, OR, XOR, COMPARE };

static memory_order checked_order(uint32_t order)
{
    switch (order) {
    case 0: return memory_order_relaxed;
    case 1: return memory_order_acquire;
    case 2: return memory_order_release;
    case 3: return memory_order_acq_rel;
    case 4: return memory_order_seq_cst;
    default: abort();
    }
}

void cavo_rt_atomic_fence(uint32_t order)
{
    if (order == 0) abort();
    atomic_thread_fence(checked_order(order));
}

/* All payloads are bit patterns. Unsigned fetch arithmetic wraps even when the
 * source scalar is signed; no C signed overflow is involved. Naturally aligned
 * Cavo storage has exactly the asserted _Atomic representation. */
#define DEFINE_RMW(bits, lock_free) \
_Static_assert(lock_free == 2, "atomic scalar must always be lock-free"); \
_Static_assert(sizeof(_Atomic(uint##bits##_t)) == sizeof(uint##bits##_t) && \
               _Alignof(_Atomic(uint##bits##_t)) <= sizeof(uint##bits##_t), \
               "atomic scalar representation differs from Cavo storage"); \
uint64_t cavo_rt_atomic_rmw##bits(void *storage, uint64_t desired, uint64_t expected, \
                                uint32_t operation, uint32_t order, \
                                uint32_t failure, uint8_t *matched) \
{ \
    _Atomic(uint##bits##_t) *target = storage; \
    uint##bits##_t value = (uint##bits##_t)desired; \
    memory_order success = checked_order(order); \
    switch (operation) { \
    case EXCHANGE: return atomic_exchange_explicit(target, value, success); \
    case ADD: return atomic_fetch_add_explicit(target, value, success); \
    case SUB: return atomic_fetch_sub_explicit(target, value, success); \
    case AND: return atomic_fetch_and_explicit(target, value, success); \
    case OR: return atomic_fetch_or_explicit(target, value, success); \
    case XOR: return atomic_fetch_xor_explicit(target, value, success); \
    case COMPARE: { \
        uint##bits##_t old = (uint##bits##_t)expected; \
        if (failure == 2 || failure == 3) abort(); \
        *matched = atomic_compare_exchange_strong_explicit(target, &old, value, \
                                                          success, checked_order(failure)); \
        return old; \
    } \
    default: abort(); \
    } \
}

DEFINE_RMW(8, ATOMIC_CHAR_LOCK_FREE)
DEFINE_RMW(16, ATOMIC_SHORT_LOCK_FREE)
DEFINE_RMW(32, ATOMIC_INT_LOCK_FREE)
DEFINE_RMW(64, ATOMIC_LLONG_LOCK_FREE)
