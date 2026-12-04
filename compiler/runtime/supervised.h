#ifndef CAVO_SUPERVISED_H
#define CAVO_SUPERVISED_H
#include <stdint.h>
#include <stdatomic.h>
typedef struct cavo_supervisor {
    struct cavo_supervisor *next;
    _Atomic(void *) records;
    void *group;
    _Atomic(uint64_t) admissions;
    _Atomic(uint64_t) slots;
    _Atomic(uint32_t) cancelled;
    _Atomic(uint32_t) drainer;
    void *executor;
    _Atomic(uint64_t) lifecycle;
    uint32_t slot_index;
    uint32_t reserved;
} cavo_supervisor;
#endif
