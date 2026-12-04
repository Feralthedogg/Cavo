#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <time.h>
#include <errno.h>
#include <limits.h>
extern _Noreturn void cavo_rt_abort(void);

/* Runtime::None uses the host clock and sleeps the host thread. Managed code
 * calls LLAM directly instead; no blocking sleep is hidden in a native guard. */
uint64_t cavo_rt_time_now(void)
{
    struct timespec value;
    if (clock_gettime(CLOCK_MONOTONIC,&value)!=0 || value.tv_sec<0 ||
        (uint64_t)value.tv_sec>UINT64_MAX/UINT64_C(1000000000)) cavo_rt_abort();
    uint64_t seconds=(uint64_t)value.tv_sec*UINT64_C(1000000000);
    if (value.tv_nsec<0 || value.tv_nsec>=1000000000 ||
        (uint64_t)value.tv_nsec>UINT64_MAX-seconds) cavo_rt_abort();
    return seconds+(uint64_t)value.tv_nsec;
}
void cavo_rt_time_sleep(uint64_t deadline)
{
    _Static_assert(sizeof(time_t)>=8,"host sleep requires 64-bit time_t");
    for (;;) {
        uint64_t now=cavo_rt_time_now();
        if (now>=deadline) return;
        uint64_t remaining=deadline-now;
        struct timespec delay={
            .tv_sec=(time_t)(remaining/UINT64_C(1000000000)),
            .tv_nsec=(long)(remaining%UINT64_C(1000000000))
        };
        if (nanosleep(&delay,NULL)==0) continue;
        if (errno!=EINTR) cavo_rt_abort();
    }
}
