#define _POSIX_C_SOURCE 200809L
#include "cavo.h"
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <stdatomic.h>
#include <time.h>
#include <stdbool.h>
#if defined(CAVO_WITH_LLAM)
#include <llam/runtime.h>
#endif
#if defined(_WIN32)
#include <malloc.h>
#endif

_Static_assert(sizeof(size_t) == 8, "Cavo native runtime requires 64-bit size_t");
_Static_assert(sizeof(cavo_result) == 8, "Cavo entry result ABI changed");
_Static_assert(sizeof(_Atomic(uint32_t)) == 4 && _Alignof(_Atomic(uint32_t)) <= 4,
               "Cavo cancellation word ABI changed");

static unsigned char decimal_digit(uint32_t words[4])
{
    uint64_t remainder = 0;
    for (size_t index = 0; index < 4; ++index) {
        /* remainder < 10: the combined dividend fits in 36 bits. */
        uint64_t value = (remainder << 32) | words[index];
        words[index] = (uint32_t)(value / 10);
        remainder = value % 10;
    }
    return (unsigned char)('0' + remainder);
}

uint64_t cavo_rt_format_128(void *buffer, uint64_t capacity, uint64_t low,
                            uint64_t high, int32_t signed_value)
{
    int negative = signed_value != 0 && (high >> 63) != 0;
    if (negative) {
        low = ~low + UINT64_C(1);
        high = ~high + (low == 0 ? UINT64_C(1) : UINT64_C(0));
    }
    uint32_t words[4] = {(uint32_t)(high >> 32), (uint32_t)high,
                         (uint32_t)(low >> 32), (uint32_t)low};
    unsigned char reversed[40];
    size_t count = 0;
    do { reversed[count++] = decimal_digit(words); }
    while ((words[0] | words[1] | words[2] | words[3]) != 0);
    if (buffer == NULL || capacity < count + (size_t)negative) return 0;
    unsigned char *output = buffer;
    size_t length = 0;
    if (negative) output[length++] = '-';
    while (count != 0) output[length++] = reversed[--count];
    return (uint64_t)length;
}

void cavo_rt_panic(const char *message, uint64_t length, const char *location)
{
    fprintf(stderr, "cavoite / panic\n  --> %s\n  ", location);
    if (length != 0) fwrite(message, 1, (size_t)length, stderr);
    fputc('\n', stderr);
}

void *cavo_rt_allocate(uint64_t count, uint64_t size, uint64_t alignment)
{
    if (alignment == 0 || (alignment & (alignment - 1)) != 0 ||
        alignment > (UINT64_C(1) << 29) ||
        (size != 0 && count > INT64_MAX / size)) {
        return NULL;
    }
    size_t bytes = (size_t)(count * size);
    if (bytes == 0) bytes = 1;
    if (alignment < sizeof(void *)) alignment = sizeof(void *);
#if defined(_WIN32)
    return _aligned_malloc(bytes, (size_t)alignment);
#else
    void *allocation = NULL;
    if (posix_memalign(&allocation, (size_t)alignment, bytes) != 0) return NULL;
    return allocation;
#endif
}

void cavo_rt_free(void *pointer)
{
#if defined(_WIN32)
    _aligned_free(pointer);
#else
    free(pointer);
#endif
}

void *cavo_rt_resize_bytes(void *pointer, uint64_t bytes)
{
    if (bytes == 0 || bytes > INT64_MAX) return NULL;
#if defined(_WIN32)
    return _aligned_realloc(pointer, (size_t)bytes, sizeof(void *));
#else
    return realloc(pointer, (size_t)bytes);
#endif
}

_Noreturn void cavo_rt_abort(void)
{
    fputs("cavoite / E-RUNTIME-CHECK\nA fatal arithmetic, bounds, contract or cleanup check failed.\n", stderr);
    abort();
}

int32_t cavo_rt_spawn_retry_errno(void)
{
    return EAGAIN;
}

int32_t cavo_rt_task_poll(void *context)
{
    if (context == NULL) return 0;
    _Atomic(uint32_t) *cancelled = context;
    if(atomic_load_explicit(cancelled,memory_order_acquire))return 2;
    const unsigned char *bytes=context;
    const _Atomic(uint32_t) *domain=*(void *const *)(bytes+24);
    uint64_t deadline=*(const uint64_t *)(bytes+16);
    bool expired=domain!=NULL && atomic_load_explicit(domain,memory_order_acquire)!=0;
    if(!expired && deadline!=UINT64_MAX){
#if defined(CAVO_WITH_LLAM)
        /* Darwin LLAM uses mach_absolute_time, not CLOCK_MONOTONIC's epoch. */
        uint64_t now=llam_now_ns();
        if(now==0)cavo_rt_abort();
        expired=now>=deadline;
#else
        struct timespec now;
        if(clock_gettime(CLOCK_MONOTONIC,&now)!=0 || now.tv_sec<0 ||
           (uint64_t)now.tv_sec>UINT64_MAX/UINT64_C(1000000000))cavo_rt_abort();
        uint64_t seconds=(uint64_t)now.tv_sec*UINT64_C(1000000000);
        if((uint64_t)now.tv_nsec>UINT64_MAX-seconds)cavo_rt_abort();
        expired=seconds+(uint64_t)now.tv_nsec>=deadline;
#endif
    }
    if(expired)atomic_store_explicit(cancelled,1,memory_order_release);
    return expired?2:0;
}

static int cavo_host_argc;
static char **cavo_host_argv;

void cavo_rt_env_init(int argc, char **argv)
{
    if (argc > 0 && argv != NULL) {
        cavo_host_argc = argc;
        cavo_host_argv = argv;
    } else {
        cavo_host_argc = 0;
        cavo_host_argv = NULL;
    }
}

uint64_t cavo_rt_env_argc(void)
{
    return (uint64_t)(cavo_host_argc > 0 ? cavo_host_argc : 0);
}

int32_t cavo_rt_env_arg_len(uint64_t index, uint64_t *out_len)
{
    if (out_len == NULL) return 0;
    *out_len = 0;
    if (cavo_host_argv == NULL || index >= (uint64_t)cavo_host_argc) return 0;
    const char *arg = cavo_host_argv[index];
    if (arg == NULL) return 0;
    *out_len = (uint64_t)strlen(arg);
    return 1;
}

int32_t cavo_rt_env_arg_copy(uint64_t index, void *dst, uint64_t cap, uint64_t *out_len)
{
    if (out_len == NULL) return 0;
    *out_len = 0;
    if (cavo_host_argv == NULL || index >= (uint64_t)cavo_host_argc) return 0;
    const char *arg = cavo_host_argv[index];
    if (arg == NULL) return 0;
    size_t len = strlen(arg);
    *out_len = (uint64_t)len;
    if (len > cap) return 2;
    if (len != 0 && dst != NULL) memcpy(dst, arg, len);
    return 1;
}
