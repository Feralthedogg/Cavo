#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#if defined(__APPLE__)
#include <xlocale.h>
#endif
#endif

#define UNARY(name, libm) \
    double cavo_rt_std_math_##name##_f64(double value) { return libm(value); } \
    float cavo_rt_std_math_##name##_f32(float value) { return libm##f(value); }
#define BINARY(name) \
    double cavo_rt_std_math_##name##_f64(double x, double y) { return name(x, y); } \
    float cavo_rt_std_math_##name##_f32(float x, float y) { return name##f(x, y); }

UNARY(exp, exp)
UNARY(ln, log)
UNARY(log2, log2)
UNARY(log10, log10)
UNARY(sin, sin)
UNARY(cos, cos)
UNARY(tan, tan)
UNARY(floor, floor)
UNARY(ceil, ceil)
UNARY(round, round)
UNARY(trunc, trunc)
BINARY(atan2)
BINARY(pow)

double cavo_rt_std_math_fma_f64(double x, double y, double z) { return fma(x, y, z); }
float cavo_rt_std_math_fma_f32(float x, float y, float z) { return fmaf(x, y, z); }

#if defined(_WIN32)
typedef _locale_t numeric_locale;
#define parse_f32 _strtof_l
#define parse_f64 _strtod_l
static INIT_ONCE locale_once = INIT_ONCE_STATIC_INIT;
static numeric_locale c_locale;

static BOOL CALLBACK initialize_locale(PINIT_ONCE once, PVOID parameter, PVOID *context)
{
    (void)once;
    (void)parameter;
    (void)context;
    c_locale = _create_locale(LC_NUMERIC, "C");
    return TRUE;
}

static numeric_locale get_locale(void)
{
    if (!InitOnceExecuteOnce(&locale_once, initialize_locale, NULL, NULL)) return NULL;
    return c_locale;
}
#else
typedef locale_t numeric_locale;
#define parse_f32 strtof_l
#define parse_f64 strtod_l
static pthread_once_t locale_once = PTHREAD_ONCE_INIT;
static numeric_locale c_locale;

static void initialize_locale(void)
{
    c_locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
}

static numeric_locale get_locale(void)
{
    if (pthread_once(&locale_once, initialize_locale) != 0) return NULL;
    return c_locale;
}
#endif

enum { ok, invalid, overflow, too_long, locale_error };
enum { parse_limit = 4096 };

static int parse_input(const char *text, uint64_t length, char copy[parse_limit + 1])
{
    if (length == 0) return invalid;
    if (length > parse_limit) return too_long;
    if (text[0] == ' ' || (text[0] >= '\t' && text[0] <= '\r')) return invalid;
    memcpy(copy, text, (size_t)length);
    copy[length] = '\0';
    return ok;
}

#define PARSE(suffix, type) \
    int32_t cavo_rt_std_math_parse_##suffix(const char *text, uint64_t length, \
                                            type *output, uint64_t *index) \
    { \
        char copy[parse_limit + 1]; \
        int status = parse_input(text, length, copy); \
        if (status != ok) return status; \
        numeric_locale locale = get_locale(); \
        if (locale == NULL) return locale_error; \
        char *end; \
        errno = 0; \
        type value = parse_##suffix(copy, &end, locale); \
        int range = errno; \
        *index = (uint64_t)(end - copy); \
        if (end == copy || *index != length) return invalid; \
        if (range == ERANGE && isinf(value)) return overflow; \
        *output = value; \
        return ok; \
    }

PARSE(f32, float)
PARSE(f64, double)
