/* Exact decimal arithmetic for binary32/binary64. This deliberately uses no
 * printf, floating environment, locale, allocation or thread-local state.
 * Round-trip acceptance uses the IEEE nearest-even rounding interval; see
 * https://github.com/ulfjack/ryu/blob/master/ryu/d2s.c for the interval model.
 * Conversion here uses bounded decimal multiplication/search, not Ryu tables. */
#include "cavo.h"
#include <stdbool.h>
#include <stddef.h>

enum { DECIMAL_DIGITS = 800 };
typedef struct {
    unsigned char digit[DECIMAL_DIGITS]; /* most significant first */
    size_t length;
    int point;
} decimal;
typedef struct {
    uint64_t mantissa;
    int power;
    unsigned digits;
    bool regular_spacing;
    bool special;
    bool nan;
} binary;
typedef struct {
    unsigned char *data;
    uint64_t capacity;
    uint64_t length;
    bool failed;
} text;
enum rounding { ROUND_DOWN, ROUND_EVEN, ROUND_UP };

static binary decode(uint64_t bits, uint32_t width)
{
    unsigned fraction = width == 32 ? 23U : 52U;
    unsigned bias = width == 32 ? 127U : 1023U;
    unsigned maximum = width == 32 ? 255U : 2047U;
    unsigned exponent = (unsigned)((bits >> fraction) & maximum);
    uint64_t tail = bits & ((UINT64_C(1) << fraction) - 1);
    binary value = {
        tail | (exponent != 0 ? UINT64_C(1) << fraction : 0),
        (int)(exponent != 0 ? exponent : 1) - (int)bias - (int)fraction,
        width == 32 ? 9U : 17U,
        tail != 0 || exponent <= 1,
        exponent == maximum,
        exponent == maximum && tail != 0
    };
    return value;
}

static bool zero(const decimal *value)
{
    return value->length == 1 && value->digit[0] == 0;
}

static void trim(decimal *value)
{
    while (value->length > 1 && value->digit[value->length - 1] == 0)
        --value->length;
}

static bool multiply(decimal *value, unsigned factor)
{
    unsigned carry = 0;
    for (size_t i = 0; i < value->length; ++i) {
        unsigned product = value->digit[i] * factor + carry;
        value->digit[i] = (unsigned char)(product % 10);
        carry = product / 10;
    }
    if (carry != 0) {
        if (value->length == DECIMAL_DIGITS) return false;
        value->digit[value->length++] = (unsigned char)carry;
    }
    return true;
}

static bool exact(decimal *out, uint64_t mantissa, int power)
{
    out->length = 0;
    do {
        out->digit[out->length++] = (unsigned char)(mantissa % 10);
        mantissa /= 10;
    } while (mantissa != 0);
    unsigned steps = (unsigned)(power < 0 ? -power : power);
    unsigned factor = power < 0 ? 5U : 2U;
    for (unsigned i = 0; i < steps; ++i)
        if (!multiply(out, factor)) return false;
    out->point = (int)out->length - (power < 0 ? -power : 0);
    for (size_t i = 0; i < out->length / 2; ++i) {
        unsigned char saved = out->digit[i];
        out->digit[i] = out->digit[out->length - i - 1];
        out->digit[out->length - i - 1] = saved;
    }
    trim(out);
    return true;
}

static bool nonzero_tail(const decimal *value, size_t start)
{
    for (size_t i = start; i < value->length; ++i)
        if (value->digit[i] != 0) return true;
    return false;
}

static bool round_up(const decimal *value, int keep, enum rounding mode)
{
    if (mode == ROUND_DOWN || keep >= (int)value->length) return false;
    if (mode == ROUND_UP) return !zero(value);
    if (keep < 0) return false;
    unsigned digit = value->digit[keep];
    bool odd = keep != 0 && (value->digit[keep - 1] & 1U) != 0;
    return digit > 5 || (digit == 5 && (odd || nonzero_tail(value, (size_t)keep + 1)));
}

static void rounded(decimal *out, const decimal *value, int keep, enum rounding mode)
{
    *out = *value;
    if (keep >= (int)value->length) return;
    bool up = round_up(value, keep, mode);
    if (keep <= 0) {
        out->length = 1;
        out->digit[0] = (unsigned char)up;
        out->point = up ? value->point - keep + 1 : 1;
        return;
    }
    out->length = (size_t)keep;
    if (up) {
        size_t i = out->length;
        while (i != 0 && out->digit[i - 1] == 9) out->digit[--i] = 0;
        if (i != 0) ++out->digit[i - 1];
        else { out->digit[0] = 1; ++out->point; }
    }
    trim(out);
}

static int compare(const decimal *left, const decimal *right)
{
    if (zero(left) || zero(right)) return (int)!zero(left) - (int)!zero(right);
    if (left->point != right->point) return left->point < right->point ? -1 : 1;
    size_t count = left->length > right->length ? left->length : right->length;
    for (size_t i = 0; i < count; ++i) {
        unsigned a = i < left->length ? left->digit[i] : 0;
        unsigned b = i < right->length ? right->digit[i] : 0;
        if (a != b) return a < b ? -1 : 1;
    }
    return 0;
}

static bool inside(const decimal *value, const decimal *lower,
                   const decimal *upper, bool inclusive)
{
    int low = compare(value, lower), high = compare(value, upper);
    return (low > 0 || (inclusive && low == 0)) &&
           (high < 0 || (inclusive && high == 0));
}

static bool shortest(decimal *out, const decimal *value, const binary *source)
{
    decimal lower = {0}, upper = {0};
    uint64_t center = source->mantissa * 4;
    if (!exact(&lower, center - (source->regular_spacing ? 2U : 1U), source->power - 2) ||
        !exact(&upper, center + 2, source->power - 2)) return false;
    bool inclusive = (source->mantissa & 1U) == 0;
    for (unsigned count = 1; count <= source->digits; ++count) {
        rounded(out, value, (int)count, ROUND_EVEN);
        if (inside(out, &lower, &upper, inclusive)) return true;
        /* A power-of-two interval is asymmetric. The nearest grid point may
         * be outside its narrow side while its neighbor is still accepted. */
        rounded(out, value, (int)count, ROUND_DOWN);
        if (inside(out, &lower, &upper, inclusive)) return true;
        rounded(out, value, (int)count, ROUND_UP);
        if (inside(out, &lower, &upper, inclusive)) return true;
    }
    return false;
}

static void put(text *out, unsigned char ch)
{
    if (out->length < out->capacity) out->data[out->length] = ch;
    else out->failed = true;
    ++out->length;
}

static unsigned char digit_at(const decimal *value, int index)
{
    return (unsigned char)('0' + (index >= 0 && (size_t)index < value->length ? value->digit[index] : 0));
}

static void fixed(text *out, const decimal *value, unsigned precision, bool dot)
{
    int whole = value->point > 0 ? value->point : 1;
    for (int i = 0; i < whole; ++i)
        put(out, value->point > 0 ? digit_at(value, i) : '0');
    if (precision != 0 || dot) put(out, '.');
    for (unsigned i = 0; i < precision; ++i)
        put(out, digit_at(value, value->point + (int)i));
}

static void exponent(text *out, int value, bool upper)
{
    put(out, upper ? 'E' : 'e');
    put(out, value < 0 ? '-' : '+');
    unsigned magnitude = (unsigned)(value < 0 ? -value : value);
    unsigned char digits[4];
    size_t count = 0;
    do { digits[count++] = (unsigned char)('0' + magnitude % 10); magnitude /= 10; }
    while (magnitude != 0);
    if (count < 2) put(out, '0');
    while (count != 0) put(out, digits[--count]);
}

static void scientific(text *out, const decimal *value, unsigned precision,
                       bool dot, bool upper)
{
    put(out, digit_at(value, 0));
    if (precision != 0 || dot) put(out, '.');
    for (unsigned i = 0; i < precision; ++i) put(out, digit_at(value, (int)i + 1));
    exponent(out, zero(value) ? 0 : value->point - 1, upper);
}

static void general(text *out, const decimal *value, unsigned significant,
                    bool alternate, bool upper)
{
    int power = zero(value) ? 0 : value->point - 1;
    if (power < -4 || power >= (int)significant) {
        unsigned fraction = alternate ? significant - 1 : (unsigned)value->length - 1;
        scientific(out, value, fraction, alternate, upper);
    } else {
        int fraction = alternate ? (int)significant - value->point : (int)value->length - value->point;
        fixed(out, value, fraction > 0 ? (unsigned)fraction : 0, alternate);
    }
}

static bool shortest_text(text *out, const decimal *value, const binary *source,
                          uint32_t width)
{
    decimal result = {0};
    if (source->mantissa == 0) result = *value;
    else if (!shortest(&result, value, source)) return false;
    int power = zero(&result) ? 0 : result.point - 1;
    if (power < -4 || power >= (width == 32 ? 9 : 16)) {
        unsigned fraction = result.length > 1 ? (unsigned)result.length - 1 : 1;
        scientific(out, &result, fraction, true, false);
    } else {
        int fraction = (int)result.length - result.point;
        fixed(out, &result, fraction > 0 ? (unsigned)fraction : 1, true);
    }
    return true;
}

static bool render(text *out, const decimal *value, const binary *source,
                   uint32_t width, const cavo_format_spec *spec)
{
    unsigned kind = (unsigned)(spec->options >> CAVO_FMT_KIND_SHIFT);
    bool alternate = (spec->options & CAVO_FMT_ALTERNATE) != 0;
    bool upper = kind == CAVO_FMT_UPPER_FIXED || kind == CAVO_FMT_UPPER_EXPONENT || kind == CAVO_FMT_UPPER_GENERAL;
    unsigned precision = spec->precision != 0 ? (unsigned)spec->precision - 1 : 6;
    decimal result = {0};
    if (kind == CAVO_FMT_DEFAULT && spec->precision == 0)
        return shortest_text(out, value, source, width);
    if (kind == CAVO_FMT_DEFAULT || kind == CAVO_FMT_FIXED || kind == CAVO_FMT_UPPER_FIXED) {
        rounded(&result, value, value->point + (int)precision, ROUND_EVEN);
        fixed(out, &result, precision, alternate);
    } else if (kind == CAVO_FMT_EXPONENT || kind == CAVO_FMT_UPPER_EXPONENT) {
        rounded(&result, value, (int)precision + 1, ROUND_EVEN);
        scientific(out, &result, precision, alternate, upper);
    } else {
        if (precision == 0) precision = 1;
        rounded(&result, value, (int)precision, ROUND_EVEN);
        general(out, &result, precision, alternate, upper);
    }
    return true;
}

uint64_t cavo_rt_float_text(uint64_t bits, uint32_t width,
                           const cavo_format_spec *spec, void *buffer,
                           uint64_t capacity)
{
    if (spec == NULL || buffer == NULL || (width != 32 && width != 64) ||
        spec->precision > CAVO_FORMAT_PRECISION + 1U) return 0;
    unsigned kind = (unsigned)(spec->options >> CAVO_FMT_KIND_SHIFT);
    if (kind != CAVO_FMT_DEFAULT && (kind < CAVO_FMT_FIXED || kind > CAVO_FMT_UPPER_GENERAL)) return 0;
    text out = {(unsigned char *)buffer, capacity, 0, false};
    binary value = decode(bits, width);
    if (value.special) {
        bool upper = kind == CAVO_FMT_UPPER_FIXED || kind == CAVO_FMT_UPPER_EXPONENT || kind == CAVO_FMT_UPPER_GENERAL;
        const char *word = value.nan ? (upper ? "NAN" : "nan") : (upper ? "INF" : "inf");
        for (size_t i = 0; i < 3; ++i) put(&out, (unsigned char)word[i]);
    } else {
        decimal exact_value = {0};
        if (value.mantissa == 0) {
            exact_value.length = 1; exact_value.point = 1; exact_value.digit[0] = 0;
        } else if (!exact(&exact_value, value.mantissa, value.power)) return 0;
        if (!render(&out, &exact_value, &value, width, spec)) return 0;
    }
    return out.failed ? 0 : out.length;
}
