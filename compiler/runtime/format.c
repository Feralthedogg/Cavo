/* Bounded, thread-neutral preparation. Text scans inspect at most 4096 Unicode
 * scalars; arbitrarily long text is streamed later by checked managed code. */
#include "cavo.h"
#include <errno.h>
#include <stddef.h>
#include <stdbool.h>

_Static_assert(sizeof(cavo_format_spec) == 32 && offsetof(cavo_format_spec, fill) == 8 &&
               offsetof(cavo_format_spec, width) == 16 && offsetof(cavo_format_spec, precision) == 24,
               "format spec helper ABI changed");
_Static_assert(sizeof(cavo_format_value) == 40 && offsetof(cavo_format_value, kind) == 32,
               "format value helper ABI changed");
_Static_assert(sizeof(cavo_format_plan) == 56, "format plan helper ABI changed");

static unsigned kind(const cavo_format_spec *spec)
{
    return (unsigned)(spec->options >> CAVO_FMT_KIND_SHIFT);
}

static bool valid_spec(const cavo_format_value *value, const cavo_format_spec *spec)
{
    unsigned sign = (unsigned)((spec->options >> CAVO_FMT_SIGN_SHIFT) & 3U);
    unsigned align = (unsigned)(spec->options & CAVO_FMT_ALIGN_MASK);
    uint32_t fill = spec->fill;
    if ((spec->options & ~UINT64_C(0x0f3f)) != 0 || sign == 3 ||
        spec->width > CAVO_FORMAT_WIDTH || spec->precision > CAVO_FORMAT_PRECISION + 1U ||
        fill > 0x10ffff || (fill >= 0xd800 && fill <= 0xdfff) || fill < 0x20 ||
        (fill >= 0x7f && fill <= 0x9f) || fill == '{' || fill == '}' || fill == '"' || fill == '\\' ||
        ((spec->options & CAVO_FMT_ZERO) != 0 && align != 0)) return false;
    if (value->kind == CAVO_FMT_CHARACTER)
        return (kind(spec) == CAVO_FMT_DEFAULT || kind(spec) == CAVO_FMT_STRING ||
                (kind(spec) == CAVO_FMT_DEBUG && spec->precision == 0)) &&
               sign == 0 && (spec->options & (CAVO_FMT_ZERO | CAVO_FMT_ALTERNATE)) == 0;
    if (value->kind == CAVO_FMT_TEXT || value->kind == CAVO_FMT_BOOLEAN)
        return (kind(spec) == CAVO_FMT_DEFAULT || kind(spec) == CAVO_FMT_STRING) &&
               sign == 0 && (spec->options & (CAVO_FMT_ZERO | CAVO_FMT_ALTERNATE)) == 0;
    if (value->kind == CAVO_FMT_SIGNED || value->kind == CAVO_FMT_UNSIGNED)
        return kind(spec) <= CAVO_FMT_OCTAL && spec->precision == 0;
    if (value->kind == CAVO_FMT_FLOAT32 || value->kind == CAVO_FMT_FLOAT64)
        return kind(spec) == CAVO_FMT_DEFAULT || (kind(spec) >= CAVO_FMT_FIXED && kind(spec) <= CAVO_FMT_UPPER_GENERAL);
    return false;
}

static unsigned encode_fill(uint32_t value, unsigned char bytes[4])
{
    if (value < 0x80) { bytes[0] = (unsigned char)value; return 1; }
    if (value < 0x800) {
        bytes[0] = (unsigned char)(0xc0 | (value >> 6));
        bytes[1] = (unsigned char)(0x80 | (value & 63));
        return 2;
    }
    if (value < 0x10000) {
        bytes[0] = (unsigned char)(0xe0 | (value >> 12));
        bytes[1] = (unsigned char)(0x80 | ((value >> 6) & 63));
        bytes[2] = (unsigned char)(0x80 | (value & 63));
        return 3;
    }
    bytes[0] = (unsigned char)(0xf0 | (value >> 18));
    bytes[1] = (unsigned char)(0x80 | ((value >> 12) & 63));
    bytes[2] = (unsigned char)(0x80 | ((value >> 6) & 63));
    bytes[3] = (unsigned char)(0x80 | (value & 63));
    return 4;
}

static unsigned char_escape(uint32_t value)
{
    switch (value) {
    case 0: return '0';
    case '\n': return 'n';
    case '\r': return 'r';
    case '\t': return 't';
    case '\\': return '\\';
    case '\'': return '\'';
    default: return 0;
    }
}

static int character(const cavo_format_value *value, const cavo_format_spec *spec,
                     unsigned char *out, cavo_format_plan *plan, uint64_t *characters)
{
    if (value->high != 0 || value->low > 0x10ffff ||
        (value->low >= 0xd800 && value->low <= 0xdfff)) return EILSEQ;
    uint32_t scalar = (uint32_t)value->low;
    if (kind(spec) != CAVO_FMT_DEBUG) {
        plan->length = spec->precision == 1 ? 0 : encode_fill(scalar, out);
        *characters = plan->length != 0 ? 1 : 0;
        return 0;
    }
    out[0] = '\'';
    unsigned escaped = char_escape(scalar), count;
    if (escaped != 0) {
        out[1] = '\\'; out[2] = (unsigned char)escaped;
        count = 3; *characters = 4;
    } else if (scalar < 32 || scalar == 127) {
        static const char hex[] = "0123456789abcdef";
        out[1] = '\\'; out[2] = 'x';
        out[3] = (unsigned char)hex[scalar >> 4];
        out[4] = (unsigned char)hex[scalar & 15];
        count = 5; *characters = 6;
    } else {
        count = 1 + encode_fill(scalar, out + 1);
        *characters = 3;
    }
    out[count++] = '\'';
    plan->length = count;
    return 0;
}

static unsigned utf8_width(const unsigned char *bytes, uint64_t available)
{
    if (available == 0) return 0;
    unsigned first = bytes[0];
    unsigned count = first < 0x80 ? 1U : first >= 0xc2 && first <= 0xdf ? 2U :
                     first >= 0xe0 && first <= 0xef ? 3U : first >= 0xf0 && first <= 0xf4 ? 4U : 0U;
    if (count == 0 || count > available) return 0;
    for (unsigned i = 1; i < count; ++i)
        if ((bytes[i] & 0xc0) != 0x80) return 0;
    if ((first == 0xe0 && bytes[1] < 0xa0) || (first == 0xed && bytes[1] >= 0xa0) ||
        (first == 0xf0 && bytes[1] < 0x90) || (first == 0xf4 && bytes[1] >= 0x90)) return 0;
    return count;
}

static int text_prefix(const cavo_format_value *value, const cavo_format_spec *spec,
                       cavo_format_plan *plan, uint64_t *characters)
{
    if (value->text == NULL && value->length != 0) return EINVAL;
    uint64_t limit = spec->precision != 0 ? spec->precision - 1 : spec->width;
    uint64_t bytes = 0, count = 0;
    while (bytes < value->length && count < limit) {
        unsigned step = utf8_width(value->text + bytes, value->length - bytes);
        if (step == 0) return EILSEQ;
        bytes += step;
        ++count;
    }
    plan->length = spec->precision != 0 ? bytes : value->length;
    *characters = count;
    return 0;
}

static uint64_t sign_prefix(unsigned char *out, bool negative, const cavo_format_spec *spec)
{
    unsigned sign = (unsigned)((spec->options >> CAVO_FMT_SIGN_SHIFT) & 3U);
    if (!negative && sign == 0) return 0;
    out[0] = (unsigned char)(negative ? '-' : sign == 1 ? '+' : ' ');
    return 1;
}

static unsigned digit(uint32_t words[4], unsigned base)
{
    uint64_t remainder = 0;
    for (unsigned i = 0; i < 4; ++i) {
        uint64_t value = (remainder << 32) | words[i];
        words[i] = (uint32_t)(value / base);
        remainder = value % base;
    }
    return (unsigned)remainder;
}

static void integer(const cavo_format_value *value, const cavo_format_spec *spec,
                    unsigned char *out, cavo_format_plan *plan)
{
    uint64_t low = value->low, high = value->high;
    bool negative = value->kind == CAVO_FMT_SIGNED && (high >> 63) != 0;
    if (negative) { low = ~low + 1; high = ~high + (low == 0 ? 1U : 0U); }
    uint64_t prefix = sign_prefix(out, negative, spec);
    unsigned type = kind(spec);
    unsigned base = type == CAVO_FMT_BINARY ? 2U : type == CAVO_FMT_OCTAL ? 8U :
                    type == CAVO_FMT_HEX || type == CAVO_FMT_UPPER_HEX ? 16U : 10U;
    if (base != 10 && (spec->options & CAVO_FMT_ALTERNATE) != 0) {
        out[prefix++] = '0';
        out[prefix++] = (unsigned char)(base == 2 ? 'b' : base == 8 ? 'o' : type == CAVO_FMT_UPPER_HEX ? 'X' : 'x');
    }
    uint32_t words[4] = {(uint32_t)(high >> 32), (uint32_t)high, (uint32_t)(low >> 32), (uint32_t)low};
    unsigned char reversed[128];
    size_t count = 0;
    const char *alphabet = type == CAVO_FMT_UPPER_HEX ? "0123456789ABCDEF" : "0123456789abcdef";
    do { reversed[count++] = (unsigned char)alphabet[digit(words, base)]; }
    while ((words[0] | words[1] | words[2] | words[3]) != 0);
    plan->prefix = prefix;
    plan->length = prefix + count;
    while (count != 0) out[prefix++] = reversed[--count];
}

static int scalar(const cavo_format_value *value, const cavo_format_spec *spec,
                  unsigned char *out, cavo_format_plan *plan, uint64_t *characters)
{
    if (value->kind == CAVO_FMT_SIGNED || value->kind == CAVO_FMT_UNSIGNED) {
        integer(value, spec, out, plan);
    } else if (value->kind == CAVO_FMT_CHARACTER) {
        return character(value, spec, out, plan, characters);
    } else if (value->kind == CAVO_FMT_BOOLEAN) {
        if (value->low > 1) return EINVAL;
        const unsigned char *word = (const unsigned char *)(value->low != 0 ? "true" : "false");
        cavo_format_value text = {0, 0, word, value->low != 0 ? 4U : 5U, CAVO_FMT_TEXT};
        int error = text_prefix(&text, spec, plan, characters);
        if (error != 0) return error;
        for (uint64_t i = 0; i < plan->length; ++i) out[i] = word[i];
        return 0;
    } else {
        uint32_t width = value->kind == CAVO_FMT_FLOAT32 ? 32U : 64U;
        bool negative = ((value->low >> (width - 1)) & 1U) != 0;
        plan->prefix = sign_prefix(out, negative, spec);
        uint64_t count = cavo_rt_float_text(value->low, width, spec, out + plan->prefix,
                                           CAVO_FORMAT_SCRATCH - CAVO_FORMAT_PAD - plan->prefix);
        if (count == 0) return EOVERFLOW;
        plan->length = count + plan->prefix;
    }
    *characters = plan->length;
    return 0;
}

static int padding(cavo_format_plan *plan, const cavo_format_spec *spec,
                   uint64_t characters, bool textual)
{
    uint64_t count = spec->width > characters ? spec->width - characters : 0;
    unsigned align = (unsigned)(spec->options & CAVO_FMT_ALIGN_MASK);
    if ((spec->options & CAVO_FMT_ZERO) != 0) plan->zeroes = count;
    else if (align == 1 || (align == 0 && textual)) plan->after = count;
    else if (align == 3) { plan->before = count / 2; plan->after = count - plan->before; }
    else plan->before = count;
    uint64_t extra = (plan->before + plan->after) * plan->fill_length + plan->zeroes;
    if (plan->length > UINT64_MAX - extra) return EOVERFLOW;
    plan->total = plan->length + extra;
    return 0;
}

int32_t cavo_rt_format_prepare(const cavo_format_value *value,
                              const cavo_format_spec *spec, void *scratch,
                              uint64_t capacity, cavo_format_plan *plan)
{
    if (plan == NULL) return EINVAL;
    *plan = (cavo_format_plan){0};
    if (value == NULL || spec == NULL || scratch == NULL) return EINVAL;
    /* A fixed minimum keeps preparation bounded and makes short-buffer failure
     * occur before any scratch byte is written. Callers stream large text. */
    if (capacity < CAVO_FORMAT_SCRATCH || !valid_spec(value, spec)) return EINVAL;
    unsigned char fill[4];
    unsigned size = encode_fill(spec->fill, fill);
    unsigned char *bytes = scratch;
    for (unsigned i = 0; i < CAVO_FORMAT_PAD; ++i) bytes[i] = fill[i % size];
    plan->fill_length = size;
    uint64_t characters = 0;
    int error;
    if (value->kind == CAVO_FMT_TEXT) error = text_prefix(value, spec, plan, &characters);
    else error = scalar(value, spec, bytes + CAVO_FORMAT_PAD, plan, &characters);
    if (error != 0) return error;
    return padding(plan, spec, characters, value->kind == CAVO_FMT_TEXT ||
                   value->kind == CAVO_FMT_BOOLEAN || value->kind == CAVO_FMT_CHARACTER);
}
