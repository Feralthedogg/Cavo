#include "cavo.h"
#include <stddef.h>

/* Base-2^32 limbs keep every intermediate within uint64_t. No native i128
 * operation or compiler-rt arithmetic call is needed on a 64-bit target. */
typedef struct wide_value { uint32_t word[4]; } wide_value;

static wide_value words(uint64_t low, uint64_t high)
{
    wide_value value = {{(uint32_t)low, (uint32_t)(low >> 32),
                        (uint32_t)high, (uint32_t)(high >> 32)}};
    return value;
}

static int is_zero(const wide_value *value)
{
    return (value->word[0] | value->word[1] | value->word[2] | value->word[3]) == 0;
}

static int compare(const wide_value *a, const wide_value *b)
{
    for (size_t index = 4; index != 0; --index) {
        if (a->word[index - 1] < b->word[index - 1]) return -1;
        if (a->word[index - 1] > b->word[index - 1]) return 1;
    }
    return 0;
}

static void negate(wide_value *value)
{
    uint64_t carry = 1;
    for (size_t index = 0; index < 4; ++index) {
        uint64_t sum = (uint64_t)(UINT32_MAX - value->word[index]) + carry;
        value->word[index] = (uint32_t)sum;
        carry = sum >> 32;
    }
}

static uint32_t shift_left(wide_value *value, uint32_t bit)
{
    for (size_t index = 0; index < 4; ++index) {
        uint32_t next = value->word[index] >> 31;
        value->word[index] = (value->word[index] << 1) | bit;
        bit = next;
    }
    return bit;
}

static int add_sub(wide_value *out, const wide_value *a, const wide_value *b,
                   int subtract, int signed_value)
{
    uint64_t carry = 0;
    uint32_t left_sign = a->word[3] >> 31;
    uint32_t right_sign = b->word[3] >> 31;
    for (size_t index = 0; index < 4; ++index) {
        uint64_t left = a->word[index];
        uint64_t right = (uint64_t)b->word[index] + carry;
        uint64_t value = subtract ? left - right : left + right;
        out->word[index] = (uint32_t)value;
        /* Subtraction updates a remainder in place: use the pre-store limb. */
        carry = subtract ? left < right : value >> 32;
    }
    if (!signed_value) return carry != 0;
    uint32_t result_sign = out->word[3] >> 31;
    return (subtract ? left_sign != right_sign : left_sign == right_sign)
           && result_sign != left_sign;
}

static int multiply(wide_value *out, const wide_value *a, const wide_value *b)
{
    uint32_t product[8] = {0};
    for (size_t i = 0; i < 4; ++i) {
        uint64_t carry = 0;
        for (size_t j = 0; j < 4; ++j) {
            /* (2^32-1)^2 + two (2^32-1) terms fits exactly in 64 bits. */
            uint64_t value = (uint64_t)a->word[i] * b->word[j] + product[i + j] + carry;
            product[i + j] = (uint32_t)value;
            carry = value >> 32;
        }
        product[i + 4] = (uint32_t)carry;
    }
    for (size_t index = 0; index < 4; ++index) out->word[index] = product[index];
    return (product[4] | product[5] | product[6] | product[7]) != 0;
}

static int signed_magnitude_overflow(const wide_value *value, int negative)
{
    if (!negative) return (value->word[3] >> 31) != 0;
    if (value->word[3] > UINT32_C(0x80000000)) return 1;
    return value->word[3] == UINT32_C(0x80000000)
           && (value->word[0] | value->word[1] | value->word[2]) != 0;
}

static void divide(const wide_value *a, const wide_value *b,
                   wide_value *quotient, wide_value *remainder)
{
    for (size_t step = 128; step != 0; --step) {
        size_t bit = step - 1;
        uint32_t incoming = (a->word[bit / 32] >> (bit % 32)) & 1U;
        uint32_t carry = shift_left(remainder, incoming);
        if (carry || compare(remainder, b) >= 0) {
            (void)add_sub(remainder, remainder, b, 1, 0);
            quotient->word[bit / 32] |= UINT32_C(1) << (bit % 32);
        }
    }
}

static int division_overflow(const wide_value *a, const wide_value *b)
{
    return a->word[3] == UINT32_C(0x80000000)
           && (a->word[0] | a->word[1] | a->word[2]) == 0
           && b->word[0] == UINT32_MAX && b->word[1] == UINT32_MAX
           && b->word[2] == UINT32_MAX && b->word[3] == UINT32_MAX;
}

static int calculate(uint32_t operation, int signed_value,
                     wide_value a, wide_value b, wide_value *out)
{
    if (operation == CAVO_WIDE_ADD || operation == CAVO_WIDE_SUB)
        return add_sub(out, &a, &b, operation == CAVO_WIDE_SUB, signed_value);
    if (operation > CAVO_WIDE_REM) return 1;
    if (operation != CAVO_WIDE_MUL
        && (is_zero(&b) || (signed_value && division_overflow(&a, &b)))) return 1;
    int negative_a = signed_value && (a.word[3] >> 31) != 0;
    int negative_b = signed_value && (b.word[3] >> 31) != 0;
    if (negative_a) negate(&a);
    if (negative_b) negate(&b);
    if (operation == CAVO_WIDE_MUL) {
        int negative = negative_a != negative_b;
        int overflow = multiply(out, &a, &b);
        if (signed_value) overflow |= signed_magnitude_overflow(out, negative);
        if (negative) negate(out);
        return overflow;
    }
    wide_value quotient = {{0}}, remainder = {{0}};
    divide(&a, &b, &quotient, &remainder);
    *out = operation == CAVO_WIDE_DIV ? quotient : remainder;
    if (operation == CAVO_WIDE_DIV ? negative_a != negative_b : negative_a) negate(out);
    return 0;
}

int32_t cavo_rt_wide_binary(uint32_t operation, uint32_t signed_value,
    uint64_t left_low, uint64_t left_high, uint64_t right_low, uint64_t right_high,
    uint64_t *low, uint64_t *high)
{
    if (low == NULL || high == NULL) return 1;
    wide_value out = {{0}};
    int status = calculate(operation, signed_value != 0,
                           words(left_low, left_high), words(right_low, right_high), &out);
    *low = (uint64_t)out.word[0] | (uint64_t)out.word[1] << 32;
    *high = (uint64_t)out.word[2] | (uint64_t)out.word[3] << 32;
    return status;
}

int32_t cavo_rt_wide_compare(uint32_t signed_value,
    uint64_t left_low, uint64_t left_high, uint64_t right_low, uint64_t right_high)
{
    wide_value a = words(left_low, left_high), b = words(right_low, right_high);
    if (signed_value && ((a.word[3] ^ b.word[3]) >> 31) != 0)
        return (a.word[3] >> 31) ? -1 : 1;
    return compare(&a, &b);
}
