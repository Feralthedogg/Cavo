#ifndef CAVO_RUNTIME_H
#define CAVO_RUNTIME_H
#include <stddef.h>
#include <stdint.h>

/* The host owns this cell until the LLAM task is joined, not merely ready.
 * Status: 0 completed, 1 panicked, 2 cancelled. The entry takes no Cavo args. */
typedef struct cavo_result {
    int32_t status;
    int32_t exit_code;
} cavo_result;

void cavo_program_entry(void *result);
void *cavo_rt_allocate(uint64_t count, uint64_t size, uint64_t alignment);
void cavo_rt_free(void *pointer);
void *cavo_rt_resize_bytes(void *pointer, uint64_t bytes);
/* Internal context ABI v2 begins with the atomic uint32_t cancellation word.
 * Extended contexts reserve 32 bytes for task-owned locals/deadline/domain.
 * All generated workers use v2; root code without local state still uses NULL.
 * Poll never parks. Status: 0 running, 2 deliver cancellation; other errors abort. */
int32_t cavo_rt_task_poll(void *context);
static inline uint64_t cavo_task_deadline(const void *context)
{
    return context == NULL ? UINT64_MAX : *(const uint64_t *)((const unsigned char *)context + 16);
}
int32_t cavo_rt_spawn_retry_errno(void);
void cavo_rt_channel_set_processors(uint32_t processors);
void cavo_rt_panic(const char *message, uint64_t length, const char *location);
_Noreturn void cavo_rt_abort(void);

/* Compiler-owned bounded arithmetic leaves: no allocation, TLS, callbacks,
 * parking or retained pointers. Outputs name two writable uint64_t cells.
 * Add/sub/mul always produce wrapped bits; status 1 requests a fatal check.
 * Division status 1 means zero divisor or signed MIN/-1. */
enum cavo_wide_operation {
    CAVO_WIDE_ADD = 0, CAVO_WIDE_SUB = 1, CAVO_WIDE_MUL = 2,
    CAVO_WIDE_DIV = 3, CAVO_WIDE_REM = 4
};
int32_t cavo_rt_wide_binary(uint32_t operation, uint32_t signed_value,
    uint64_t left_low, uint64_t left_high, uint64_t right_low, uint64_t right_high,
    uint64_t *low, uint64_t *high);
int32_t cavo_rt_wide_compare(uint32_t signed_value,
    uint64_t left_low, uint64_t left_high, uint64_t right_low, uint64_t right_high);

/* Stdio initialization/finalization belongs to the native host, outside tasks.
 * The shared managed mutex lives until all tasks and borrowed I/O have ended. */
int32_t cavo_rt_io_initialize(void *runtime);
int32_t cavo_rt_io_finalize(void);
void *cavo_rt_io_mutex(void);
void *cavo_rt_io_handle(int32_t stream);
int32_t cavo_rt_io_validate(int32_t stream, uint64_t length, int32_t newline);
/* A borrowed byte view may only expose its validated prefix. */
int32_t cavo_rt_io_validate_prefix(uint64_t length, uint64_t available);
/* Call immediately after a failed LLAM I/O operation in a fresh native
 * activation. Return numeric task-local errno, never a retained TLS address.
 * Zero-byte writes map to EIO. Guards and task switches preserve errno. */
int32_t cavo_rt_io_error(int64_t result);
/* 1 retry (EINTR/would-block), 2 cancellation/deadline, 0 permanent error. */
int32_t cavo_rt_io_error_kind(int32_t error);
/* buffer has at least 32 writable bytes; returns at most 20 ASCII bytes. */
uint64_t cavo_rt_format_i64(int64_t value, void *buffer);
/* Decimal conversion uses at most 40 bytes and no allocation, locale or TLS.
 * low/high contain the integer bits; signed_value is 0 for u128 or 1 for i128.
 * A short output returns 0 before writing any byte. */
uint64_t cavo_rt_format_128(void *buffer, uint64_t capacity, uint64_t low,
                            uint64_t high, int32_t signed_value);

enum {
    CAVO_FORMAT_SCRATCH = 1536, CAVO_FORMAT_PAD = 64,
    CAVO_FORMAT_WIDTH = 4096, CAVO_FORMAT_PRECISION = 1024,
    CAVO_FMT_ALIGN_MASK = 3, CAVO_FMT_SIGN_SHIFT = 2,
    CAVO_FMT_ALTERNATE = 16, CAVO_FMT_ZERO = 32, CAVO_FMT_KIND_SHIFT = 8
};
enum cavo_format_kind {
    CAVO_FMT_DEFAULT, CAVO_FMT_DECIMAL, CAVO_FMT_HEX, CAVO_FMT_UPPER_HEX,
    CAVO_FMT_BINARY, CAVO_FMT_OCTAL, CAVO_FMT_FIXED, CAVO_FMT_UPPER_FIXED,
    CAVO_FMT_EXPONENT, CAVO_FMT_UPPER_EXPONENT, CAVO_FMT_GENERAL,
    CAVO_FMT_UPPER_GENERAL, CAVO_FMT_STRING, CAVO_FMT_DEBUG
};
enum cavo_format_value_kind {
    CAVO_FMT_TEXT, CAVO_FMT_SIGNED, CAVO_FMT_UNSIGNED, CAVO_FMT_BOOLEAN,
    CAVO_FMT_FLOAT32, CAVO_FMT_FLOAT64, CAVO_FMT_CHARACTER
};
/* Canonical helper ABI, independent of source record packing and enum tags.
 * precision == 0 is unspecified; n+1 encodes an explicit precision n. */
typedef struct {
    uint64_t options;
    uint32_t fill;
    uint64_t width;
    uint64_t precision;
} cavo_format_spec;
typedef struct {
    uint64_t low, high;
    const unsigned char *text;
    uint64_t length;
    uint32_t kind;
} cavo_format_value;
typedef struct {
    uint64_t length, prefix, before, zeroes, after, fill_length, total;
} cavo_format_plan;

int32_t cavo_rt_format_prepare(const cavo_format_value *value,
                              const cavo_format_spec *spec, void *scratch,
                              uint64_t capacity, cavo_format_plan *plan);
uint64_t cavo_rt_float_text(uint64_t bits, uint32_t width,
                           const cavo_format_spec *spec, void *buffer,
                           uint64_t capacity);
/* Synchronous implementation for Runtime::None only. written is valid,
 * aligned uint64_t storage, initialized even on failure. */
int32_t cavo_rt_io_write_sync(int32_t stream, const void *data, uint64_t length,
                            int32_t newline, uint64_t *written);
/* Native-mode formatted output shares the same mutex with write_sync. These
 * functions may block and must never be called by managed foreign-fast code. */
int32_t cavo_rt_io_lock_sync(void);
int32_t cavo_rt_io_unlock_sync(void);
int64_t cavo_rt_io_write_chunk_sync(int32_t stream, const void *data, uint64_t length);
/* Bounded error-code lookup: 0 invalid format, 1 byte-count overflow. */
int32_t cavo_rt_io_format_error(int32_t kind);

/* Host process arguments published once by main() before any task starts. */
void cavo_rt_env_init(int argc, char **argv);
uint64_t cavo_rt_env_argc(void);
int32_t cavo_rt_env_arg_len(uint64_t index, uint64_t *out_len);
int32_t cavo_rt_env_arg_copy(uint64_t index, void *dst, uint64_t cap, uint64_t *out_len);

/* System I/O runtime leaves (compiler/runtime/sys_io.c). */
int32_t cavo_rt_env_var_len(const char *name, uint64_t name_len, uint64_t *out_len);
int32_t cavo_rt_env_var_copy(const char *name, uint64_t name_len, void *dst,
                             uint64_t cap, uint64_t *out_len);
int32_t cavo_rt_sys_prepare_path(const char *path, uint64_t len, char *out, uint64_t cap);
int32_t cavo_rt_sys_open_flags(int32_t mode);
int32_t cavo_rt_sys_errno(void);
int32_t cavo_rt_sys_error_kind(int32_t error, int32_t has_deadline);
int32_t cavo_rt_sys_is_timeout(int32_t error);
int32_t cavo_rt_sys_net_disconnected(int32_t error);
int32_t cavo_rt_sys_net_transient_accept(int32_t error);
int32_t cavo_rt_tls_open(const void *job);
int32_t cavo_rt_tls_read(const void *job);
int32_t cavo_rt_tls_write(const void *job);
void cavo_rt_tls_free(uint64_t handle, uint32_t session);
void *cavo_rt_tls_callback(int32_t operation);
int32_t cavo_rt_sys_hash_seed(void *first, void *second);
void cavo_rt_sys_unpack_stat(const void *stat_buf, uint64_t *out_size, uint32_t *out_kind);
int32_t cavo_rt_sys_read_sync(int64_t fd, void *buf, uint64_t len, int32_t has_deadline,
                              uint64_t deadline_ns, uint64_t *out_n);
int32_t cavo_rt_sys_write_sync(int64_t fd, const void *buf, uint64_t len, int32_t has_deadline,
                               uint64_t deadline_ns, uint64_t *out_n);
#if !defined(_WIN32)
int32_t cavo_rt_sys_net_write_sync(int64_t fd, const void *buf, uint64_t len, int32_t has_deadline,
                                   uint64_t deadline_ns, uint64_t *out_n);
#endif
int32_t cavo_rt_sys_close_sync(int64_t fd);
int32_t cavo_rt_sys_close_file_sync(int64_t fd);
int32_t cavo_rt_sys_fs_open_sync(const char *cpath, int32_t mode, int64_t *out_handle);
int32_t cavo_rt_sys_fs_stat_sync(const char *cpath, uint64_t *out_size, uint32_t *out_kind);
int32_t cavo_rt_sys_fs_remove(const char *cpath);
int32_t cavo_rt_sys_fs_sync(int64_t fd);
int32_t cavo_rt_sys_fs_control(const void *arg);
int32_t cavo_rt_sys_fs_read_at(const void *arg);
int32_t cavo_rt_sys_fs_write_at(const void *arg);
int32_t cavo_rt_sys_fs_rename(const void *arg);
int32_t cavo_rt_sys_fs_sync_dir(const void *arg);
int32_t cavo_rt_sys_fs_create_dir(const void *arg);
int32_t cavo_rt_sys_fs_read_dir(const void *arg);
int32_t cavo_rt_sys_net_resolve(const void *arg);
int32_t cavo_rt_sys_process_status(const void *arg);
int32_t cavo_rt_sys_process_output(const void *arg);
void *cavo_rt_sys_blocking_cb(int32_t op);
int32_t cavo_rt_sys_net_bind(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                           uint32_t scope, int64_t *out_handle);
int32_t cavo_rt_sys_net_local_port(int64_t fd, uint16_t *out_port);
#if defined(_WIN32)
typedef int64_t cavo_socket_t;
#else
typedef int32_t cavo_socket_t;
#endif
void cavo_rt_sys_net_configure_stream(cavo_socket_t fd);
int32_t cavo_rt_sys_net_set_nonblocking(cavo_socket_t fd);
int32_t cavo_rt_sys_net_prepare_connect(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                                       uint32_t scope, void *addr_buf, uint32_t *addr_len,
                                       cavo_socket_t *fd_out);
int32_t cavo_rt_sys_net_accept_sync(int64_t listener, uint64_t deadline, int64_t *out_stream);
int32_t cavo_rt_sys_net_connect_sync(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                                   uint32_t scope, uint64_t deadline, int64_t *out_stream);
int32_t cavo_rt_sys_net_control(int64_t fd, int32_t operation, int32_t value);
int32_t cavo_rt_sys_udp_bind(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                            uint32_t scope, int64_t *out_handle);
int32_t cavo_rt_sys_udp_encode(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                              uint32_t scope, void *endpoint, uint32_t *length);
int32_t cavo_rt_sys_udp_decode(const void *endpoint, uint32_t length, uint8_t *out, uint64_t capacity);
int64_t cavo_rt_sys_udp_send_sync(cavo_socket_t fd, const void *data, uint64_t size, int32_t flags,
                                 const void *address, uint32_t length);
int64_t cavo_rt_sys_udp_recv_sync(cavo_socket_t fd, void *data, uint64_t size, int32_t flags,
                                 void *address, uint32_t *length);
#endif
