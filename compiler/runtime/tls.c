#define _POSIX_C_SOURCE 200809L
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#endif
#include "cavo.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Matches the compiler's eight-byte job slots. Buffer loans last through the
 * LLAM blocking acknowledgement. The native session never retains them. */
struct tls_open_job {
    const char *first;
    uint64_t first_len;
    const char *second;
    uint64_t second_len;
    uint64_t owner;
    uint64_t *result;
    uint32_t flags;
};

struct tls_io_job {
    uint64_t session;
    void *data;
    uint64_t len;
    uint64_t start;
    uint64_t *used;
    uint32_t action;
};

_Static_assert(offsetof(struct tls_open_job, flags) == 48, "TLS open job layout");
_Static_assert(offsetof(struct tls_io_job, action) == 40, "TLS I/O job layout");

enum tls_status {
    TLS_OK = 0, TLS_WANT_INPUT = -10, TLS_WANT_OUTPUT = -11, TLS_CLOSE = -12,
    TLS_NO_BACKEND = -13, TLS_CONFIG = -14, TLS_VERIFY = -15, TLS_PROTOCOL = -16,
    TLS_ALLOCATION = -17,
};

enum { TLS_CLIENT_CTX, TLS_SERVER_CTX, TLS_CLIENT_SESSION, TLS_SERVER_SESSION, TLS_HTTP11 = 4 };
enum { TLS_PLAINTEXT, TLS_CIPHERTEXT, TLS_HANDSHAKE, TLS_CLOSE_NOTIFY };

#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <wchar.h>
#else
#include <arpa/inet.h>
#include <dlfcn.h>
#include <pthread.h>
#include <unistd.h>
#endif
#include <stdlib.h>
#include <string.h>

/* OpenSSL 3's public C ABI. Resolve it on first TLS use so that Cavo and plain
 * HTTP builds do not require OpenSSL headers or a load-time libssl dependency. */
typedef struct ssl_method_st SSL_METHOD;
typedef struct ssl_ctx_st SSL_CTX;
typedef struct ssl_st SSL;
typedef struct bio_st BIO;
typedef struct x509_store_ctx_st X509_STORE_CTX;
typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;
typedef int (*verify_cb)(int, X509_STORE_CTX *);
typedef int (*password_cb)(char *, int, int, void *);
typedef int (*alpn_cb)(SSL *, const unsigned char **, unsigned char *,
                       const unsigned char *, unsigned int, void *);

#define TLS_OPENSSL_SYMBOLS(X) \
    X(unsigned int, OPENSSL_version_major, (void)) \
    X(const SSL_METHOD *, TLS_method, (void)) \
    X(SSL_CTX *, SSL_CTX_new, (const SSL_METHOD *)) \
    X(void, SSL_CTX_free, (SSL_CTX *)) \
    X(long, SSL_CTX_ctrl, (SSL_CTX *, int, long, void *)) \
    X(uint64_t, SSL_CTX_set_options, (SSL_CTX *, uint64_t)) \
    X(void, SSL_CTX_set_verify, (SSL_CTX *, int, verify_cb)) \
    X(int, SSL_CTX_set_default_verify_paths, (SSL_CTX *)) \
    X(int, SSL_CTX_load_verify_locations, (SSL_CTX *, const char *, const char *)) \
    X(int, SSL_CTX_use_certificate_chain_file, (SSL_CTX *, const char *)) \
    X(int, SSL_CTX_use_PrivateKey_file, (SSL_CTX *, const char *, int)) \
    X(int, SSL_CTX_check_private_key, (const SSL_CTX *)) \
    X(void, SSL_CTX_set_default_passwd_cb, (SSL_CTX *, password_cb)) \
    X(void, SSL_CTX_set_alpn_select_cb, (SSL_CTX *, alpn_cb, void *)) \
    X(SSL *, SSL_new, (SSL_CTX *)) \
    X(void, SSL_free, (SSL *)) \
    X(void, SSL_set_connect_state, (SSL *)) \
    X(void, SSL_set_accept_state, (SSL *)) \
    X(X509_VERIFY_PARAM *, SSL_get0_param, (SSL *)) \
    X(int, X509_VERIFY_PARAM_set1_ip_asc, (X509_VERIFY_PARAM *, const char *)) \
    X(int, SSL_set1_host, (SSL *, const char *)) \
    X(void, SSL_set_hostflags, (SSL *, unsigned int)) \
    X(long, SSL_ctrl, (SSL *, int, long, void *)) \
    X(int, SSL_set_alpn_protos, (SSL *, const unsigned char *, unsigned int)) \
    X(void, SSL_set_bio, (SSL *, BIO *, BIO *)) \
    X(int, SSL_do_handshake, (SSL *)) \
    X(int, SSL_read_ex, (SSL *, void *, size_t, size_t *)) \
    X(int, SSL_write_ex, (SSL *, const void *, size_t, size_t *)) \
    X(int, SSL_shutdown, (SSL *)) \
    X(int, SSL_get_error, (const SSL *, int)) \
    X(long, SSL_get_verify_result, (const SSL *)) \
    X(int, BIO_new_bio_pair, (BIO **, size_t, BIO **, size_t)) \
    X(int, BIO_read_ex, (BIO *, void *, size_t, size_t *)) \
    X(int, BIO_write_ex, (BIO *, const void *, size_t, size_t *)) \
    X(long, BIO_ctrl, (BIO *, int, long, void *)) \
    X(int, BIO_free, (BIO *)) \
    X(void, ERR_clear_error, (void))

#define TLS_DECLARE(result, name, args) result (*name) args;
static struct openssl_api { TLS_OPENSSL_SYMBOLS(TLS_DECLARE) } openssl;
#undef TLS_DECLARE

enum {
    TLS_CTX_MIN_VERSION = 123, TLS_VERSION_12 = 0x0303, TLS_CTX_MAX_CERT_LIST = 51,
    TLS_SSL_SNI = 55, TLS_BIO_PENDING = 10, TLS_FILE_PEM = 1, TLS_VERIFY_PEER = 1,
    TLS_HOST_NO_PARTIAL_WILDCARDS = 4, TLS_HOST_SAN_ONLY = 0x20,
    TLS_SSL_WANT_READ = 2, TLS_SSL_WANT_WRITE = 3, TLS_SSL_ZERO_RETURN = 6,
    TLS_RECORD_SIZE = 16384, TLS_BIO_SIZE = 32768, TLS_PATH_LIMIT = 4096,
};
static const uint64_t tls_no_compression = UINT64_C(1) << 17;
static const uint64_t tls_no_renegotiation = UINT64_C(1) << 30;
static const unsigned char http11[] = {8, 'h', 't', 't', 'p', '/', '1', '.', '1'};

struct tls_session { SSL *ssl; BIO *peer; };
static bool tls_available;

#if defined(_WIN32)
typedef struct { HMODULE ssl, crypto; } TlsLibrary;
static INIT_ONCE tls_once = INIT_ONCE_STATIC_INIT;

static void *ssl_symbol(TlsLibrary library, const char *name)
{
    FARPROC symbol = GetProcAddress(library.ssl, name);
    if (symbol == NULL) symbol = GetProcAddress(library.crypto, name);
    void *address;
    _Static_assert(sizeof address == sizeof symbol, "unexpected Windows pointer size");
    memcpy(&address, &symbol, sizeof address);
    return address;
}
#else
typedef void *TlsLibrary;
static pthread_once_t tls_once = PTHREAD_ONCE_INIT;

static void *ssl_symbol(TlsLibrary library, const char *name) { return dlsym(library, name); }
#endif

static bool resolve_ssl(TlsLibrary library)
{
#define TLS_RESOLVE(result, name, args) do { \
        void *address = ssl_symbol(library, #name); \
        if (address == NULL) return false; \
        _Static_assert(sizeof openssl.name == sizeof address, "unexpected native pointer size"); \
        memcpy(&openssl.name, &address, sizeof address); \
    } while (0);
    TLS_OPENSSL_SYMBOLS(TLS_RESOLVE)
#undef TLS_RESOLVE
    return openssl.OPENSSL_version_major() == 3;
}

#if defined(_WIN32)
static HMODULE load_crypto(HMODULE ssl)
{
    wchar_t path[TLS_PATH_LIMIT];
    DWORD length = GetModuleFileNameW(ssl, path, TLS_PATH_LIMIT);
    if (length == 0 || length >= TLS_PATH_LIMIT) return NULL;
    wchar_t *base = wcsrchr(path, L'\\');
    if (base == NULL) return NULL;
    static const wchar_t name[] = L"libcrypto-3-x64.dll";
    if ((size_t)(base + 1 - path) + sizeof name / sizeof name[0] > TLS_PATH_LIMIT) return NULL;
    memcpy(base + 1, name, sizeof name);
    return LoadLibraryExW(path, NULL, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
}

static bool load_ssl(const wchar_t *path, DWORD search)
{
    HMODULE ssl = LoadLibraryExW(path, NULL, search);
    if (ssl == NULL) return false;
    HMODULE crypto = load_crypto(ssl);
    if (crypto != NULL) {
        if (GetModuleHandleW(L"libcrypto-3-x64.dll") == crypto &&
            resolve_ssl((TlsLibrary){.ssl = ssl, .crypto = crypto})) return true;
        FreeLibrary(crypto);
    }
    FreeLibrary(ssl);
    return false;
}

static bool rooted_path(const wchar_t *path, DWORD length)
{
    // An extended-length path may still name a local drive.
    if (length >= 4 && path[0] == L'\\' && path[1] == L'\\' && path[2] == L'?' && path[3] == L'\\') {
        path += 4;
        length -= 4;
    }
    if (length < 3 || path[1] != L':' || path[2] != L'\\') return false;
    wchar_t drive = path[0];
    if (!((drive >= L'A' && drive <= L'Z') || (drive >= L'a' && drive <= L'z'))) return false;
    wchar_t root[] = {drive, L':', L'\\', L'\0'};
    return GetDriveTypeW(root) != DRIVE_REMOTE;
}

static BOOL CALLBACK init_ssl(PINIT_ONCE once, void *param, void **context)
{
    (void)once; (void)param; (void)context;
    wchar_t path[TLS_PATH_LIMIT];
    DWORD count = GetEnvironmentVariableW(L"CAVO_OPENSSL_LIBRARY", path, TLS_PATH_LIMIT);
    if (count >= TLS_PATH_LIMIT) return TRUE;
    if (count != 0) {
        // LoadLibraryExW expects Win32 separators in absolute paths.
        for (DWORD i = 0; i < count; ++i) {
            if (path[i] == L'/') path[i] = L'\\';
        }
        tls_available = rooted_path(path, count) &&
            load_ssl(path, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
    } else {
        tls_available = load_ssl(L"libssl-3-x64.dll",
                                 LOAD_LIBRARY_SEARCH_APPLICATION_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
    }
    return TRUE;
}
#else
static bool load_ssl(const char *path)
{
    void *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (library == NULL) return false;
    if (resolve_ssl(library)) return true; /* Keep the provider loaded for live sessions. */
    dlclose(library);
    return false;
}
static void init_ssl(void)
{
#if defined(__linux__)
    const char *override = secure_getenv("CAVO_OPENSSL_LIBRARY");
#else
    const char *override = issetugid() ? NULL : getenv("CAVO_OPENSSL_LIBRARY");
#endif
    if (override != NULL && override[0] != '\0') {
        tls_available = override[0] == '/' && load_ssl(override);
        return;
    }
#if defined(__APPLE__)
    const char *paths[] = {"/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib",
                           "/usr/local/opt/openssl@3/lib/libssl.3.dylib", "/opt/local/lib/libssl.3.dylib"};
#else
    const char *paths[] = {"libssl.so.3"};
#endif
    for (size_t i = 0; i < sizeof paths / sizeof paths[0]; ++i) {
        if (load_ssl(paths[i])) { tls_available = true; return; }
    }
}
#endif

static bool copy_text(char *output, size_t capacity, const char *input, uint64_t length)
{
    if (length >= capacity || (length != 0 && (input == NULL || memchr(input, 0, (size_t)length)))) {
        return false;
    }
    if (length != 0) memcpy(output, input, (size_t)length);
    output[length] = '\0';
    return true;
}

static int no_password(char *buffer, int size, int mode, void *argument)
{
    (void)buffer; (void)size; (void)mode; (void)argument;
    return 0;
}

static int select_http11(SSL *ssl, const unsigned char **output, unsigned char *length,
                         const unsigned char *input, unsigned int total, void *argument)
{
    (void)ssl; (void)argument;
    while (total != 0) {
        unsigned int size = *input++;
        --total;
        if (size == 0 || size > total) break;
        if (size == http11[0] && memcmp(input, http11 + 1, size) == 0) {
            *output = input;
            *length = (unsigned char)size;
            return 0; /* SSL_TLSEXT_ERR_OK */
        }
        input += size;
        total -= size;
    }
    return 2; /* SSL_TLSEXT_ERR_ALERT_FATAL */
}

static bool configure_context(SSL_CTX *ctx, const struct tls_open_job *job, bool server)
{
    char first[TLS_PATH_LIMIT], second[TLS_PATH_LIMIT];
    if (!copy_text(first, sizeof first, job->first, job->first_len) ||
        !copy_text(second, sizeof second, job->second, job->second_len) ||
        openssl.SSL_CTX_ctrl(ctx, TLS_CTX_MIN_VERSION, TLS_VERSION_12, NULL) != 1) return false;
    openssl.SSL_CTX_set_options(ctx, tls_no_renegotiation | tls_no_compression);
    openssl.SSL_CTX_ctrl(ctx, TLS_CTX_MAX_CERT_LIST, 128 * 1024, NULL);
    if (!server) {
        openssl.SSL_CTX_set_verify(ctx, TLS_VERIFY_PEER, NULL);
        return (first[0] == '\0' ? openssl.SSL_CTX_set_default_verify_paths(ctx) :
                openssl.SSL_CTX_load_verify_locations(ctx, first, NULL)) == 1;
    }
    if (job->flags & TLS_HTTP11) openssl.SSL_CTX_set_alpn_select_cb(ctx, select_http11, NULL);
    openssl.SSL_CTX_set_default_passwd_cb(ctx, no_password);
    return first[0] != '\0' && second[0] != '\0' &&
           openssl.SSL_CTX_use_certificate_chain_file(ctx, first) == 1 &&
           openssl.SSL_CTX_use_PrivateKey_file(ctx, second, TLS_FILE_PEM) == 1 &&
           openssl.SSL_CTX_check_private_key(ctx) == 1;
}

static bool configure_peer(SSL *ssl, const struct tls_open_job *job)
{
    char host[256];
    unsigned char octets[16];
    if (job->first_len == 0 || !copy_text(host, sizeof host, job->first, job->first_len)) return false;
    if ((job->flags & TLS_HTTP11) && openssl.SSL_set_alpn_protos(ssl, http11, sizeof http11) != 0) {
        return false;
    }
    if (inet_pton(AF_INET, host, octets) == 1 || inet_pton(AF_INET6, host, octets) == 1) {
        return openssl.X509_VERIFY_PARAM_set1_ip_asc(openssl.SSL_get0_param(ssl), host) == 1;
    }
    openssl.SSL_set_hostflags(ssl, TLS_HOST_NO_PARTIAL_WILDCARDS | TLS_HOST_SAN_ONLY);
    return openssl.SSL_set1_host(ssl, host) == 1 && openssl.SSL_ctrl(ssl, TLS_SSL_SNI, 0, host) == 1;
}

static int32_t open_context(const struct tls_open_job *job, bool server)
{
    SSL_CTX *ctx = openssl.SSL_CTX_new(openssl.TLS_method());
    if (ctx == NULL) return TLS_ALLOCATION;
    if (!configure_context(ctx, job, server)) {
        openssl.SSL_CTX_free(ctx);
        return TLS_CONFIG;
    }
    *job->result = (uint64_t)(uintptr_t)ctx;
    return TLS_OK;
}

static int32_t open_session(const struct tls_open_job *job, bool server)
{
    if (job->owner == 0) return TLS_CONFIG;
    SSL *ssl = openssl.SSL_new((SSL_CTX *)(uintptr_t)job->owner);
    if (ssl == NULL) return TLS_ALLOCATION;
    if (server) openssl.SSL_set_accept_state(ssl);
    else openssl.SSL_set_connect_state(ssl);
    if (!server && !configure_peer(ssl, job)) {
        openssl.SSL_free(ssl);
        return TLS_CONFIG;
    }
    BIO *engine = NULL;
    struct tls_session *session = calloc(1, sizeof *session);
    if (session == NULL ||
        openssl.BIO_new_bio_pair(&engine, TLS_BIO_SIZE, &session->peer, TLS_BIO_SIZE) != 1) {
        free(session);
        openssl.SSL_free(ssl);
        return TLS_ALLOCATION;
    }
    openssl.SSL_set_bio(ssl, engine, engine); /* SSL owns this endpoint. */
    session->ssl = ssl;
    *job->result = (uint64_t)(uintptr_t)session;
    return TLS_OK;
}

int32_t cavo_rt_tls_open(const void *argument)
{
    const struct tls_open_job *job = argument;
    *job->result = 0;
#if defined(_WIN32)
    if (!InitOnceExecuteOnce(&tls_once, init_ssl, NULL, NULL)) return TLS_NO_BACKEND;
#else
    pthread_once(&tls_once, init_ssl);
#endif
    if (!tls_available) return TLS_NO_BACKEND;
    openssl.ERR_clear_error();
    switch (job->flags & 3u) {
    case TLS_CLIENT_CTX: return open_context(job, false);
    case TLS_SERVER_CTX: return open_context(job, true);
    case TLS_CLIENT_SESSION: return open_session(job, false);
    default: return open_session(job, true);
    }
}

static int32_t ssl_status(SSL *ssl, int result)
{
    if (result == 1) return TLS_OK;
    /* SSL_get_error must observe the operation on the same OS thread. */
    int status = openssl.SSL_get_error(ssl, result);
    if (status == TLS_SSL_WANT_READ) return TLS_WANT_INPUT;
    if (status == TLS_SSL_WANT_WRITE) return TLS_WANT_OUTPUT;
    if (status == TLS_SSL_ZERO_RETURN) return TLS_CLOSE;
    if (openssl.SSL_get_verify_result(ssl) != 0) return TLS_VERIFY;
    return TLS_PROTOCOL;
}

int32_t cavo_rt_tls_read(const void *argument)
{
    const struct tls_io_job *job = argument;
    struct tls_session *session = (struct tls_session *)(uintptr_t)job->session;
    *job->used = 0;
    if (session == NULL || job->start > job->len) return TLS_CONFIG;
    openssl.ERR_clear_error();
    if (job->action == TLS_HANDSHAKE) return ssl_status(session->ssl, openssl.SSL_do_handshake(session->ssl));
    if (job->action == TLS_CLOSE_NOTIFY) {
        int result = openssl.SSL_shutdown(session->ssl);
        return result == 0 ? TLS_OK : ssl_status(session->ssl, result);
    }
    size_t room = (size_t)(job->len - job->start), count = 0;
    if (room > TLS_RECORD_SIZE) room = TLS_RECORD_SIZE;
    if (room == 0) return TLS_OK;
    void *output = (unsigned char *)job->data + job->start;
    if (job->action == TLS_CIPHERTEXT) {
        if (openssl.BIO_ctrl(session->peer, TLS_BIO_PENDING, 0, NULL) == 0) return TLS_OK;
        if (openssl.BIO_read_ex(session->peer, output, room, &count) != 1) return TLS_PROTOCOL;
    } else {
        int result = openssl.SSL_read_ex(session->ssl, output, room, &count);
        if (result != 1) return ssl_status(session->ssl, result);
    }
    *job->used = count;
    return TLS_OK;
}

int32_t cavo_rt_tls_write(const void *argument)
{
    const struct tls_io_job *job = argument;
    struct tls_session *session = (struct tls_session *)(uintptr_t)job->session;
    *job->used = 0;
    if (session == NULL) return TLS_CONFIG;
    size_t length = (size_t)job->len, count = 0;
    openssl.ERR_clear_error();
    if (job->action == TLS_CIPHERTEXT) {
        if (length > TLS_RECORD_SIZE ||
            openssl.BIO_write_ex(session->peer, job->data, length, &count) != 1 ||
            count != length) return TLS_PROTOCOL;
    } else {
        if (length > TLS_RECORD_SIZE) length = TLS_RECORD_SIZE;
        int result = openssl.SSL_write_ex(session->ssl, job->data, length, &count);
        if (result != 1) return ssl_status(session->ssl, result);
    }
    *job->used = count;
    return TLS_OK;
}

void cavo_rt_tls_free(uint64_t handle, uint32_t session)
{
    if (handle == 0) return;
    if (session == 0) {
        openssl.SSL_CTX_free((SSL_CTX *)(uintptr_t)handle);
    } else {
        struct tls_session *owned = (struct tls_session *)(uintptr_t)handle;
        openssl.SSL_free(owned->ssl);
        openssl.BIO_free(owned->peer);
        free(owned);
    }
}
#if defined(CAVO_WITH_LLAM)
void cavo_rt_tls_discard_open(const void *argument)
{
    const struct tls_open_job *job = argument;
    cavo_rt_tls_free(*job->result, (job->flags & 2u) != 0);
    *job->result = 0;
}

static void *tls_open_callback(void *job) { return (void *)(intptr_t)cavo_rt_tls_open(job); }
static void *tls_read_callback(void *job) { return (void *)(intptr_t)cavo_rt_tls_read(job); }
static void *tls_write_callback(void *job) { return (void *)(intptr_t)cavo_rt_tls_write(job); }

void *cavo_rt_tls_callback(int32_t operation)
{
    switch (operation) {
    case 0: return (void *)tls_open_callback;
    case 1: return (void *)tls_read_callback;
    default: return (void *)tls_write_callback;
    }
}
#endif
