static INIT_ONCE winsock_once = INIT_ONCE_STATIC_INIT;
static int winsock_status;

static BOOL CALLBACK start_winsock(PINIT_ONCE once, void *param, void **ctx)
{
    (void)once; (void)param; (void)ctx;
    WSADATA info;
    winsock_status = WSAStartup(MAKEWORD(2, 2), &info);
    return TRUE;
}

static int use_winsock(void)
{
    if (!InitOnceExecuteOnce(&winsock_once, start_winsock, NULL, NULL)) return EIO;
    return winsock_status == 0 ? 0 : win_socket_error(winsock_status);
}

static int win_socket_error(int error)
{
    switch (error) {
    case WSAEINTR: return EINTR;
    case WSAEWOULDBLOCK: return EAGAIN;
    case WSAETIMEDOUT: return ETIMEDOUT;
    case WSAEACCES: return EACCES;
    case WSAEINVAL: return EINVAL;
    case WSAENOTSOCK: return EBADF;
    case WSAECONNREFUSED: return ECONNREFUSED;
    case WSAECONNRESET: return ECONNRESET;
    case WSAECONNABORTED: return ECONNABORTED;
    case WSAEMFILE: return EMFILE;
    case WSAENOBUFS: return ENOBUFS;
    case WSAENOTCONN: return ENOTCONN;
    case WSAESHUTDOWN: return EPIPE;
    case WSAEADDRINUSE: return EADDRINUSE;
    case WSAEADDRNOTAVAIL: return EADDRNOTAVAIL;
    case WSAEAFNOSUPPORT: return EAFNOSUPPORT;
    case WSAENETUNREACH: return ENETUNREACH;
    case WSAEMSGSIZE: return EMSGSIZE;
    default: return EIO;
    }
}

static uint64_t win_socket_clock(void)
{
#if defined(CAVO_WITH_LLAM)
    return llam_now_ns();
#else
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0 || now.tv_sec < 0 ||
        (uint64_t)now.tv_sec > (UINT64_MAX - (uint64_t)now.tv_nsec) / UINT64_C(1000000000))
        return UINT64_MAX;
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
#endif
}

static int win_wait_socket(SOCKET socket, short events, uint64_t deadline)
{
    for (;;) {
        int timeout = -1;
        if (deadline != UINT64_MAX) {
            uint64_t now = win_socket_clock();
            if (deadline <= now) return ETIMEDOUT;
            uint64_t millis = (deadline - now - 1) / UINT64_C(1000000) + 1;
            timeout = millis > INT_MAX ? INT_MAX : (int)millis;
        }
        WSAPOLLFD entry = {.fd = socket, .events = events};
        int result = WSAPoll(&entry, 1, timeout);
        if (result > 0) return 0;
        if (result < 0 && WSAGetLastError() != WSAEINTR)
            return win_socket_error(WSAGetLastError());
    }
}

typedef union {
    struct sockaddr any;
    struct sockaddr_in v4;
    struct sockaddr_in6 v6;
} WinAddress;

static int ip_address(const uint8_t *ip, uint64_t bytes, uint16_t port, uint32_t scope,
                      WinAddress *address, int *length)
{
    memset(address, 0, sizeof(*address));
    if (bytes == 4 && scope == 0) {
        address->v4.sin_family = AF_INET;
        address->v4.sin_port = htons(port);
        memcpy(&address->v4.sin_addr, ip, 4);
        *length = sizeof address->v4;
    } else if (bytes == 16) {
        address->v6.sin6_family = AF_INET6;
        address->v6.sin6_port = htons(port);
        address->v6.sin6_scope_id = scope;
        memcpy(&address->v6.sin6_addr, ip, 16);
        *length = sizeof address->v6;
    } else {
        return EINVAL;
    }
    return 0;
}

int32_t cavo_rt_sys_net_set_nonblocking(cavo_socket_t fd)
{
    unsigned long enabled = 1;
    return ioctlsocket((SOCKET)fd, FIONBIO, &enabled) == 0 ? 0 : win_socket_error(WSAGetLastError());
}

void cavo_rt_sys_net_configure_stream(cavo_socket_t fd) { (void)fd; }

static int open_socket(int family, int type, SOCKET *out)
{
    int error = use_winsock();
    if (error != 0) return error;
    SOCKET fd = WSASocketW(family, type, 0, NULL, 0, WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
    if (fd == INVALID_SOCKET) return win_socket_error(WSAGetLastError());
    if (fd == 0 || fd >= WIN_FILE_TAG) error = EOVERFLOW;
    else error = cavo_rt_sys_net_set_nonblocking((cavo_socket_t)fd);
    if (error != 0) { closesocket(fd); return error; }
    *out = fd;
    return 0;
}

static int bind_socket(const uint8_t *ip, uint64_t bytes, uint16_t port, uint32_t scope,
                       int type, int64_t *out)
{
    *out = -1;
    WinAddress address;
    int length;
    int error = ip_address(ip, bytes, port, scope, &address, &length);
    SOCKET fd;
    if (error == 0) error = open_socket(address.any.sa_family, type, &fd);
    if (error != 0) return error;
    int one = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (char *)&one, sizeof one) != 0 ||
        bind(fd, &address.any, length) != 0 ||
        (type == SOCK_STREAM && listen(fd, SOMAXCONN) != 0)) {
        error = win_socket_error(WSAGetLastError());
        closesocket(fd);
        return error;
    }
    *out = (int64_t)fd;
    return 0;
}

int32_t cavo_rt_sys_net_bind(const uint8_t *ip, uint64_t len, uint16_t port, uint32_t scope, int64_t *out)
{
    return bind_socket(ip, len, port, scope, SOCK_STREAM, out);
}

int32_t cavo_rt_sys_udp_bind(const uint8_t *ip, uint64_t len, uint16_t port, uint32_t scope, int64_t *out)
{
    return bind_socket(ip, len, port, scope, SOCK_DGRAM, out);
}

cavo_socket_t cavo_rt_sys_net_accept_try(cavo_socket_t listener)
{
    SOCKET fd = accept((SOCKET)listener, NULL, NULL);
    if (fd == INVALID_SOCKET) { errno = win_socket_error(WSAGetLastError()); return -1; }
    if (fd != 0 && fd < WIN_FILE_TAG && SetHandleInformation((HANDLE)fd, HANDLE_FLAG_INHERIT, 0))
        return (cavo_socket_t)fd;
    closesocket(fd);
    errno = EIO;
    return -1;
}

int32_t cavo_rt_sys_net_accept_sync(int64_t listener, uint64_t deadline, int64_t *out)
{
    *out = -1;
    for (;;) {
        int error = win_wait_socket((SOCKET)listener, POLLIN, deadline);
        if (error != 0) return error;
        cavo_socket_t fd = cavo_rt_sys_net_accept_try(listener);
        if (fd < 0 && (errno == EAGAIN || errno == EINTR)) continue;
        if (fd < 0) return errno;
        error = cavo_rt_sys_net_set_nonblocking(fd);
        if (error != 0) { closesocket((SOCKET)fd); return error; }
        *out = fd;
        return 0;
    }
}

int32_t cavo_rt_sys_net_prepare_connect(const uint8_t *ip, uint64_t len, uint16_t port,
                                       uint32_t scope, void *endpoint, uint32_t *length,
                                       cavo_socket_t *out)
{
    WinAddress address;
    int address_len;
    int error = ip_address(ip, len, port, scope, &address, &address_len);
    SOCKET fd;
    if (error == 0) error = open_socket(address.any.sa_family, SOCK_STREAM, &fd);
    if (error != 0) return error;
    memcpy(endpoint, &address, (size_t)address_len);
    *length = (uint32_t)address_len;
    *out = (cavo_socket_t)fd;
    return 0;
}

static int finish_connect(SOCKET fd, const WinAddress *address, int len, uint64_t deadline)
{
    if (deadline != UINT64_MAX && win_socket_clock() >= deadline) return ETIMEDOUT;
    if (connect(fd, &address->any, len) == 0) return 0;
    int status = WSAGetLastError();
    if (status != WSAEWOULDBLOCK && status != WSAEINPROGRESS) return win_socket_error(status);
    int error = win_wait_socket(fd, POLLOUT, deadline);
    if (error != 0) return error;
    int size = sizeof status;
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, (char *)&status, &size) != 0)
        return win_socket_error(WSAGetLastError());
    return status == 0 ? 0 : win_socket_error(status);
}

int32_t cavo_rt_sys_net_connect_sync(const uint8_t *ip, uint64_t len, uint16_t port,
                                    uint32_t scope, uint64_t deadline, int64_t *out)
{
    *out = -1;
    WinAddress address;
    uint32_t size;
    cavo_socket_t fd;
    int error = cavo_rt_sys_net_prepare_connect(ip, len, port, scope, &address, &size, &fd);
    if (error != 0) return error;
    error = finish_connect((SOCKET)fd, &address, (int)size, deadline);
    if (error != 0) { closesocket((SOCKET)fd); return error; }
    *out = fd;
    return 0;
}

int32_t cavo_rt_sys_udp_encode(const uint8_t *ip, uint64_t len, uint16_t port, uint32_t scope,
                              void *output, uint32_t *size)
{
    WinAddress address;
    int length;
    int error = ip_address(ip, len, port, scope, &address, &length);
    if (error == 0) {
        memcpy(output, &address, (size_t)length);
        *size = (uint32_t)length;
    }
    return error;
}

int32_t cavo_rt_sys_udp_decode(const void *endpoint, uint32_t length, uint8_t *out, uint64_t capacity)
{
    if (length < sizeof(struct sockaddr) || capacity < 23) return EINVAL;
    const WinAddress *address = endpoint;
    memset(out, 0, 23);
    uint16_t port;
    uint32_t scope = 0;
    if (address->any.sa_family == AF_INET && length >= sizeof address->v4) {
        out[0] = 4;
        memcpy(out + 1, &address->v4.sin_addr, 4);
        port = ntohs(address->v4.sin_port);
    } else if (address->any.sa_family == AF_INET6 && length >= sizeof address->v6) {
        out[0] = 16;
        memcpy(out + 1, &address->v6.sin6_addr, 16);
        port = ntohs(address->v6.sin6_port);
        scope = address->v6.sin6_scope_id;
    } else {
        return EAFNOSUPPORT;
    }
    out[17] = (uint8_t)port;
    out[18] = (uint8_t)(port >> 8);
    for (unsigned i = 0; i < 4; ++i) out[19 + i] = (uint8_t)(scope >> (i * 8));
    return 0;
}

int32_t cavo_rt_sys_net_endpoint(int64_t fd, int32_t peer, uint8_t *out, uint64_t capacity)
{
    WinAddress address;
    int length = sizeof address;
    int code = peer ? getpeername((SOCKET)fd, &address.any, &length)
                    : getsockname((SOCKET)fd, &address.any, &length);
    return code == 0 ? cavo_rt_sys_udp_decode(&address, (uint32_t)length, out, capacity)
                     : win_socket_error(WSAGetLastError());
}

int32_t cavo_rt_sys_net_local_port(int64_t fd, uint16_t *out)
{
    uint8_t address[23];
    int error = cavo_rt_sys_net_endpoint(fd, 0, address, sizeof address);
    if (error == 0) *out = (uint16_t)(address[17] | ((uint16_t)address[18] << 8));
    return error;
}

int32_t cavo_rt_sys_net_control(int64_t fd, int32_t op, int32_t value)
{
    int result;
    switch (op) {
    case 0: result = setsockopt((SOCKET)fd, IPPROTO_TCP, TCP_NODELAY, (char *)&value, sizeof value); break;
    case 1: result = setsockopt((SOCKET)fd, SOL_SOCKET, SO_KEEPALIVE, (char *)&value, sizeof value); break;
    case 2: result = shutdown((SOCKET)fd, value); break;
    default: return EINVAL;
    }
    return result == 0 ? 0 : win_socket_error(WSAGetLastError());
}

int64_t cavo_rt_sys_udp_send_sync(cavo_socket_t fd, const void *data, uint64_t size, int32_t flags,
                                 const void *address, uint32_t length)
{
    if (size > INT_MAX || length > INT_MAX) { errno = EMSGSIZE; return -1; }
    for (;;) {
        int count = sendto((SOCKET)fd, data, (int)size, flags, address, (int)length);
        if (count >= 0) return count;
        int error = win_socket_error(WSAGetLastError());
        if (error == EINTR) continue;
        if (error == EAGAIN) error = win_wait_socket((SOCKET)fd, POLLOUT, UINT64_MAX);
        if (error != 0) { errno = error; return -1; }
    }
}

int64_t cavo_rt_sys_udp_recv_sync(cavo_socket_t fd, void *data, uint64_t size, int32_t flags,
                                 void *address, uint32_t *length)
{
    if (size > INT_MAX || *length > INT_MAX) { errno = EMSGSIZE; return -1; }
    for (;;) {
        int capacity = (int)*length;
        int count = recvfrom((SOCKET)fd, data, (int)size, flags, address, &capacity);
        if (count >= 0) { *length = (uint32_t)capacity; return count; }
        int error = win_socket_error(WSAGetLastError());
        if (error == EINTR) continue;
        if (error == EAGAIN) error = win_wait_socket((SOCKET)fd, POLLIN, UINT64_MAX);
        if (error != 0) { errno = error; return -1; }
    }
}

static int pack_addresses(const struct addrinfo *first, const WinNameJob *job)
{
    uint64_t used = 0;
    for (const struct addrinfo *entry = first; entry != NULL; entry = entry->ai_next) {
        if (entry->ai_family != AF_INET && entry->ai_family != AF_INET6) continue;
        if (job->capacity - used < 23) return EOVERFLOW;
        int error = cavo_rt_sys_udp_decode(entry->ai_addr, (uint32_t)entry->ai_addrlen,
                                          job->data + used, job->capacity - used);
        if (error != 0) return error;
        used += 23;
    }
    *job->count = used;
    return used == 0 ? ENOENT : 0;
}

int32_t cavo_rt_sys_net_resolve(const void *argument)
{
    const WinNameJob *job = argument;
    *job->count = 0;
    int error = use_winsock();
    char host[WIN_PATH_LIMIT];
    if (error == 0) error = cavo_rt_sys_prepare_path(job->name, job->length, host, sizeof host);
    if (error != 0) return error;
    if (job->deadline != UINT64_MAX && win_socket_clock() >= job->deadline) return ETIMEDOUT;
    char service[6];
    snprintf(service, sizeof service, "%u", job->port);
    const struct addrinfo hints = {.ai_socktype = SOCK_STREAM, .ai_family = AF_UNSPEC,
                                   .ai_protocol = IPPROTO_TCP, .ai_flags = AI_NUMERICSERV};
    struct addrinfo *answers = NULL;
    int status = getaddrinfo(host, service, &hints, &answers);
    if (status != 0) return status == WSAHOST_NOT_FOUND ? ENOENT : win_socket_error(status);
    error = job->deadline != UINT64_MAX && win_socket_clock() >= job->deadline
        ? ETIMEDOUT : pack_addresses(answers, job);
    freeaddrinfo(answers);
    return error;
}

int32_t cavo_rt_sys_net_unix_bind(const char *path, uint64_t length, int64_t *out)
{
    (void)path; (void)length;
    *out = -1;
    return ENOTSUP;
}

int32_t cavo_rt_sys_net_unix_connect(const char *path, uint64_t length, uint64_t deadline, int64_t *out)
{
    (void)deadline;
    return cavo_rt_sys_net_unix_bind(path, length, out);
}

int32_t cavo_rt_sys_net_unix_prepare(const char *path, uint64_t length, void *endpoint,
                                    uint32_t *size, cavo_socket_t *out)
{
    (void)endpoint; (void)size;
    return cavo_rt_sys_net_unix_bind(path, length, out);
}
