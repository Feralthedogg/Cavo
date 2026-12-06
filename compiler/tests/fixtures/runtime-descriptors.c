#include "../../runtime/cavo.h"

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>

struct process_job {
    const char *bytes;
    uint64_t length;
    uint32_t *kind;
    int32_t *status;
    const uint8_t *input;
    uint64_t input_length;
    uint32_t feed_input;
};

static void check_child_streams(int argc, char **argv)
{
    for (int fd = STDIN_FILENO; fd <= STDERR_FILENO; ++fd) {
        assert(fcntl(fd, F_GETFD) >= 0);
    }
    for (int index = 1; index < argc; ++index) {
        int fd;
        uintmax_t device, inode;
        assert(sscanf(argv[index], "%d:%ju:%ju", &fd, &device, &inode) == 3 && fd > STDERR_FILENO);
        struct stat found;
        // A loader or sanitizer may reuse a descriptor number after exec.
        if (fstat(fd, &found) == 0) {
            assert((uintmax_t)found.st_dev != device || (uintmax_t)found.st_ino != inode);
        } else {
            assert(errno == EBADF);
        }
    }
}

static void check_exec(const char *program, const int64_t *descriptors, size_t count)
{
    char arguments[4096];
    size_t used = strlen(program) + 1;
    assert(used < sizeof arguments);
    memcpy(arguments, program, used);
    for (size_t index = 0; index < count; ++index) {
        struct stat original;
        assert(fstat((int)descriptors[index], &original) == 0);
        int digits = snprintf(arguments + used, sizeof arguments - used,
                              "%d:%ju:%ju", (int)descriptors[index],
                              (uintmax_t)original.st_dev, (uintmax_t)original.st_ino);
        assert(digits > 0 && (size_t)digits + 1 < sizeof arguments - used);
        used += (size_t)digits + 1;
    }
    uint32_t kind = 0;
    int32_t status = 0;
    struct process_job job = {.bytes = arguments, .length = used, .kind = &kind, .status = &status};
    assert(cavo_rt_sys_process_status(&job) == 0 && kind == 1 && status == 0);
}

static void check_files(int64_t descriptors[5])
{
    const int modes[] = {1, 0, 2, 3, 4};
    for (size_t index = 0; index < sizeof modes / sizeof modes[0]; ++index) {
        assert(cavo_rt_sys_fs_open_sync("descriptor-file", modes[index], &descriptors[index]) == 0);
    }
}

static void check_sockets(int64_t descriptors[4])
{
    const uint8_t ip[] = {127, 0, 0, 1};
    uint16_t port = 0;
    assert(cavo_rt_sys_net_bind(ip, sizeof ip, 0, 0, &descriptors[0]) == 0);
    assert(cavo_rt_sys_net_local_port(descriptors[0], &port) == 0 && port != 0);
    assert(cavo_rt_sys_net_connect_sync(ip, sizeof ip, port, 0, UINT64_MAX, &descriptors[1]) == 0);
    assert(cavo_rt_sys_net_accept_sync(descriptors[0], UINT64_MAX, &descriptors[2]) == 0);
    assert(cavo_rt_sys_udp_bind(ip, sizeof ip, 0, 0, &descriptors[3]) == 0);
    assert(cavo_rt_sys_net_control(descriptors[1], 2, 1) == 0);
    uint64_t written = 0;
    assert(signal(SIGPIPE, SIG_DFL) != SIG_ERR);
    assert(cavo_rt_sys_net_write_sync(descriptors[1], "x", 1, 0, 0, &written) == EPIPE);
    assert(written == 0);
}

static void check_descriptor_exhaustion(int64_t listener)
{
    const uint8_t ip[] = {127, 0, 0, 1};
    uint16_t port = 0;
    int64_t peer, accepted;
    assert(cavo_rt_sys_net_local_port(listener, &port) == 0);
    assert(cavo_rt_sys_net_connect_sync(ip, sizeof ip, port, 0, UINT64_MAX, &peer) == 0);

    enum { limit = 64 };
    struct rlimit previous;
    assert(getrlimit(RLIMIT_NOFILE, &previous) == 0);
    struct rlimit limited = previous;
    if (limited.rlim_cur > limit) limited.rlim_cur = limit;
    assert(setrlimit(RLIMIT_NOFILE, &limited) == 0);
    int filler[limit];
    size_t used = 0;
    while (used < limit) {
        int fd = open("/dev/null", O_RDONLY | O_CLOEXEC);
        if (fd < 0) break;
        filler[used++] = fd;
    }
    assert(used < limit && errno == EMFILE);
    int error = cavo_rt_sys_net_accept_sync(listener, UINT64_MAX, &accepted);
    assert(error == EMFILE && cavo_rt_sys_net_transient_accept(error) == 2);
    assert(setrlimit(RLIMIT_NOFILE, &previous) == 0);
    for (size_t index = 0; index < used; ++index) assert(close(filler[index]) == 0);
    assert(cavo_rt_sys_close_sync(peer) == 0);

    assert(cavo_rt_sys_net_connect_sync(ip, sizeof ip, port, 0, UINT64_MAX, &peer) == 0);
    assert(cavo_rt_sys_net_accept_sync(listener, UINT64_MAX, &accepted) == 0);
    assert(cavo_rt_sys_close_sync(peer) == 0);
    assert(cavo_rt_sys_close_sync(accepted) == 0);
}

int main(int argc, char **argv)
{
    if (argc > 1) {
        check_child_streams(argc, argv);
        return 0;
    }
    int64_t descriptors[10];
    check_files(descriptors);
    check_sockets(descriptors + 5);
    size_t count = 9;
    for (size_t index = 0; index < count; ++index) {
        int flags = fcntl((int)descriptors[index], F_GETFD);
        assert(flags >= 0 && (flags & FD_CLOEXEC) != 0);
    }
#if defined(__APPLE__)
    // The spawn policy also covers a socket created before its fcntl.
    descriptors[count] = open("descriptor-file", O_RDONLY);
    assert(descriptors[count] > STDERR_FILENO);
    ++count;
#endif
    check_exec(argv[0], descriptors, count);
    check_descriptor_exhaustion(descriptors[5]);
    for (size_t index = 0; index < count; ++index) {
        assert(cavo_rt_sys_close_sync(descriptors[index]) == 0);
    }
    assert(unlink("descriptor-file") == 0);
    assert(cavo_rt_sys_net_transient_accept(ENFILE) == 2);
    assert(cavo_rt_sys_net_transient_accept(ENOMEM) == 2);
    assert(cavo_rt_sys_net_transient_accept(ENOBUFS) == 2);
    assert(cavo_rt_sys_net_transient_accept(ECONNABORTED) == 1);
    assert(cavo_rt_sys_net_transient_accept(EINTR) == 1);
    assert(!cavo_rt_sys_net_transient_accept(EBADF));
    return 0;
}
