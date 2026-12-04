/* Windows sys_io translation unit. Included before the platform implementations. */
#ifndef CAVO_WIN_SYS_IO_H
#define CAVO_WIN_SYS_IO_H
#define _POSIX_C_SOURCE 200809L
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wchar.h>
#include "cavo.h"
#if defined(CAVO_WITH_LLAM)
#include <llam/runtime.h>
#endif

enum { WIN_PATH_LIMIT = 4096, WIN_TRANSFER_LIMIT = 1048576 };
#define WIN_FILE_TAG (INT64_C(1) << 62)

typedef struct {
    const char *name;
    uint64_t length;
    uint8_t *data;
    uint64_t capacity;
    uint64_t *count;
    uint16_t port;
    uint64_t deadline;
} WinNameJob;

_Static_assert(sizeof(SOCKET) == 8 && sizeof(HANDLE) == 8, "Windows Cavo handle ABI");
_Static_assert(offsetof(WinNameJob, count) == 32 && offsetof(WinNameJob, port) == 40 &&
               offsetof(WinNameJob, deadline) == 48, "name job ABI");

static int win_error(DWORD error);
static int win_path(const char *input, wchar_t output[WIN_PATH_LIMIT]);
static int win_wait_socket(SOCKET socket, short events, uint64_t deadline);
static int win_socket_error(int error);
static int win_file_transfer(int64_t fd, void *buffer, uint64_t length, uint64_t *used, bool write);
static int win_close_file(int64_t fd);

#endif
