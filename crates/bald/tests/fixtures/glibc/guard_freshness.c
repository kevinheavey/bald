/*
 * AArch64 glibc exposes the test process's guards as linker symbols.
 * Report only a run-keyed equality tag and a fallback flag to the Rust
 * harness. The test process never sends the guard itself.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <linux/if_alg.h>
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

#if defined(STATIC_POINTER_GUARD)
extern const volatile uintptr_t __pointer_chk_guard_local;
#define GUARD __pointer_chk_guard_local
#elif defined(POINTER_GUARD)
extern const volatile uintptr_t __pointer_chk_guard;
#define GUARD __pointer_chk_guard
#else
extern const volatile uintptr_t __stack_chk_guard;
#define GUARD __stack_chk_guard
#endif

enum { TAG_BYTES = 32 };
static uintptr_t initial_guard;
static int initialized;

__attribute__((constructor)) static void observe_guard(void) {
    initial_guard = GUARD;
    initialized = 1;
}

static int transfer(int fd, void *bytes, size_t len, int writing) {
    unsigned char *position = bytes;
    while (len) {
        ssize_t count = writing ? write(fd, position, len) : read(fd, position, len);
        if (count < 0 && errno == EINTR)
            continue;
        if (count <= 0)
            return -1;
        position += count;
        len -= count;
    }
    return 0;
}

static int tag_guard(const unsigned char key[TAG_BYTES], unsigned char tag[TAG_BYTES]) {
    struct sockaddr_alg algorithm = {
        .salg_family = AF_ALG,
        .salg_type = "hash",
        .salg_name = "hmac(sha256)",
    };
    int hash = socket(AF_ALG, SOCK_SEQPACKET | SOCK_CLOEXEC, 0);
    if (hash < 0)
        return errno == EAFNOSUPPORT || errno == EPROTONOSUPPORT || errno == ENOSYS ? 77 : 1;
    if (bind(hash, (struct sockaddr *)&algorithm, sizeof algorithm))
        return errno == ENOENT || errno == EOPNOTSUPP ? 77 : 2;
    if (setsockopt(hash, SOL_ALG, ALG_SET_KEY, key, TAG_BYTES))
        return 3;
    int operation = accept4(hash, NULL, NULL, SOCK_CLOEXEC);
    if (operation < 0)
        return 4;
    ssize_t count;
    do {
        count = send(operation, &initial_guard, sizeof initial_guard, 0);
    } while (count < 0 && errno == EINTR);
    if (count != sizeof initial_guard || transfer(operation, tag, TAG_BYTES, 0))
        return 5;
    close(operation);
    close(hash);
    return 0;
}

static int check_fork(void) {
    pid_t child = fork();
    if (child == 0)
        _exit(initial_guard == GUARD ? 0 : 1);
    if (child < 0)
        return -1;
    int status;
    pid_t waited;
    do {
        waited = waitpid(child, &status, 0);
    } while (waited < 0 && errno == EINTR);
    return waited == child && WIFEXITED(status) && WEXITSTATUS(status) == 0 ? 0 : -1;
}

int main(void) {
    if (!initialized || initial_guard != GUARD || check_fork())
        return 10;
    unsigned char key[TAG_BYTES];
    if (transfer(STDIN_FILENO, key, sizeof key, 0) || !memcmp(key, (unsigned char[TAG_BYTES]){0}, sizeof key))
        return 11;

    // Match glibc's check for the documented no-randomness fallback.
    uintptr_t fallback = 0;
    unsigned char *parts = (unsigned char *)&fallback;
    parts[sizeof fallback - 1] = 255;
    parts[sizeof fallback - 2] = '\n';
    unsigned char result[TAG_BYTES + 1];
    result[0] = initial_guard == fallback;
    int status = tag_guard(key, result + 1);
    explicit_bzero(key, sizeof key);
    if (status)
        return status;
    return transfer(STDOUT_FILENO, result, sizeof result, 1) ? 12 : 0;
}
