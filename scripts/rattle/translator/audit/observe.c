// Fork after exec so wait4 excludes the Python runner's resident memory.
// The linker's stdout and stderr go through unchanged.
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t cpu_ns(struct timeval t) {
    return ((uint64_t)t.tv_sec * 1000000 + t.tv_usec) * 1000;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    int fd = atoi(argv[1]);
    if (fd < 3) return 2;
    struct rusage stat;
    int status;
    uint64_t start = now();
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (!pid) {
        close(fd);
        execv(argv[2], argv + 2);
        perror("execv");
        _exit(127);
    }
    while (wait4(pid, &status, 0, &stat) < 0)
        if (errno != EINTR) return 2;
    uint64_t elapsed = now() - start;
    int code = WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
    int ok = dprintf(fd, "%d %" PRIu64 " %" PRIu64 " %ld %ld %ld\n", code,
                     cpu_ns(stat.ru_utime) + cpu_ns(stat.ru_stime), elapsed,
                     stat.ru_maxrss, stat.ru_minflt, stat.ru_majflt);
    return ok > 0 && !close(fd) ? 0 : 2;
}
