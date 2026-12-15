/* Test interface for glibc's __thread_gscope_wait. One scanning thread
   holds the stack-list lock and one reader releases its GSCOPE flag. */
#define _GNU_SOURCE
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>

struct pthread {
    struct { int gscope_flag; } header;
};
typedef struct pthread list_t;
static struct pthread reader, observer;
static struct pthread *dl_stack_used, *dl_stack_user;
static pthread_mutex_t dl_stack_cache_lock = PTHREAD_MUTEX_INITIALIZER;
static _Atomic int ready, released;
static int mode, misses, sleeps, spurious;

#define GL(x) x
#define THREAD_SELF (&observer)
#define THREAD_GSCOPE_FLAG_UNUSED 0
#define THREAD_GSCOPE_FLAG_USED 1
#define THREAD_GSCOPE_FLAG_WAIT 2
#define lll_lock(l, p) pthread_mutex_lock(&(l))
#define lll_unlock(l, p) pthread_mutex_unlock(&(l))
#define list_for_each(i, ptr) for ((i) = *(ptr); (i); (i) = NULL)
#define list_entry(i, t, m) (i)
#define atomic_compare_and_exchange_bool_acq(p, n, o) (!__sync_bool_compare_and_swap(p, o, n))
#define FUTEX_PRIVATE 0

static void futex_wait_simple(unsigned *addr, unsigned expected, int priv) {
    (void)priv;
    if (mode == 3 && spurious < 3) {
        spurious++;
        return;
    }
    atomic_store(&ready, 1);
    if (mode == 1) while (!atomic_load(&released)) sched_yield();
    long rc = syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, expected, NULL, NULL, 0);
    if (!rc) sleeps++;
    else if (errno == EAGAIN) misses++;
    else abort();
}

/* WAIT_BODY */

static void *scan(void *unused) {
    (void)unused;
    __thread_gscope_wait();
    return NULL;
}

int main(void) {
    for (int trial = 0; trial < 64; trial++) {
        mode = trial % 4;
        dl_stack_used = (trial & 4) ? NULL : &reader;
        dl_stack_user = (trial & 4) ? &reader : NULL;
        ready = released = sleeps = misses = spurious = 0;
        int *ptr = &reader.header.gscope_flag;
        *ptr = 1;
        pthread_t worker;
        if (mode) {
            if (pthread_create(&worker, NULL, scan, NULL)) abort();
            while (!atomic_load(&ready)) sched_yield();
            if (mode >= 2) usleep(2000);
        }
        int old = __atomic_exchange_n(ptr, 0, __ATOMIC_SEQ_CST);
        long count = old == 2 ? syscall(SYS_futex, ptr, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0) : 0;
        atomic_store(&released, 1);
        if (mode) {
            if (pthread_join(worker, NULL)) abort();
        } else scan(NULL);
        printf("%d %d %ld %d %d %d %d\n", mode, old, count, spurious, sleeps, misses, *ptr);
    }
}
