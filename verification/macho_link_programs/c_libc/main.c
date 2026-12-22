#include <errno.h>
#include <math.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static _Thread_local int mine = 1;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int total;
static jmp_buf back;
static int order(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static void *work(void *arg) {
    mine += (int)(long)arg;
    pthread_mutex_lock(&lock);
    total += mine;
    pthread_mutex_unlock(&lock);
    return &mine;
}
int main(int argc, char **argv) {
    int v[] = {5, 3, 9, 1};
    qsort(v, 4, sizeof *v, order);
    printf("%d %d %d %d\n", v[0], v[1], v[2], v[3]);
    pthread_t t[4];
    for (long i = 0; i < 4; i++) pthread_create(&t[i], 0, work, (void *)i);
    for (int i = 0; i < 4; i++) pthread_join(t[i], 0);
    printf("%d %d\n", total, mine);
    if (!setjmp(back)) longjmp(back, 1); else puts("back");
    double x = argc;
    printf("%.4f %s\n", sin(x) + pow(x + 1, 3), strrchr(argv[0], '/') + 1);
    errno = 0;
    printf("%d %d\n", access("/no/such/file", F_OK), errno == ENOENT);
    fprintf(stdout, "%s\n", getenv("HOME") ? "home" : "none");
    return 6;
}
