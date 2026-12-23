// Pairs TCP connections to 127.0.0.1:3128 with connections the host opened to
// vsock port 5000 (proxy.py), and copies bytes both ways. Each host connection
// gets a byte when it is accepted, so that the host can retry one that is not.
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <sys/vsock.h>
#include <unistd.h>
#include <poll.h>

struct pair { int from, to; };

enum { QUEUE = 256 };
static int idle[QUEUE], idle_count;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t arrived = PTHREAD_COND_INITIALIZER;

static void *accept_host(void *arg) {
    int listening = *(int *)arg;
    for (;;) {
        int fd = accept(listening, NULL, NULL);
        if (fd < 0) continue;
        pthread_mutex_lock(&lock);
        if (idle_count < QUEUE && write(fd, "+", 1) == 1) {
            idle[idle_count++] = fd;
            pthread_cond_signal(&arrived);
        } else {
            close(fd);
        }
        pthread_mutex_unlock(&lock);
    }
}

static int take_host(void) {
    for (;;) {
        pthread_mutex_lock(&lock);
        while (!idle_count) pthread_cond_wait(&arrived, &lock);
        int fd = idle[--idle_count];
        pthread_mutex_unlock(&lock);
        // Skip idle connections whose host end has gone.
        struct pollfd p = {.fd = fd, .events = POLLIN};
        if (poll(&p, 1, 0) == 0) return fd;
        close(fd);
    }
}

static void *copy(void *arg) {
    struct pair p = *(struct pair *)arg;
    char *buffer = malloc(262144);
    ssize_t n;
    while ((n = read(p.from, buffer, 262144)) > 0)
        for (ssize_t done = 0, w; done < n; done += w)
            if ((w = write(p.to, buffer + done, n - done)) <= 0) goto out;
out:
    shutdown(p.to, SHUT_WR);
    shutdown(p.from, SHUT_RD);
    free(buffer);
    return NULL;
}

static void *serve(void *arg) {
    struct pair *p = arg, back = {p->to, p->from};
    pthread_t other;
    if (!pthread_create(&other, NULL, copy, &back)) {
        copy(p);
        pthread_join(other, NULL);
    }
    close(p->from);
    close(p->to);
    free(p);
    return NULL;
}

static int listener(int family, struct sockaddr *address, socklen_t length) {
    int fd = socket(family, SOCK_STREAM, 0), on = 1;
    if (family == AF_INET) setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &on, sizeof on);
    if (fd < 0 || bind(fd, address, length) || listen(fd, 256)) { perror("listen"); exit(1); }
    return fd;
}

int main(void) {
    signal(SIGPIPE, SIG_IGN);
    struct sockaddr_vm vm = {.svm_len = sizeof vm, .svm_family = AF_VSOCK, .svm_port = 5000, .svm_cid = VMADDR_CID_ANY};
    struct sockaddr_in in = {.sin_len = sizeof in, .sin_family = AF_INET, .sin_port = htons(3128),
                             .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    int host = listener(AF_VSOCK, (struct sockaddr *)&vm, sizeof vm);
    int local = listener(AF_INET, (struct sockaddr *)&in, sizeof in);
    pthread_t acceptor;
    if (pthread_create(&acceptor, NULL, accept_host, &host)) return 1;
    for (;;) {
        int client = accept(local, NULL, NULL);
        if (client < 0) continue;
        int remote = take_host();
        struct pair *p = malloc(sizeof *p);
        *p = (struct pair){client, remote};
        pthread_t t;
        if (pthread_create(&t, NULL, serve, p)) { close(client); close(remote); free(p); }
        else pthread_detach(t);
    }
}
