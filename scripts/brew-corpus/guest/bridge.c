// Pairs TCP connections to 127.0.0.1:3128 with connections the host opened to
// vsock port 5000 (proxy.py), and copies bytes both ways.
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
    for (;;) {
        int client = accept(local, NULL, NULL);
        if (client < 0) continue;
        int remote;
        for (;;) {
            if ((remote = accept(host, NULL, NULL)) < 0) continue;
            // Skip idle connections whose host end has gone.
            struct pollfd p = {.fd = remote, .events = POLLIN};
            if (poll(&p, 1, 0) == 0) break;
            close(remote);
        }
        struct pair *p = malloc(sizeof *p);
        *p = (struct pair){client, remote};
        pthread_t t;
        if (pthread_create(&t, NULL, serve, p)) { close(client); close(remote); free(p); }
        else pthread_detach(t);
    }
}
