/* Observe shadow-stack state across ordinary signal delivery on an alternate stack. */
#define _GNU_SOURCE
#include <asm/prctl.h>
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/platform/x86.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <x86intrin.h>

#ifndef ARCH_SHSTK_STATUS
# define ARCH_SHSTK_STATUS 0x5005
#endif
#ifndef ARCH_SHSTK_SHSTK
# define ARCH_SHSTK_SHSTK 1u
#endif

static uintptr_t alternate_start;
static uintptr_t alternate_end;
static volatile sig_atomic_t observed;

__attribute__((target("shstk"))) static int hardware_enabled(void) {
    return _get_ssp() != 0;
}

static void handle_signal(int signal) {
    (void)signal;
    char frame;
    uintptr_t address = (uintptr_t)&frame;
    if (address >= alternate_start && address < alternate_end)
        observed = 1 + hardware_enabled();
}

static int shadow_stack_state(void) {
    unsigned long flags = 0;
    if (syscall(SYS_arch_prctl, ARCH_SHSTK_STATUS, &flags) != 0
        && errno != EINVAL && errno != ENOSYS && errno != EOPNOTSUPP)
        return -1;

    int enabled = (flags & ARCH_SHSTK_SHSTK) != 0;
    if (enabled != (CPU_FEATURE_ACTIVE(SHSTK) != 0) || enabled != hardware_enabled())
        return -1;
    return enabled;
}

int verify_shadow_signal(void) {
    int enabled = shadow_stack_state();
    if (enabled < 0)
        return -1;

    stack_t stack = {.ss_size = SIGSTKSZ};
    stack.ss_sp = malloc(stack.ss_size);
    if (!stack.ss_sp)
        return -1;
    alternate_start = (uintptr_t)stack.ss_sp;
    alternate_end = alternate_start + stack.ss_size;
    observed = 0;

    int verified = -1;
    stack_t previous_stack;
    struct sigaction previous_action, action = {.sa_handler = handle_signal, .sa_flags = SA_ONSTACK};
    sigset_t unblocked, previous_mask;
    if (sigemptyset(&action.sa_mask) || sigemptyset(&unblocked) || sigaddset(&unblocked, SIGUSR1)
        || sigaltstack(&stack, &previous_stack))
        goto free_stack;
    if (sigaction(SIGUSR1, &action, &previous_action))
        goto restore_stack;
    if (sigprocmask(SIG_UNBLOCK, &unblocked, &previous_mask))
        goto restore_action;

    if (raise(SIGUSR1) == 0 && observed == 1 + enabled && shadow_stack_state() == enabled)
        verified = enabled;
    if (sigprocmask(SIG_SETMASK, &previous_mask, NULL))
        verified = -1;
restore_action:
    if (sigaction(SIGUSR1, &previous_action, NULL))
        verified = -1;
restore_stack:
    if (sigaltstack(&previous_stack, NULL))
        return -1;
free_stack:
    free(stack.ss_sp);
    return verified;
}
