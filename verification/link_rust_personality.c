/* Give libstd's real x86-64 Rust personality a test unwind context.
 * Only use LSDAs validated by the Lean replay in this test. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <unwind.h>

extern _Unwind_Reason_Code rust_eh_personality(
    int, _Unwind_Action, _Unwind_Exception_Class, struct _Unwind_Exception *,
    struct _Unwind_Context *);

struct _Unwind_Context {
    unsigned char *lsda;
    uintptr_t base, ip, next;
    int before, mask;
    _Unwind_Word reg[2];
};

void *_Unwind_GetLanguageSpecificData(struct _Unwind_Context *c) {
    return c->lsda;
}

_Unwind_Ptr _Unwind_GetRegionStart(struct _Unwind_Context *c) {
    return c->base;
}

_Unwind_Ptr _Unwind_GetIPInfo(struct _Unwind_Context *c, int *before) {
    *before = c->before;
    return c->ip;
}

void _Unwind_SetGR(struct _Unwind_Context *c, int index, _Unwind_Word value) {
    if (index < 0 || index > 1 || (c->mask & (1 << index)))
        abort();
    c->reg[index] = value;
    c->mask |= 1 << index;
}

void _Unwind_SetIP(struct _Unwind_Context *c, _Unwind_Ptr target) {
    if (c->next)
        abort();
    c->next = target;
}

static _Unwind_Reason_Code probe(struct _Unwind_Context c, _Unwind_Action phase, uintptr_t size) {
    struct _Unwind_Exception exception = {0};
    _Unwind_Reason_Code code = rust_eh_personality(1, phase, 0, &exception, &c);
    if (code == _URC_INSTALL_CONTEXT) {
        if (c.mask != 3 || c.reg[0] != (uintptr_t)&exception || c.reg[1] != 0 ||
            c.next <= c.base || c.next >= c.base + size)
            abort();
        printf(" install-%" PRIuPTR, c.next - c.base);
        return code;
    }
    if (c.mask || c.next)
        abort();
    switch (code) {
    case _URC_CONTINUE_UNWIND: printf(" resume"); break;
    case _URC_HANDLER_FOUND: printf(" found"); break;
    case _URC_FATAL_PHASE1_ERROR: printf(" fatal-search"); break;
    case _URC_FATAL_PHASE2_ERROR: printf(" fatal-cleanup"); break;
    default: abort();
    }
    return code;
}

int main(int argc, char **argv) {
    static unsigned char data[65536];
    if (argc != 2 || !fread(data, 1, sizeof(data), stdin) || !feof(stdin))
        return 2;
    uintptr_t size = strtoul(argv[1], NULL, 10);
    if (size == 0 || size > 65536)
        return 2;
    for (int high = 0; high <= 1; ++high) {
        uintptr_t base = high ? 0x100000000UL : 0x2000;
        for (int before = 0; before <= 1; ++before) {
            for (uintptr_t off = 0; off < size; ++off) {
                struct _Unwind_Context c = {
                    .lsda = data, .base = base, .ip = base + off + 1 - before, .before = before
                };
                printf("%" PRIuPTR, off);
                _Unwind_Reason_Code result = probe(c, _UA_SEARCH_PHASE, size);
                probe(c, _UA_CLEANUP_PHASE, size);
                probe(c, _UA_CLEANUP_PHASE | _UA_FORCE_UNWIND, size);
                if (result == _URC_HANDLER_FOUND)
                    probe(c, _UA_CLEANUP_PHASE | _UA_HANDLER_FRAME, size);
                puts("");
            }
        }
    }
    return 0;
}
