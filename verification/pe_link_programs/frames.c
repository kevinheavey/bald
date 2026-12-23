#include "frames.h"
static struct { const char *name; void *start; } known[8];
static int count;
static void *target;
static int searched, unwound;

/* The handler of `assembled`. Its data is the number and address there. */
EXCEPTION_DISPOSITION watch(EXCEPTION_RECORD *e, void *frame, CONTEXT *c, DISPATCHER_CONTEXT *d) {
    DWORD *data = d->HandlerData;
    if (data[0] != 1234 || d->ImageBase + data[1] != (ULONG64)(void *)assembled) puts("wrong data");
    if (e->ExceptionFlags & EXCEPTION_UNWINDING) unwound++;
    else searched++;
    return ExceptionContinueSearch;
}
static void walk(void) {
    CONTEXT c;
    RtlCaptureContext(&c);
    for (int depth = 0; depth < 40 && c.Rip; depth++) {
        ULONG64 base, frame;
        void *data;
        RUNTIME_FUNCTION *f = RtlLookupFunctionEntry(c.Rip, &base, NULL);
        if (!f) break;
        for (int i = 0; i < count; i++)
            if (base + f->BeginAddress == (ULONG64)known[i].start) printf("in %s\n", known[i].name);
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, c.Rip, f, &c, &data, &frame, NULL);
    }
}
static int bottom(int n) {
    walk();
    if (target) RaiseException(0xE0000002, 0, 0, NULL);
    return n;
}
static int fourth(int n) { return assembled(n, bottom); }
static int third(int n) { return large(n, fourth); }
static int second(int n) { return variable(n, third); }
static int first(int n) { return vectors(n, second); }
static LONG CALLBACK resume(EXCEPTION_POINTERS *e) {
    if (e->ExceptionRecord->ExceptionCode != 0xE0000003) return EXCEPTION_CONTINUE_SEARCH;
    printf("vectored %d\n", (int)e->ExceptionRecord->ExceptionInformation[0]);
    return EXCEPTION_CONTINUE_EXECUTION;
}
int main(void) {
    known[count].name = "vectors", known[count++].start = vectors;
    known[count].name = "variable", known[count++].start = variable;
    known[count].name = "large", known[count++].start = large;
    known[count].name = "assembled", known[count++].start = assembled;
    known[count].name = "main", known[count++].start = main;
    printf("result %d\n", first(1));
    target = main;
    /* Unwind past all of them at once. */
    __try {
        first(1);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        printf("searched %d unwound %d\n", searched, unwound);
    }
    AddVectoredExceptionHandler(1, resume);
    ULONG_PTR five = 5;
    RaiseException(0xE0000003, 0, 1, &five);
    puts("resumed");
    return 0;
}
