/* The start-up code of a fuzzed program: it prints the checksum, what stack
   walks find, and what a thread-local storage callback and exports tell. */
#if defined(__i386__)
typedef unsigned long uptr;
#else
typedef unsigned long long uptr;
#endif
__declspec(dllimport) void *__stdcall GetStdHandle(unsigned long);
__declspec(dllimport) int __stdcall WriteFile(void *, const void *, unsigned long, unsigned long *, void *);
__declspec(dllimport) void __stdcall ExitProcess(unsigned);
__declspec(dllimport) void *__stdcall LoadLibraryA(const char *);
__declspec(dllimport) void *__stdcall GetProcAddress(void *, const char *);
extern char __ImageBase[];

/* Thread-local storage, as a C runtime's tlssup.c sets it up. */
unsigned long _tls_index;
static volatile unsigned attached;
static void __stdcall fuzz_attach(void *image, unsigned long reason, void *reserved) {
    (void)image, (void)reserved;
    if (reason == 1) attached++;
}
typedef void(__stdcall *callback)(void *, unsigned long, void *);
__attribute__((used, section(".CRT$XLB"))) const callback fuzz_callback = fuzz_attach;
__attribute__((section(".CRT$XLA"))) const callback fuzz_callbacks = 0;
__attribute__((used, section(".CRT$XLZ"))) const callback fuzz_callbacks_end = 0;
__attribute__((section(".tls"))) char _tls_start = 0;
__attribute__((section(".tls$ZZZ"))) char _tls_end = 0;
__attribute__((used, section(".rdata$T"))) const struct {
    const char *start, *end;
    unsigned long *index;
    const callback *callbacks;
    unsigned zeros, characteristics;
} _tls_used = {&_tls_start, &_tls_end, &_tls_index, &fuzz_callbacks + 1, 0, 0};
#if defined(__i386__)
__asm__(".globl __tls_array\n__tls_array = 0x2c\n");
#endif

static unsigned walks, frames, found;
#if defined(__i386__)
unsigned fuzz_walk(void) {
    walks++;
    return 0;
}
#else
__declspec(dllimport) unsigned short __stdcall RtlCaptureStackBackTrace(unsigned long, unsigned long, void **, unsigned long *);
__declspec(dllimport) void *__stdcall RtlLookupFunctionEntry(uptr, uptr *, void *);
__attribute__((noinline)) unsigned fuzz_walk(void) {
    void *trace[32];
    unsigned n = RtlCaptureStackBackTrace(0, 32, trace, 0);
    for (unsigned i = 0; i < n; i++) {
        uptr base;
        if (RtlLookupFunctionEntry((uptr)trace[i], &base, 0)) found++;
    }
    walks++;
    frames += n;
    return 0;
}
#endif

/* The delay-load helper that Visual C++'s delayimp.lib has. */
struct delayed {
    unsigned attributes, name, handle, slots, names, bound, unload, stamp;
};
void *__stdcall __delayLoadHelper2(const struct delayed *from, void **slot) {
    uptr at = (uptr)(slot - (void **)(__ImageBase + from->slots));
    uptr entry = ((const uptr *)(__ImageBase + from->names))[at];
    const char *name = __ImageBase + entry + 2;
    if (entry >> (sizeof(uptr) * 8 - 1)) name = (const char *)(entry & 0xffff);
    return *slot = GetProcAddress(LoadLibraryA(__ImageBase + from->name), name);
}

#if defined(__MINGW32__)
/* Add the addresses of data in DLLs to the words that name it directly, as
   MinGW's pseudo-reloc.c does with the list that the linker writes. */
__declspec(dllimport) int __stdcall VirtualProtect(void *, uptr, unsigned long, unsigned long *);
struct pseudo {
    unsigned symbol, target, bits;
};
extern const struct pseudo __RUNTIME_PSEUDO_RELOC_LIST__[], __RUNTIME_PSEUDO_RELOC_LIST_END__[];
void _pei386_runtime_relocator(void) {
    const struct pseudo *at = __RUNTIME_PSEUDO_RELOC_LIST__, *end = __RUNTIME_PSEUDO_RELOC_LIST_END__;
    if (at == end) return;
    for (at++; at < end; at++) {
        char *target = __ImageBase + at->target, *symbol = __ImageBase + at->symbol;
        uptr change = *(uptr *)symbol - (uptr)symbol;
        unsigned long old;
        VirtualProtect(target, 8, 0x40, &old);
        if ((at->bits & 255) == 64)
            *(unsigned long long *)target += change;
        else
            *(unsigned *)target += (unsigned)change;
        VirtualProtect(target, 8, old, &old);
    }
}
#else
static void _pei386_runtime_relocator(void) {}
#endif

static void hex(unsigned v) {
    char text[9];
    for (int i = 0; i < 8; i++) text[i] = "0123456789abcdef"[(v >> (28 - 4 * i)) & 15];
    text[8] = '\n';
    unsigned long written;
    WriteFile(GetStdHandle((unsigned long)-11), text, 9, &written, 0);
}
void entry(void) {
    _pei386_runtime_relocator();
    hex(fuzz_check());
    hex(walks);
    hex(frames);
    hex(found);
    hex(attached);
    ExitProcess(0);
}
