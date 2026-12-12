typedef void (*PVFV)(void);
typedef void (__stdcall *TLSCB)(void *, unsigned long, void *);
__declspec(dllimport) int printf(const char *, ...);
__declspec(dllimport) void __stdcall ExitProcess(unsigned);
#pragma section(".CRT$XCA", read)
#pragma section(".CRT$XCZ", read)
#pragma section(".CRT$XLA", read)
#pragma section(".CRT$XLB", read)
#pragma section(".CRT$XLZ", read)
#pragma section(".rdata$T", read)
__declspec(allocate(".CRT$XCA")) PVFV xc_a = 0;
__declspec(allocate(".CRT$XCZ")) PVFV xc_z = 0;
unsigned _tls_index = 0;
#if defined(_M_IX86)
__asm__(".globl __tls_array\n.set __tls_array, 0x2c");
#endif
#pragma data_seg(".tls")
__declspec(allocate(".tls")) char _tls_start = 0;
#pragma data_seg(".tls$ZZZ")
__declspec(allocate(".tls$ZZZ")) char _tls_end = 0;
#pragma data_seg()
__declspec(allocate(".CRT$XLA")) TLSCB xl_a = 0;
__declspec(allocate(".CRT$XLZ")) TLSCB xl_z = 0;
typedef struct { void *start, *end, *index, *callbacks; unsigned zero, flags; } TLSDIR;
__declspec(allocate(".rdata$T")) const TLSDIR _tls_used = {&_tls_start, &_tls_end, &_tls_index, &xl_a + 1, 0, 0};
int ctor_logs[16] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}, tls_cb_log = 0;
static void __stdcall hub_tls(void *h, unsigned long reason, void *r) {
  if (!reason) printf("detach tls_cb_log=%d\n", tls_cb_log); }
__declspec(allocate(".CRT$XLB")) TLSCB hub_tls_p = hub_tls;
