// What Microsoft's libraries link statically into a program: startup,
// thread-locals and the helpers of its C++ library. Everything else comes from
// the DLLs that Wine has. Captured links use this in place of the vendor's files,
// which may not be passed on. Slow and simple versions are enough.

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef u64 usize;
typedef long long i64;
typedef void (*Hook)();

extern "C" {
#define IMPORT __declspec(dllimport)
IMPORT void *malloc(usize);
IMPORT void free(void *);
IMPORT void *_aligned_malloc(usize, usize);
IMPORT void _aligned_free(void *);
IMPORT __declspec(noreturn) void exit(int);
IMPORT __declspec(noreturn) void abort();
IMPORT int _crt_atexit(Hook);
IMPORT int _configure_narrow_argv(int);
IMPORT int _initialize_narrow_environment();
IMPORT int _configure_wide_argv(int);
IMPORT int _initialize_wide_environment();
IMPORT wchar_t ***__p___wargv();
IMPORT int *__p___argc();
IMPORT char ***__p___argv();
IMPORT char **_get_initial_narrow_environment();
IMPORT void AcquireSRWLockExclusive(void *);
IMPORT void ReleaseSRWLockExclusive(void *);
IMPORT void AcquireSRWLockShared(void *);
IMPORT void ReleaseSRWLockShared(void *);
IMPORT int InitOnceBeginInitialize(void *, u32, int *, void **);
IMPORT int InitOnceComplete(void *, u32, void *);
IMPORT void Sleep(u32);
IMPORT u32 FormatMessageA(u32, const void *, u32, u32, char *, u32, void *);
IMPORT void *LocalFree(void *);
IMPORT int _close(int), _dup(int), _isatty(int), _getpid(), _fileno(void *), _unlink(const char *);
IMPORT int _read(int, void *, u32), _write(int, const void *, u32), _open(const char *, int, ...);
IMPORT long _lseek(int, long, int);
IMPORT char *_strdup(const char *);
IMPORT int __CxxFrameHandler4(void *, void *, void *, void *);
void *memmove(void *, const void *, usize);
extern int _fltused;
int _fltused = 0x9875;
}

// Section groups, in order of the letters after `$`.
#pragma section(".CRT$XIA", read)
#pragma section(".CRT$XIZ", read)
#pragma section(".CRT$XCA", read)
#pragma section(".CRT$XCZ", read)
#pragma section(".CRT$XDA", read)
#pragma section(".CRT$XDZ", read)
#pragma section(".CRT$XLA", read)
#pragma section(".CRT$XLC", read)
#pragma section(".CRT$XLZ", read)
#pragma section(".tls", read, write)
#pragma section(".tls$ZZZ", read, write)
#define IN(name) __declspec(allocate(name))
extern "C" {
IN(".CRT$XIA") extern const Hook __xi_a[] = {0};
IN(".CRT$XIZ") extern const Hook __xi_z[] = {0};
IN(".CRT$XCA") extern const Hook __xc_a[] = {0};
IN(".CRT$XCZ") extern const Hook __xc_z[] = {0};
IN(".CRT$XDA") extern const Hook __xd_a[] = {0};
IN(".CRT$XDZ") extern const Hook __xd_z[] = {0};
IN(".CRT$XLA") extern const Hook __xl_a[] = {0};
IN(".CRT$XLZ") extern const Hook __xl_z[] = {0};
IN(".tls") extern char _tls_start = 0;
IN(".tls$ZZZ") extern char _tls_end = 0;
u32 _tls_index;
thread_local bool __tls_guard;
thread_local int _Init_thread_epoch = -0x7fffffff - 1;

void __dyn_tls_on_demand_init() {
  if (__tls_guard) return;
  __tls_guard = true;
  for (const Hook *h = __xd_a; h < __xd_z; ++h)
    if (*h) (*h)();
}
void __stdcall __dyn_tls_init(void *, u32 reason, void *) {
  if (reason == 2) __dyn_tls_on_demand_init();
}
IN(".CRT$XLC") extern const Hook __xl_c = (Hook)__dyn_tls_init;
struct Tls { const void *start, *end; u32 *index; const Hook *callbacks; u32 zeros, flags; };
extern const Tls _tls_used;
const Tls _tls_used = {&_tls_start, &_tls_end, &_tls_index, __xl_a + 1, 0, 0};
int __tlregdtor(Hook) { return 0; }  // Destructors of thread-locals do not run.

// Function-local statics. The guard is 0, -1 while it runs, then the epoch.
static void *once;
int _Init_global_epoch = -0x7fffffff - 1;
void _Init_thread_header(int *guard) {
  AcquireSRWLockExclusive(&once);
  while (*guard == -1) {
    ReleaseSRWLockExclusive(&once);
    Sleep(0);
    AcquireSRWLockExclusive(&once);
  }
  if (*guard == 0) *guard = -1; else _Init_thread_epoch = _Init_global_epoch;
  ReleaseSRWLockExclusive(&once);
}
void _Init_thread_footer(int *guard) {
  AcquireSRWLockExclusive(&once);
  _Init_thread_epoch = *guard = ++_Init_global_epoch;
  ReleaseSRWLockExclusive(&once);
}
void _Init_thread_abort(int *guard) { *(volatile int *)guard = 0; }

u64 __security_cookie = 0x2b992ddfa232;
// Also called with a result in rax.
__attribute__((naked)) void __security_check_cookie(u64) {
  __asm__("cmpq __security_cookie(%rip), %rcx\n jne 1f\n ret\n1: ud2");
}
__declspec(noreturn) void __report_rangecheckfailure() { __builtin_trap(); }
int __GSHandlerCheck(void *, void *, void *, void *) { return 1; }
int __GSHandlerCheck_EH4(void *a, void *b, void *c, void *d) { return __CxxFrameHandler4(a, b, c, d); }
__attribute__((naked)) void _alloca_probe() { __asm__("jmp __chkstk"); }
__attribute__((naked)) static void dispatch() { __asm__("jmp *%rax"); }
static void nothing() {}
extern Hook const __guard_dispatch_icall_fptr = dispatch, __guard_check_icall_fptr = nothing;
struct Config { u32 size, unused[21]; u64 *cookie; u64 rest[6]; };
extern const Config _load_config_used = {sizeof(Config), {}, &__security_cookie, {}};
void __do_unsigned_char_lconv_initialization() {}
int atexit(Hook h) { return _crt_atexit(h); }

// Undecorated POSIX names, called through import slots.
#define OLD(result, name, params, ...) \
  static result old_##name params { return _##name(__VA_ARGS__); } \
  extern void *const imp_##name __asm__("__imp_" #name) = (void *)old_##name;
OLD(int, close, (int f), f)
OLD(int, dup, (int f), f)
OLD(int, isatty, (int f), f)
OLD(int, getpid, ())
OLD(int, fileno, (void *f), f)
OLD(int, unlink, (const char *p), p)
OLD(int, read, (int f, void *p, u32 n), f, p, n)
OLD(int, write, (int f, const void *p, u32 n), f, p, n)
OLD(int, open, (const char *p, int f, int m), p, f, m)
OLD(long, lseek, (int f, long o, int w), f, o, w)
OLD(char *, strdup, (const char *s), s)

void _Smtx_lock_exclusive(void *p) { AcquireSRWLockExclusive(p); }
void _Smtx_unlock_exclusive(void *p) { ReleaseSRWLockExclusive(p); }
void _Smtx_lock_shared(void *p) { AcquireSRWLockShared(p); }
void _Smtx_unlock_shared(void *p) { ReleaseSRWLockShared(p); }
void _Thrd_sleep_for(u32 ms) { Sleep(ms); }
int __std_init_once_begin_initialize_clr(void *o, u32 f, int *p, void **c) { return InitOnceBeginInitialize(o, f, p, c); }
int __std_init_once_complete_clr(void *o, u32 f, void *c) { return InitOnceComplete(o, f, c); }
__declspec(noreturn) void __std_init_once_link_alternate_names_and_abort() { abort(); }
usize __std_system_error_allocate_message(u32 id, char **text) {
  *text = 0;
  usize n = FormatMessageA(0x1300, 0, id, 0, (char *)text, 0, 0);
  while (n && (u8)(*text)[n - 1] <= ' ') --n;
  return n;
}
void __std_system_error_deallocate_message(char *text) { LocalFree(text); }

// The C++ library's vectorized loops, one element at a time.
#define FIND(N, T) \
  const T *__std_find_trivial_##N(const T *p, const T *e, T v) { while (p != e && *p != v) ++p; return p; } \
  usize __std_count_trivial_##N(const T *p, const T *e, T v) { usize n = 0; for (; p != e; ++p) n += *p == v; return n; } \
  T *__std_remove_##N(T *p, T *e, T v) { T *o = p; for (; p != e; ++p) if (*p != v) *o++ = *p; return o; } \
  T *__std_remove_copy_##N(const T *p, const T *e, T *o, T v) { for (; p != e; ++p) if (*p != v) *o++ = *p; return o; } \
  void __std_replace_##N(T *p, T *e, T v, T w) { for (; p != e; ++p) if (*p == v) *p = w; } \
  void __std_reverse_trivially_swappable_##N(T *p, T *e) { while (p < e) { T t = *--e; *e = *p; *p++ = t; } } \
  void __std_reverse_copy_trivially_copyable_##N(const T *p, const T *e, T *o) { while (p != e) *o++ = *--e; } \
  usize __std_mismatch_##N(const T *p, const T *q, usize n) { usize i = 0; while (i < n && p[i] == q[i]) ++i; return i; } \
  T *__std_unique_##N(T *p, T *e) { if (p == e) return e; T *o = p; while (++p != e) if (*p != *o) *++o = *p; return o + 1; } \
  const T *__std_adjacent_find_##N(const T *p, const T *e) { for (; p != e && p + 1 != e; ++p) if (*p == p[1]) return p; return e; }
FIND(1, u8)
FIND(2, u16)
FIND(4, u32)
FIND(8, u64)
#define ORDER(N, T) \
  const T *__std_max_element_##N(const T *p, const T *e) { const T *m = p; for (; p != e; ++p) if (*m < *p) m = p; return m; } \
  const T *__std_min_element_##N(const T *p, const T *e) { const T *m = p; for (; p != e; ++p) if (*p < *m) m = p; return m; } \
  T __std_max_##N(const T *p, const T *e) { return *__std_max_element_##N(p, e); } \
  T __std_min_##N(const T *p, const T *e) { return *__std_min_element_##N(p, e); } \
  struct Ends##N { const T *low, *high; }; \
  Ends##N __std_minmax_element_##N(const T *p, const T *e) { \
    const T *h = p; for (const T *q = p; q != e; ++q) if (!(*q < *h)) h = q; \
    return {__std_min_element_##N(p, e), h}; } \
  const T *__std_is_sorted_until_##N(const T *p, const T *e, bool down) { \
    if (p == e) return e; for (; ++p != e;) if (down ? p[-1] < *p : *p < p[-1]) return p; return e; }
ORDER(1u, u8)
ORDER(4i, int)
ORDER(4u, u32)
ORDER(8i, i64)
ORDER(8u, u64)
ORDER(d_, double)
ORDER(f_, float)

static bool holds(const u8 *p, usize n, u8 c) { while (n--) if (*p++ == c) return true; return false; }
static bool same(const u8 *p, const u8 *q, usize n) { while (n--) if (*p++ != *q++) return false; return true; }
const u8 *__std_search_1(const u8 *p, const u8 *e, const u8 *q, usize n) {
  for (; (usize)(e - p) >= n; ++p) if (same(p, q, n)) return p;
  return e;
}
const u8 *__std_find_end_1(const u8 *p, const u8 *e, const u8 *q, usize n) {
  if ((usize)(e - p) < n) return e;
  for (const u8 *r = e - n;; --r) { if (same(r, q, n)) return r; if (r == p) return e; }
}
const u8 *__std_find_last_trivial_1(const u8 *p, const u8 *e, u8 v) {
  for (const u8 *r = e; r != p;) if (*--r == v) return r;
  return e;
}
const u8 *__std_find_not_ch_1(const u8 *p, const u8 *e, u8 v) { while (p != e && *p == v) ++p; return p; }
usize __std_find_last_not_ch_pos_1(const u8 *p, const u8 *e, u8 v) { while (e != p) if (*--e != v) return e - p; return -1; }
const u8 *__std_find_first_of_trivial_1(const u8 *p, const u8 *e, const u8 *q, const u8 *f) {
  while (p != e && !holds(q, f - q, *p)) ++p;
  return p;
}
usize __std_find_first_of_trivial_pos_1(const u8 *p, usize n, const u8 *q, usize m) {
  for (usize i = 0; i < n; ++i) if (holds(q, m, p[i])) return i;
  return -1;
}
usize __std_find_first_not_of_trivial_pos_1(const u8 *p, usize n, const u8 *q, usize m) {
  for (usize i = 0; i < n; ++i) if (!holds(q, m, p[i])) return i;
  return -1;
}
usize __std_find_last_of_trivial_pos_1(const u8 *p, usize n, const u8 *q, usize m) {
  while (n--) if (holds(q, m, p[n])) return n;
  return -1;
}
usize __std_find_last_not_of_trivial_pos_1(const u8 *p, usize n, const u8 *q, usize m) {
  while (n--) if (!holds(q, m, p[n])) return n;
  return -1;
}
void __std_swap_ranges_trivially_swappable_noalias(u8 *p, u8 *e, u8 *q) { for (; p != e; ++p, ++q) { u8 t = *p; *p = *q; *q = t; } }
void __std_rotate(u8 *p, u8 *m, u8 *e) {
  __std_reverse_trivially_swappable_1(p, m);
  __std_reverse_trivially_swappable_1(m, e);
  __std_reverse_trivially_swappable_1(p, e);
}
}

// Allocation, by the names that the compiler uses.
namespace std {
enum class align_val_t : usize {};
struct nothrow_t {};
extern const nothrow_t nothrow{};
class _Facet_base;
void _Facet_Register(_Facet_base *) {}
}
void *operator new(usize n) { void *p = malloc(n ? n : 1); if (!p) abort(); return p; }
void *operator new[](usize n) { return operator new(n); }
void *operator new(usize n, const std::nothrow_t &) noexcept { return malloc(n ? n : 1); }
void *operator new[](usize n, const std::nothrow_t &) noexcept { return malloc(n ? n : 1); }
void *operator new(usize n, std::align_val_t a) { void *p = _aligned_malloc(n ? n : 1, (usize)a); if (!p) abort(); return p; }
void *operator new[](usize n, std::align_val_t a) { return operator new(n, a); }
void *operator new(usize n, std::align_val_t a, const std::nothrow_t &) noexcept { return _aligned_malloc(n ? n : 1, (usize)a); }
void *operator new[](usize n, std::align_val_t a, const std::nothrow_t &) noexcept { return _aligned_malloc(n ? n : 1, (usize)a); }
void operator delete(void *p) noexcept { free(p); }
void operator delete[](void *p) noexcept { free(p); }
void operator delete(void *p, const std::nothrow_t &) noexcept { free(p); }
void operator delete[](void *p, const std::nothrow_t &) noexcept { free(p); }
void operator delete(void *p, usize) noexcept { free(p); }
void operator delete[](void *p, usize) noexcept { free(p); }
void operator delete(void *p, std::align_val_t) noexcept { _aligned_free(p); }
void operator delete[](void *p, std::align_val_t) noexcept { _aligned_free(p); }
void operator delete(void *p, usize, std::align_val_t) noexcept { _aligned_free(p); }
void operator delete[](void *p, usize, std::align_val_t) noexcept { _aligned_free(p); }

struct IErrorInfo;
void _set_com_error_handler(void (*)(long, IErrorInfo *)) {}  // No COM call fails here.

struct __type_info_node { void *memory; __type_info_node *next; };
__type_info_node __type_info_root_node;
extern "C" {
// The virtual table of `type_info`, which programs only compare or point to.
extern void *const type_info_table[2] __asm__("??_7type_info@@6B@") = {(void *)nothing, (void *)nothing};
// Arrays of objects with constructors, copies and destructors.
void construct(u8 *p, usize size, usize n, void (*make)(void *), void (*)(void *)) __asm__("??_L@YAXPEAX_K1P6AX0@Z2@Z");
void construct(u8 *p, usize size, usize n, void (*make)(void *), void (*)(void *)) { for (; n--; p += size) make(p); }
void destroy(u8 *p, usize size, usize n, void (*end)(void *)) __asm__("??_M@YAXPEAX_K1P6AX0@Z@Z");
void destroy(u8 *p, usize size, usize n, void (*end)(void *)) { while (n--) end(p + size * n); }
void copy(u8 *p, u8 *q, usize size, usize n, void (*make)(void *, void *), void (*)(void *)) __asm__("??__C@YAXPEAX0_K1P6AX00@ZP6AX0@Z@Z");
void copy(u8 *p, u8 *q, usize size, usize n, void (*make)(void *, void *), void (*)(void *)) { for (; n--; p += size, q += size) make(p, q); }

// Shared by the entry points below.
int __stand_in_start(int (*run)()) {
  _configure_narrow_argv(1);
  _initialize_narrow_environment();
  _configure_wide_argv(1);
  _initialize_wide_environment();
  if (!__tls_guard) __dyn_tls_on_demand_init();
  for (const Hook *h = __xi_a; h < __xi_z; ++h)
    if (*h && ((int (*)()) * h)()) return 255;
  for (const Hook *h = __xc_a; h < __xc_z; ++h)
    if (*h) (*h)();
  exit(run());
}
int __stand_in_argc() { return *__p___argc(); }
char **__stand_in_argv() { return *__p___argv(); }
wchar_t **__stand_in_wide_argv() { return *__p___wargv(); }
char **__stand_in_environment() { return _get_initial_narrow_environment(); }
}
