// Shared memory without a C library. The host gives each thread a stack.
#include <stddef.h>
_Thread_local int mine = 7;
_Thread_local int zero;
_Thread_local _Alignas(32) char aligned[4] = "abc";
static int total;
static int ready[4] = {1, 2, 3, 4};
static char bss[70000];
static _Alignas(16) char memory[1 << 20];
static size_t used;

void __wasm_init_tls(void *);
#define EXPORT(name) __attribute__((export_name(#name))) name

void *EXPORT(allocate)(size_t size) {
  return memory + __atomic_fetch_add(&used, (size + 63) / 64 * 64, __ATOMIC_SEQ_CST);
}
void *EXPORT(new_tls)(void) {
  size_t align = __builtin_wasm_tls_align();
  if (align < 32) return 0;
  return (void *)(((size_t)allocate(__builtin_wasm_tls_size() + align) + align - 1) / align * align);
}
void EXPORT(start_thread)(void *tls) { __wasm_init_tls(tls); }
int EXPORT(work)(int id) {
  if (mine != 7 || zero || (size_t)aligned % 32 || aligned[2] != 'c') return -1;
  for (int i = 0; i < 10000; i++) {
    mine += id;
    zero++;
    __atomic_fetch_add(&total, 1, __ATOMIC_SEQ_CST);
  }
  return mine + zero + ready[id];
}
int EXPORT(read_total)(void) { return total + bss[69999]; }
// A second instance must not initialize the shared data again.
void EXPORT(change)(void) { ready[0] = 1000; }
int *EXPORT(tls_address)(void) { return &mine; }
