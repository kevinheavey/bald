// Values, instructions and tables beyond the first version of WebAssembly.
#include "host.h"
#include <wasm_simd128.h>
typedef __externref_t ref;
static ref refs[0];
EXPORT void keep(int at, ref value) {
  if (at >= __builtin_wasm_table_size(refs)) __builtin_wasm_table_grow(refs, value, at + 1);
  __builtin_wasm_table_set(refs, at, value);
}
EXPORT ref fetch(int at) { return __builtin_wasm_table_get(refs, at); }

const v128_t constant = (v128_t)(__i32x4){1, 2, 3, 4};
__attribute__((noinline)) v128_t add(v128_t a, v128_t b) { return wasm_i32x4_add(a, b); }
v128_t (*volatile vector)(v128_t, v128_t) = add;

__attribute__((noinline)) static long long even(long long n);
__attribute__((noinline)) static long long odd(long long n) {
  if (!n) return 0;
  __attribute__((musttail)) return even(n - 1);
}
static long long even(long long n) {
  if (!n) return 1;
  __attribute__((musttail)) return odd(n - 1);
}
struct pair { long long a; double b; };
double (*volatile floating)(float, double);
static double mix(float a, double b) { return a * 2 + b; }
static char copied[300], source[300];

EXPORT void run(void) {
  v128_t sum = vector(constant, wasm_i32x4_splat(10));
  report("vector", wasm_i32x4_extract_lane(sum, 0) * 100 + wasm_i32x4_extract_lane(sum, 3));
  // Overflows the stack without tail calls.
  report("tail calls", even(1000000));
  floating = mix;
  report_float("floating", floating(1.25f, 0.5));
  for (int i = 0; i < 300; i++) source[i] = i;
  __builtin_memcpy(copied, source, 300);
  report("copied", copied[299]);
}
