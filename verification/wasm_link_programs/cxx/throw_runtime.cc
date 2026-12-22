// Ubuntu's libc++ for WASI throws, but its libc++abi has no exceptions, so
// this supplies the few functions that Clang calls. It throws and catches one object at a time,
// and matches classes with at most one direct base.
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <typeinfo>

struct Header {
  const std::type_info *type;
  void *(*destroy)(void *);
  int handlers;
  bool again;
};
static Header *header(void *object) { return static_cast<Header *>(object) - 1; }
static void *caught[8];
static int depth;

static uint32_t uleb(const uint8_t *&p) {
  uint32_t value = 0;
  for (int shift = 0;; shift += 7) {
    uint8_t byte = *p++;
    value |= uint32_t(byte & 127) << shift;
    if (byte < 128) return value;
  }
}
static int32_t sleb(const uint8_t *&p) {
  uint32_t value = 0;
  int shift = 0;
  uint8_t byte;
  do {
    byte = *p++;
    value |= uint32_t(byte & 127) << shift;
    shift += 7;
  } while (byte >= 128);
  if (shift < 32 && (byte & 64)) value |= ~0u << shift;
  return int32_t(value);
}
static bool matches(const std::type_info *thrown, const std::type_info *wanted) {
  while (thrown) {
    if (*thrown == *wanted) return true;
    if (strcmp(typeid(*thrown).name(), "N10__cxxabiv120__si_class_type_infoE")) return false;
    // The base follows the vtable pointer and the name.
    thrown = reinterpret_cast<const std::type_info *const *>(thrown)[2];
  }
  return false;
}

extern "C" {
// Clang's landing pads fill in the first two and read the third.
struct {
  uint32_t pad;
  const uint8_t *lsda;
  int32_t selector;
} __wasm_lpad_context;

int _Unwind_CallPersonality(void *object) {
  const uint8_t *p = __wasm_lpad_context.lsda;
  __wasm_lpad_context.selector = 0;
  if (!p) return 0;
  // No landing pad base, then the encoding and end of the type table.
  if (*p++ != 0xff || *p++ != 0) abort();
  uint32_t length = uleb(p);
  auto types = reinterpret_cast<const std::type_info *const *>(p + length);
  p++;
  length = uleb(p);
  const uint8_t *actions = p + length;
  uint32_t action = 0;
  for (uint32_t i = 0; i <= __wasm_lpad_context.pad; i++) {
    uleb(p);
    action = uleb(p);
  }
  if (!action) return 0;
  for (p = actions + action - 1;;) {
    int32_t filter = sleb(p);
    const uint8_t *here = p;
    int32_t next = sleb(p);
    const std::type_info *wanted = filter > 0 ? types[-filter] : nullptr;
    if (filter > 0 && (!wanted || matches(header(object)->type, wanted))) {
      __wasm_lpad_context.selector = filter;
      return 0;
    }
    if (!next) return 0;
    p = here + next;
  }
}

void *__cxa_allocate_exception(size_t size) noexcept {
  return static_cast<Header *>(calloc(1, sizeof(Header) + size)) + 1;
}
void __cxa_free_exception(void *object) noexcept { free(header(object)); }
__attribute__((noreturn)) void __cxa_throw(void *object, std::type_info *type, void *(*destroy)(void *)) {
  *header(object) = {type, destroy, 0, false};
  __builtin_wasm_throw(0, object);
}
void *__cxa_begin_catch(void *object) noexcept {
  header(object)->handlers++;
  header(object)->again = false;
  return caught[depth++] = object;
}
void __cxa_end_catch() {
  void *object = caught[--depth];
  if (--header(object)->handlers || header(object)->again) return;
  if (header(object)->destroy) header(object)->destroy(object);
  __cxa_free_exception(object);
}
__attribute__((noreturn)) void __cxa_rethrow() {
  void *object = caught[depth - 1];
  header(object)->again = true;
  __builtin_wasm_throw(0, object);
}
}
