// The function that finds a delayed import at its first call.
typedef unsigned int u32;
typedef unsigned long long u64;
extern "C" {
__declspec(dllimport) void *LoadLibraryA(const char *);
__declspec(dllimport) void *GetProcAddress(void *, const char *);
extern const char __ImageBase[];
struct Delayed { u32 attributes, name, handle, slots, names, bound, unload, time; };

void *__delayLoadHelper2(const Delayed *d, void **slot) {
  void **handle = (void **)(__ImageBase + d->handle);
  if (!*handle) *handle = LoadLibraryA(__ImageBase + d->name);
  u64 entry = ((const u64 *)(__ImageBase + d->names))[slot - (void **)(__ImageBase + d->slots)];
  const char *name = entry >> 63 ? (const char *)(entry & 0xffff) : __ImageBase + (u32)entry + 2;
  void *found = *handle ? GetProcAddress(*handle, name) : 0;
  if (!found) __builtin_trap();
  return *slot = found;
}
}
