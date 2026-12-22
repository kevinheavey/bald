// What c/host.mjs offers to programs without a C library.
#define FROM_HOST(name) __attribute__((import_module("host"), import_name(#name))) name
void FROM_HOST(report)(const char *name, long long value);
void FROM_HOST(report_float)(const char *name, double value);
#define EXPORT __attribute__((visibility("default")))
