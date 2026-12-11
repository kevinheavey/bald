pub(super) const SOURCES: &[(&str, &str)] = &[
    (
        "calls.c",
        r#"
extern int helper(int);
extern int counter;
static const char *names[] = {"zero", "one", "two", "three"};
int table(int x) {
    switch (x) { case 0: return 7; case 1: return 11; case 2: return 13; case 3: return 17;
                 case 4: return 19; case 5: return 23; case 6: return 29; default: return names[x & 3][0]; }
}
int entry(void) { counter += helper(3); return table(counter) + (int)(long long)names[1]; }
"#,
    ),
    (
        "helper.c",
        r#"
int counter = 1;
static int scratch[64];
double scale = 2.5;
int helper(int x) { scratch[x & 63] += x; return x * (int)scale + scratch[1]; }
"#,
    ),
    (
        "pointers.c",
        r#"
extern int counter;
extern int helper(int);
int numbers[16] = {1, 2, 3, 4};
int *middle = &numbers[5];
int *past = &numbers[16];
int (*callbacks[])(int) = {helper, helper};
struct pair { const char *name; int *value; } pairs[] = {{"a", &numbers[1]}, {"b", &counter}};
int sum_pairs(void) { return *pairs[0].value + *pairs[1].value + *middle + callbacks[1](2); }
"#,
    ),
    (
        "tls.c",
        r#"
__declspec(thread) int tls_value = 3;
__declspec(thread) long long tls_zero;
int tls_sum(void) { return tls_value + (int)tls_zero; }
"#,
    ),
    (
        "comdat1.c",
        r#"
__declspec(selectany) int shared_data = 4;
static inline int shared_fn(int x) { return x + 2; }
int use_shared1(int x) { return shared_fn(x) + shared_data; }
"#,
    ),
    (
        "comdat2.c",
        r#"
__declspec(selectany) int shared_data = 4;
int use_shared2(int x) { return shared_data * x; }
"#,
    ),
    (
        "weak.c",
        r#"
__attribute__((weak)) int weak_fn(int x) { return x + 9; }
int use_weak(int x) { return weak_fn(x); }
"#,
    ),
    (
        "imports.c",
        r#"
__declspec(dllimport) extern int imp_data;
extern int imp_fn(int);
int use_imports(int x) { return imp_fn(x) + imp_data; }
"#,
    ),
    (
        "runtime.c",
        r#"unsigned int _tls_index;
int _fltused;
"#,
    ),
];
