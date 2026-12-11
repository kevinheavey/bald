pub(super) const SOURCES: &[(&str, &str)] = &[
    ("calls.c", include_str!("../../../../scripts/fixtures/link-inputs/calls.c")),
    ("helper.c", include_str!("../../../../scripts/fixtures/link-inputs/helper.c")),
    (
        "weak2.c",
        r#"
__attribute__((weak)) int weak_value = 6;
__attribute__((weak)) int shared_weak(int x) { return x + 2; }
int use_weak(int x) { return shared_weak(x) + weak_value; }
"#,
    ),
    (
        "weak3.c",
        r#"
__attribute__((weak)) int shared_weak(int x) { return x + 2; }
int use_weak_again(int x) { return shared_weak(x) * 3; }
"#,
    ),
    (
        "tls.c",
        r#"
__thread int tls_value = 3;
__thread long tls_zero;
extern __thread int tls_elsewhere;
int tls_sum(void) { return tls_value + (int)tls_zero + tls_elsewhere; }
"#,
    ),
    (
        "tls2.c",
        r#"__thread int tls_elsewhere = 9;
"#,
    ),
    (
        "literals.c",
        r#"
typedef float v4 __attribute__((vector_size(16)));
double halve(double x) { return x * 0.5 + 3.25; }
float third(float x) { return x / 3.0f + 1.5f; }
v4 lanes(v4 x) { v4 k = {1.5f, 2.5f, 3.5f, 4.5f}; return x * k; }
const char *greet(int i) { return i ? "hello, world" : "goodbye"; }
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
const int *const_ptr = &counter;
struct pair { const char *name; int *value; } pairs[] = {{"a", &numbers[1]}, {"b", &counter}};
int sum_pairs(void) { return *pairs[0].value + *pairs[1].value + *middle; }
"#,
    ),
    (
        "common.c",
        r#"int tentative_a; int tentative_b[32];
int touch(void) { return tentative_a + tentative_b[3]; }
"#,
    ),
    (
        "objects.cpp",
        concat!(
            include_str!("../../../../scripts/fixtures/link-inputs/objects.cpp"),
            r#"int thrower(int x) { if (x > 3) throw x; return x; }
int catcher(int x) { try { return thrower(x); } catch (int y) { return -y; } }
"#
        ),
    ),
];
