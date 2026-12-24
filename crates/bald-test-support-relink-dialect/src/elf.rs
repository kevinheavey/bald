//! The parts of a unit that only ELF units have. A function's base picks
//! which of them go with it, so an edit gives and takes them.

/// Functions of libm, by the versions the library has given them.
const MATH: [&str; 4] = ["cos", "exp", "cbrt", "pow"];

/// Few functions have each: a program that has one gets a full link for
/// edits that would patch another.
fn reads_bounds(base: u32) -> bool {
    base % 30 == 14
}

fn math(base: u32) -> Option<&'static str> {
    (base % 21 == 4).then(|| MATH[(base / 21) as usize % MATH.len()])
}

/// What goes before function `name` of unit `id`: a reader of the image's data
/// bounds, which the hub asks about every writable global.
pub fn before(id: u32, name: &str, base: u32) -> String {
    if !reads_bounds(base) {
        return String::new();
    }
    format!(
        "extern char __bss_start[], _edata[], _end[];\n\
         __attribute__((noinline)) unsigned fuzz_within_{id}_{name}(const volatile void *p) {{\n  \
         const char *c = (const char *)p;\n  return (c < _edata) | (c >= __bss_start) << 1 | (c < _end) << 2;\n}}\n"
    )
}

/// Statements of a function, which has `a`: a call into a second library.
pub fn body(base: u32) -> String {
    math(base).map_or_else(String::new, |callee| {
        if callee == "pow" {
            "  a += (unsigned)(__builtin_pow((double)(a & 7u), 1.5) * 64.0);\n".to_owned()
        } else {
            format!("  a += (unsigned)(__builtin_{callee}((double)(a & 7u)) * 64.0 + 64.0);\n")
        }
    })
}

/// What follows a function: for some, a constructor or a destructor, most of
/// them with a priority. Each tells that it ran, in its order.
pub fn after(id: u32, name: &str, base: u32) -> String {
    let priority = match base / 12 % 4 {
        0 => String::new(),
        by => format!("({})", 200 + by),
    };
    match base % 12 {
        1 => format!(
            "extern unsigned fuzz_order;\n\
             __attribute__((constructor{priority})) static void fuzz_start_{id}_{name}(void) \
             {{ fuzz_order = fuzz_order * 31u + {}u; }}\n",
            base + id * 100
        ),
        4 => format!(
            "extern int printf(const char *, ...);\n\
             __attribute__((destructor{priority})) static void fuzz_stop_{id}_{name}(void) \
             {{ printf(\"stop {id} %u\\n\", {base}u); }}\n"
        ),
        _ => String::new(),
    }
}

/// The hub's declaration of the reader and its questions, which it asks where
/// `guard` allows; `weak` is the attribute of a function that may be missing.
pub fn asked<'a>(
    (id, name, base): (u32, &str, u32),
    weak: &str,
    guard: impl Fn(&str) -> String,
    globals: impl Iterator<Item = &'a str>,
) -> (String, String) {
    if !reads_bounds(base) {
        return Default::default();
    }
    let reader = format!("fuzz_within_{id}_{name}");
    let ask = |global: &str| format!("  {}h = h * 31u + {reader}({global});\n", guard(&reader));
    (format!("unsigned {reader}(const volatile void *){weak};\n"), globals.map(ask).collect())
}
