//! Random programs for the WebAssembly option campaign: several C++ units
//! and sometimes an assembly unit, placed as objects, archive members or
//! `--start-lib` groups. Every exported `t*` returns a number that shows
//! what one feature of the link did, without depending on addresses.
use anyhow::Result;
use bald_test_support_fuzz::{Case, Rng, checked};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

pub const FUNCTIONS: [&str; 6] = ["s0", "s1", "s2", "s3", "s4", "s5"];
pub const DATA: [&str; 4] = ["d0", "d1", "d2", "d3"];
/// Result type, parameters, arguments of a call from `x`, and a result made from `x`.
const TYPES: [(&str, &str, &str, &str); 6] = [
    ("int", "int x", "x", "x"),
    ("long long", "long long x", "x", "x"),
    ("double", "float x, int y", "x, 2", "x + y"),
    ("void", "int *x", "&x", "*x"),
    ("pair", "pair x, int y", "pair{x, 3}, 1", "x.a + x.b + y"),
    ("int", "int x, ...", "x, 5, 6", "x"),
];
/// The type a rare unit gives a function in place of its own.
const VARIANT: (&str, &str, &str, &str) = ("int", "int x, int y, int z", "x, 1, 2", "x + z");
const STRINGS: [&str; 8] =
    ["hello world", "world", "ld", "", "a\\0b", "aligned", "the quick brown fox jumps over the lazy dog", "dog"];

/// What the objects need of a link.
#[derive(Default, Clone)]
pub struct Shape {
    pub wide: bool,
    pub pic: bool,
    pub atomics: bool,
    pub variants: bool,
    pub duplicates: bool,
    /// Names that some unit declares hidden.
    pub hidden: BTreeSet<String>,
    pub exceptions: bool,
    /// Whether some unit has debug sections.
    pub debug: bool,
    pub destructors: Option<bool>,
    /// Names that nothing defines, though a strong reference needs them.
    pub undefined: BTreeSet<String>,
    pub features: BTreeMap<&'static str, usize>,
}

pub struct Program {
    pub shape: Shape,
    /// Link arguments for the inputs. Each item is a run that stays together.
    pub items: Vec<Vec<String>>,
}

impl Program {
    /// Whether some unit declares data hidden.
    pub fn hides_data(&self) -> bool {
        self.shape.hidden.iter().any(|name| name.starts_with('d'))
    }
}

struct Writer<'a> {
    unit: usize,
    body: String,
    tests: usize,
    shape: &'a mut Shape,
}

impl Writer<'_> {
    /// Export a function that returns `expression`, a statement or a value of `x`.
    fn test(&mut self, feature: &'static str, body: &str) {
        let (unit, n) = (self.unit, self.tests);
        self.tests += 1;
        *self.shape.features.entry(feature).or_default() += 1;
        let _ =
            writeln!(self.body, "EXPORT(t{unit}_{n}_{feature}) int t{unit}_{n}(void) {{ int x = {}; {body} }}", n + 2);
    }
    fn line(&mut self, line: &str) {
        self.body.push_str(line);
        self.body.push('\n');
    }
}

const PRELUDE: &str = r#"
#define EXPORT(n) extern "C" __attribute__((export_name(#n), noinline))
#define WEAK __attribute__((weak))
#define NOINLINE __attribute__((noinline))
typedef __UINTPTR_TYPE__ uptr;
struct pair { int a, b; };
template <class T> static NOINLINE int hash(const T *s, int n) {
  unsigned h = 7;
  for (int i = 0; i < n; i++) h = h * 31 + (unsigned)s[i];
  return h;
}
static NOINLINE int length(const char *s) {
  int n = 0;
  while (s[n++]) {}
  return n;
}
extern "C" { extern int seen; extern int calls; }
"#;

/// What throwing and catching need of a C++ library.
const THROW: &str = r#"
extern "C" {
int may_throw(int x) { if (x % 2) __builtin_wasm_throw(0, &x); return x; }
void *__cxa_begin_catch(void *p) { return p; }
void __cxa_end_catch() {}
int __gxx_personality_wasm0, __wasm_lpad_context[4];
int _Unwind_CallPersonality(void *) { return 0; }
}
namespace std { void terminate() noexcept { __builtin_trap(); } }
"#;

/// Which unit defines each name strongly.
type Owners = BTreeMap<&'static str, usize>;

fn functions(w: &mut Writer<'_>, rng: &mut Rng, owners: &Owners) {
    for (i, name) in FUNCTIONS.into_iter().enumerate() {
        let variant = rng.chance(0.02);
        let (result, parameters, arguments, value) = if variant { VARIANT } else { TYPES[i % TYPES.len()] };
        w.shape.variants |= variant;
        let unit = w.unit;
        let returned = match result {
            "void" => format!("*x += {unit} + {i} * 10;"),
            "pair" => format!("return pair{{{value}, {unit}}};"),
            _ => format!("return {value} + {unit} * 100 + {i};"),
        };
        let owner = owners.get(name);
        // wasm-ld gives hidden missing symbols an address in PIC code, and
        // for data takes the visibility that the first file gives.
        let hidden = if owner.is_some() && rng.chance(0.15) { "__attribute__((visibility(\"hidden\"))) " } else { "" };
        if !hidden.is_empty() {
            w.shape.hidden.insert(name.to_owned());
        }
        let define = if owner == Some(&unit) {
            ""
        } else if rng.chance(0.2) {
            "WEAK "
        } else {
            if rng.chance(0.4) {
                continue;
            }
            // Declared only: weakly if nothing has to define it.
            let weak = rng.chance(0.3) || (owner.is_none() && rng.chance(0.9));
            if !weak && owner.is_none() {
                w.shape.undefined.insert(name.to_owned());
            }
            let attribute = if weak { "WEAK " } else { "" };
            w.line(&format!("extern \"C\" {hidden}{attribute}{result} {name}({parameters});"));
            let guard = if weak { format!("if (!{name}) return -1; ") } else { String::new() };
            call(w, name, result, arguments, &guard);
            continue;
        };
        w.line(&format!(
            "extern \"C\" {hidden}{define}NOINLINE {result} {name}({parameters}) {{ calls++; {returned} }}"
        ));
        if rng.chance(0.6) {
            call(w, name, result, arguments, "");
        }
    }
}

fn call(w: &mut Writer<'_>, name: &str, result: &str, arguments: &str, guard: &str) {
    let body = match result {
        "void" => format!("{guard}{name}({arguments}); return x;"),
        "pair" => format!("{guard}pair p = {name}({arguments}); return p.a * 100 + p.b;"),
        _ => format!("{guard}return {name}({arguments});"),
    };
    w.test("call", &body);
}

fn data(w: &mut Writer<'_>, rng: &mut Rng, owners: &Owners) {
    for (i, name) in DATA.into_iter().enumerate() {
        let (unit, size) = (w.unit, 4 + 40 * i);
        let owner = owners.get(name);
        let hidden = if owner.is_some() && rng.chance(0.15) { "__attribute__((visibility(\"hidden\"))) " } else { "" };
        if !hidden.is_empty() {
            w.shape.hidden.insert(name.to_owned());
        }
        let align = 1 << rng.int(2, 8);
        if owner == Some(&unit) || rng.chance(0.15) {
            let weak = if owner == Some(&unit) { "" } else { "WEAK " };
            let value = match rng.below(3) {
                // In .bss, which only its writer fills.
                0 => String::new(),
                1 => format!(" = {{{}, {}, 3}}", unit + 1, i),
                _ => format!(" = {{[0 ... {}] = {}}}", size - 1, unit + 1),
            };
            w.line(&format!("extern \"C\" {{ alignas({align}) {hidden}{weak}int {name}[{size}]{value}; }}"));
        } else if rng.chance(0.6) {
            let weak = rng.chance(0.2) || (owner.is_none() && rng.chance(0.9));
            if !weak && owner.is_none() {
                w.shape.undefined.insert(name.to_owned());
            }
            w.line(&format!(
                "extern \"C\" {{ {hidden}{}extern int {name}[{size}]; }}",
                if weak { "WEAK " } else { "" }
            ));
        } else {
            continue;
        }
        let k = rng.below(size);
        match rng.below(4) {
            0 => w.test("data", &format!("return {name} ? {name}[{k}] * 10 + x : -1;")),
            1 => w.test("data_store", &format!("if (!{name}) return -1; return ({name}[(x + {k}) % {size}] += x);")),
            2 => {
                w.line(&format!("static int *const volatile at{i} = &{name}[{k}];"));
                w.test("data_pointer", &format!("return {name} ? *at{i} * 10 + (at{i} == &{name}[{k}]) : -1;"));
            }
            _ => {
                w.line(&format!("extern \"C\" {{ WEAK int *shared_at{i} = &{name}[{k}]; }}"));
                w.test("data_pointer", &format!("return {name} ? *shared_at{i} * 10 + (shared_at{i} - {name}) : -1;"));
            }
        }
    }
}

fn features(w: &mut Writer<'_>, rng: &mut Rng) {
    let unit = w.unit;
    if rng.chance(0.6) {
        for _ in 0..rng.int(1, 4) {
            let s = rng.choice(&STRINGS);
            let prefix = rng.choice(&["", "", "", "u", "U"]);
            let offset = if s.len() > 3 && rng.chance(0.3) { 2 } else { 0 };
            w.test("string", &format!("auto *volatile s = {prefix}\"{s}\"; return hash(s + {offset}, sizeof {prefix}\"{s}\" / sizeof *s - {offset});"));
        }
    }
    if rng.chance(0.3) {
        let id = w.tests;
        let table: Vec<_> = (0..rng.int(1, 5)).map(|_| format!("\"{}\"", rng.choice(&STRINGS))).collect();
        w.line(&format!("static const char *const volatile names{id}[] = {{{}}};", table.join(", ")));
        w.test(
            "string_table",
            &format!("int h = x; for (auto s : names{id}) h = h * 3 + hash(s, length(s)); return h;"),
        );
    }
    if rng.chance(0.4) {
        // COMDAT functions and variables, with a static that is made once.
        w.line("int next_id();");
        if unit == 0 {
            w.line("int next_id() { static int id; return ++id; }");
        }
        let flavor = rng.choice(&["int", "short", "long long"]);
        w.line("template <class T> struct Shared { static int count; static const char *name; T value; NOINLINE T bump(T x) { return x + ++count + sizeof(T); } virtual NOINLINE T get() { return value; } };");
        w.line("template <class T> int Shared<T>::count = 40; template <class T> const char *Shared<T>::name = \"shared name\";");
        w.line("inline NOINLINE int twice(int x) { static int memory[3] = {1, 2, 3}; return x * 2 + memory[1]++; }");
        w.line("inline int inline_data[5] = {1, 2, 3, 4, 5};");
        w.test("comdat", &format!("return Shared<{flavor}>().bump(x) * 100 + twice(x);"));
        w.test("comdat_data", &format!("Shared<{flavor}> s; s.value = 9; Shared<{flavor}> *volatile p = &s; return hash(Shared<{flavor}>::name, 11) + p->get() + inline_data[x % 5]++;"));
    }
    if rng.chance(0.35) {
        w.line(&format!("static NOINLINE int one{unit}(int x) {{ return x + 1; }} static NOINLINE int two{unit}(int x) {{ return x * 2; }}"));
        w.line(&format!("static int (*volatile steps{unit}[])(int) = {{one{unit}, two{unit}, one{unit}, nullptr}};"));
        w.test(
            "pointer",
            &format!("int n = 0; for (auto *p = steps{unit}; *p; p++, n++) x = (*p)(x); return x * 10 + n;"),
        );
        w.test(
            "pointer_identity",
            &format!("return (steps{unit}[0] == steps{unit}[2]) * 10 + (steps{unit}[0] == steps{unit}[1]);"),
        );
        w.line(&format!("typedef int (*step)(int); inline NOINLINE int shared_step(int x) {{ return x - 4; }} step address_of_{}();", (unit + 1) % 2));
        if unit < 2 {
            w.line(&format!("step address_of_{unit}() {{ return shared_step; }}"));
        }
    }
    if rng.chance(0.35) {
        let (section, kind) = rng.choice(&[("entries", ""), ("other", "const ")]);
        let kind = if section == "other" {
            "const "
        } else {
            let _ = kind;
            ""
        };
        let retain = if rng.chance(0.5) { ", retain" } else { "" };
        let id = format!("{unit}_{}", w.tests);
        // Not local: wasm-ld collects local symbols even if they are used.
        w.line(&format!(
            "extern __attribute__((section(\"{section}\"), used{retain})) {kind}int entry{id}[{}] = {{{}, 5}};",
            rng.int(2, 4),
            unit * 10 + 1
        ));
        w.line(&format!("extern \"C\" {{ extern {kind}int __start_{section}[], __stop_{section}[]; }}"));
        w.test("section", &format!("for (auto *p = __start_{section}; p < __stop_{section}; p++) x += *p; return x * 100 + (__stop_{section} - __start_{section});"));
    }
    if rng.chance(0.4) {
        for n in 0..rng.int(1, 3) {
            let priority = rng.choice(&["", "(101)", "(200)", "(65534)"]);
            w.line(&format!(
                "__attribute__((constructor{priority})) static void init{unit}_{n}() {{ seen = seen * 5 + {}; }}",
                unit * 3 + n
            ));
        }
    }
    if rng.chance(0.3) {
        w.line(&format!("struct Early{unit} {{ int v; NOINLINE Early{unit}(int x) : v(x + seen) {{ seen = seen * 7 + 1; }} }} early{unit}({unit});"));
        w.test("constructor", &format!("return early{unit}.v;"));
    }
    if rng.chance(0.3) {
        let id = rng.below(3);
        let value = if rng.chance(0.5) { format!(" = {}", id + 5) } else { String::new() };
        match rng.below(3) {
            0 => w.line(&format!("static thread_local volatile int tls{id}{value};")),
            1 => w.line(&format!("inline thread_local constinit int tls{id} = {};", id + 9)),
            _ => w.line(&format!(
                "static thread_local volatile long long pad{id} = 1; static thread_local volatile int tls{id}{value};"
            )),
        }
        w.test("tls", &format!("tls{id} = tls{id} + 3; return tls{id} * 10 + ((uptr)&tls{id} % 4 == 0);"));
    }
    if rng.chance(0.3) {
        let name = rng.choice(&["h0", "h1"]);
        let (module, field) = rng.choice(&[("host", "print"), ("env", "print"), ("host", "h1"), ("odd module", "é")]);
        w.line(&format!("extern \"C\" __attribute__((import_module(\"{module}\"), import_name(\"{field}\"))) int {name}_{}(int, double);", module.len() + field.len()));
        w.test("import", &format!("return {name}_{}(x, 2.5);", module.len() + field.len()));
    }
    if rng.chance(0.3) {
        let id = w.tests;
        let size = rng.choice(&[1, 3, 100, 4096, 65536, 70001]);
        let align = 1 << rng.int(0, 12);
        w.line(&format!("alignas({align}) static volatile char zeros{id}[{size}];"));
        w.test("bss", &format!("int n = 0; for (int i = 0; i < {size}; i += 1 + i / 8) n += zeros{id}[i]; zeros{id}[{size} - 1] = 0; return n * 10 + ((uptr)zeros{id} % {align} == 0);"));
    }
    if rng.chance(0.25) {
        let id = format!("{unit}_{}", w.tests);
        w.line(&format!("extern \"C\" {{ NOINLINE int original{id}(int x) {{ return x * 6; }} {}int alias{id}(int) __attribute__((alias(\"original{id}\"))); int table{id}[] = {{4, 5, 6}}; extern int again{id}[3] __attribute__((alias(\"table{id}\"))); }}", rng.choice(&["", "WEAK "])));
        w.test("alias", &format!("auto *volatile f = alias{id}; again{id}[1]++; return f(x) * 100 + table{id}[1] * 10 + (f == original{id});"));
    }
    if rng.chance(0.2) {
        w.line("extern \"C\" { extern unsigned char __heap_base, __heap_end, __data_end, __global_base, __stack_low, __stack_high, __dso_handle; }");
        let tests = [
            "return ((uptr)&__heap_base >= (uptr)&__data_end) + 2 * ((uptr)&__heap_base % 16 == 0);",
            "volatile char room[64]; room[x] = 1; return (&room[0] >= (char *)&__stack_low) + 2 * (&room[0] < (char *)&__stack_high) + 4 * (((uptr)&__stack_high - (uptr)&__stack_low) % 16);",
            "return ((uptr)&__heap_end >= (uptr)&__heap_base) + 2 * ((uptr)&__heap_end == __builtin_wasm_memory_size(0) * 65536);",
            "return ((uptr)&__data_end >= (uptr)&__global_base);",
            "return (uptr)&__heap_base > (uptr)hash<char>;",
        ];
        let test = rng.choice(&tests);
        w.test("linker_symbol", test);
    }
    if rng.chance(0.2) {
        w.test("float", "volatile double a = 0.1 * x; volatile float b = 3.25f; return (int)(a * 1000 + b * 4 + __builtin_sqrt(a));");
    }
    if rng.chance(0.15) {
        let id = w.tests;
        w.line(&format!("static NOINLINE int switched{id}(int x) {{ switch (x) {{ case 0: return 3; case 1: return 77; case 2: return 5; case 3: return 1009; case 4: return -4; case 5: return 6; case 6: return seen; default: return 0; }} }}"));
        w.test("switch", &format!("return switched{id}(x) + switched{id}(x + 1);"));
    }
    if rng.chance(0.12) {
        // Indices and sizes that cross the lengths of LEB128 numbers.
        let count = rng.choice(&[60, 100, 120, 127, 128, 129, 200, 300]);
        let id = format!("{unit}_{}", w.tests);
        let (mut functions, mut names) = (String::new(), String::new());
        for i in 0..count {
            let _ = writeln!(functions, "static NOINLINE int many{id}_{i}(int x) {{ return x * {i} + seen; }}");
            let _ = write!(names, "many{id}_{i}, ");
        }
        w.line(&functions);
        w.line(&format!("static int (*volatile many{id}[])(int) = {{{names}}};"));
        w.test("many", &format!("for (auto f : many{id}) x = x * 7 + f(3); return x + many{id}_{}(x);", count - 1));
    }
    if w.shape.exceptions && rng.chance(0.6) {
        w.line("extern \"C\" int may_throw(int); struct Guard { int *p; NOINLINE ~Guard() { ++*p; } };");
        w.test(
            "exception",
            "int n = 0; try { Guard g{&n}; x = may_throw(x); } catch (...) { return n + 40; } return x * 10 + n;",
        );
    }
    if rng.chance(0.15) {
        w.test("vector", "volatile int n = 40; int a[40]; for (int i = 0; i < n; i++) a[i] = i * x; int s = 0; for (int i = 0; i < 40; i++) s += a[i] * 3; return s;");
    }
    if rng.chance(0.04) && w.shape.destructors.replace(true).is_none() {
        w.line("extern \"C\" void __wasm_call_dtors() { seen += 1000; }");
    }
    w.test("seen", "return seen;");
}

/// Globals, tables, data and custom sections that C++ cannot write.
fn assembly(rng: &mut Rng, shape: &mut Shape) -> String {
    let word = if shape.wide { "i64" } else { "i32" };
    let mut s = format!(
        ".globaltype __stack_pointer, {word}\n.globaltype count, i32\n.globl count\n.section .custom_section.notes,\"\",@\n.ascii \"note{}\"\n",
        rng.below(9)
    );
    let mut export = |s: &mut String, name: &'static str, body: &str| {
        *shape.features.entry(name).or_default() += 1;
        let _ = write!(
            s,
            ".section .text.{name},\"\",@\n.globl {name}\n.type {name},@function\n.export_name {name}, ta_{name}\n{name}:\n.functype {name} () -> (i32)\n{body}\nend_function\n"
        );
    };
    if rng.chance(0.7) {
        export(&mut s, "asm_global", "global.get count\ni32.const 3\ni32.add\nglobal.set count\nglobal.get count");
    }
    s += "count:\n";
    if !shape.wide && rng.chance(0.6) {
        s += ".tabletype refs, externref\n.globl refs\nrefs:\n";
        export(&mut s, "asm_table", "ref.null_extern\ni32.const 4\ntable.grow refs\ndrop\ntable.size refs");
    }
    if rng.chance(0.6) {
        let align = rng.int(0, 5);
        let flags = rng.choice(&["", "S"]);
        let directive = if flags == "S" { ".asciz \"asm string\"" } else { ".int32 11\n.int32 22\n.int32 33" };
        let _ = write!(
            s,
            ".section .data.mine,\"{flags}\",@\n.p2align {align}\n.globl mine\n.type mine,@object\nmine:\n{directive}\n.size mine, {}\n",
            if flags == "S" { 11 } else { 12 }
        );
        export(
            &mut s,
            "asm_data",
            &format!("{word}.const mine+4\ni32.load 0\n{word}.const 0\ni32.load mine+8:p2align=0\ni32.add")
                .replace("+8", if flags == "S" { "+6" } else { "+8" }),
        );
    }
    if rng.chance(0.4) {
        s += ".section .init_array.7,\"\",@\n";
        let _ = writeln!(
            s,
            ".p2align {}\n.int{} asm_init",
            if shape.wide { 3 } else { 2 },
            if shape.wide { 64 } else { 32 }
        );
        s += ".section .text.asm_init,\"\",@\n.type asm_init,@function\nasm_init:\n.functype asm_init () -> ()\nglobal.get count\ni32.const 100\ni32.add\nglobal.set count\nend_function\n";
    }
    if rng.chance(0.3) {
        s += ".globaltype outer, i32, immutable\n.import_module outer, host\n.import_name outer, number\n";
        export(&mut s, "asm_import_global", "global.get outer");
    }
    s
}

fn compiler_flags(rng: &mut Rng, shape: &mut Shape) -> Vec<&'static str> {
    let mut flags = vec!["-std=c++20", "-fno-rtti", "-ffreestanding", "-fno-threadsafe-statics", "-w"];
    flags.push(rng.choice(&["-O0", "-O1", "-O1", "-O2", "-Os"]));
    if shape.exceptions {
        flags.extend(["-fexceptions", "-fwasm-exceptions"]);
    } else {
        flags.push("-fno-exceptions");
    }
    if shape.pic {
        flags.push("-fPIC");
    }
    if shape.atomics {
        flags.extend(["-matomics", "-mbulk-memory"]);
    } else if rng.chance(0.2) {
        flags.push(rng.choice(&["-mbulk-memory", "-msign-ext", "-mnontrapping-fptoint", "-mmultivalue", "-msimd128"]));
    }
    if rng.chance(0.2) {
        shape.debug = true;
        flags.push("-g");
    }
    if rng.chance(0.15) {
        flags.push(rng.choice(&["-fno-data-sections", "-fno-function-sections", "-fmerge-all-constants"]));
    }
    flags
}

/// The code generator of the reference's LLVM. Clang 18 indexes a wasm64
/// function table with 32 bits, but wasm-ld 23 always makes a 64-bit one.
pub fn llc() -> PathBuf {
    llvm_tool("llc")
}

/// A tool of the reference's LLVM. Older ones do not read all that it writes.
pub fn llvm_tool(name: &str) -> PathBuf {
    let lld = bald_test_support_lld::reference_lld_path(bald_test_support_lld::Flavor::WasmLd);
    let real = lld.canonicalize().unwrap_or(lld);
    real.with_file_name(name)
}

pub fn generate(c: &Case, rng: &mut Rng) -> Result<Program> {
    let units = rng.int(2, 5);
    let mut shape = Shape {
        wide: rng.chance(0.15) && llc().is_file(),
        pic: rng.chance(0.3),
        atomics: rng.chance(0.15),
        ..Shape::default()
    };
    // Clang 18 marks exception code in a way that the newer code generator does not read.
    shape.exceptions = !shape.wide && rng.chance(0.15);
    let mut owners = Owners::new();
    for name in FUNCTIONS.iter().chain(&DATA) {
        if rng.chance(0.85) {
            owners.insert(name, rng.below(units));
        }
    }
    let triple = if shape.wide { "wasm64" } else { "wasm32" };
    let mut objects = Vec::new();
    for unit in 0..units {
        let mut w = Writer { unit, body: PRELUDE.to_owned(), tests: 0, shape: &mut shape };
        if unit == 0 {
            w.line("extern \"C\" { int seen = 1; int calls; }");
        }
        functions(&mut w, rng, &owners);
        data(&mut w, rng, &owners);
        features(&mut w, rng);
        if unit > 0 && rng.chance(0.01) {
            w.line("extern \"C\" { int calls = 2; }");
            w.shape.duplicates = true;
        }
        let body = w.body;
        c.write(format!("m{unit}.cc"), body)?;
        let flags = compiler_flags(rng, &mut shape);
        objects.push(format!("m{unit}.o"));
        compile(c, unit, &flags, shape.wide)?;
    }
    if rng.chance(0.4) {
        c.write("asm.s", assembly(rng, &mut shape))?;
        let mut cmd = c.cmd("clang");
        cmd.args([&format!("--target={triple}"), "-mreference-types", "-c", "asm.s", "-o", "asm.o"]);
        if shape.atomics {
            cmd.args(["-matomics", "-mbulk-memory"]);
        }
        checked(&mut cmd, 60, false)?;
        objects.push("asm.o".into());
    }
    if shape.exceptions {
        c.write(format!("m{units}.cc"), THROW)?;
        compile(c, units, &compiler_flags(rng, &mut shape), false)?;
        objects.push(format!("m{units}.o"));
        if shape.pic && rng.chance(0.7) {
            // Other code defines the tag wherever it is used.
            c.write("tag.s", ".globl __cpp_exception\n.tagtype __cpp_exception i32\n__cpp_exception:\n")?;
            checked(
                c.cmd("clang").args(["--target=wasm32", "-mexception-handling", "-c", "tag.s", "-o", "tag.o"]),
                60,
                false,
            )?;
            objects.push("tag.o".into());
        }
    }
    Ok(Program { items: place(c, rng, objects)?, shape })
}

fn compile(c: &Case, unit: usize, flags: &[&str], wide: bool) -> Result<()> {
    let (source, object) = (format!("m{unit}.cc"), format!("m{unit}.o"));
    if !wide {
        checked(
            c.cmd("clang++").args(["--target=wasm32"]).args(flags).args(["-c", &source, "-o", &object]),
            60,
            false,
        )?;
        return Ok(());
    }
    let bitcode = format!("m{unit}.bc");
    checked(
        c.cmd("clang++").args(["--target=wasm64"]).args(flags).args(["-c", "-emit-llvm", &source, "-o", &bitcode]),
        60,
        false,
    )?;
    let mut llc = c.cmd(llc());
    llc.args(["-filetype=obj", "-data-sections", "-function-sections", &bitcode, "-o", &object]);
    if flags.contains(&"-fPIC") {
        llc.arg("-relocation-model=pic");
    }
    checked(&mut llc, 60, false)?;
    Ok(())
}

/// Spread the objects over the command line.
fn place(c: &Case, rng: &mut Rng, objects: Vec<String>) -> Result<Vec<Vec<String>>> {
    let mut items: Vec<Vec<String>> = Vec::new();
    let mut libraries: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for object in objects {
        match rng.choice(&["eager", "eager", "eager", "one", "two", "lazy"]) {
            "eager" => items.push(vec![object]),
            "lazy" => items.push(vec!["--start-lib".into(), object, "--end-lib".into()]),
            library => libraries.entry(library).or_default().push(object),
        }
    }
    for (library, mut members) in libraries {
        rng.shuffle(&mut members);
        let archive = format!("lib{library}.a");
        checked(
            c.cmd("llvm-ar").arg(rng.choice(&["rc", "rcs", "rcST", "rcT"])).arg(&archive).args(&members),
            60,
            false,
        )?;
        let name = if rng.chance(0.5) { archive } else { format!("-l{library}") };
        items.push(match rng.below(6) {
            0 => vec!["--whole-archive".into(), name, "--no-whole-archive".into()],
            1 => vec![name.clone(), name],
            _ => vec![name],
        });
    }
    rng.shuffle(&mut items);
    if !items.iter().any(|item| item.len() == 1 && item[0].ends_with(".o")) {
        items.insert(0, vec!["m0.o".into()]);
        if items.iter().flatten().filter(|a| *a == "m0.o").count() > 1 {
            // Already in a group, which would then define everything twice.
            items.retain(|item| !(item.len() == 3 && item[1] == "m0.o"));
        }
    }
    items.insert(0, vec!["-L.".into()]);
    Ok(items)
}
