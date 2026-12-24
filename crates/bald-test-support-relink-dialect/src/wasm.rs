//! The parts of a unit that only WebAssembly's C++ units have. A function's
//! base picks which of them it uses.
use crate::Wasm;

/// How many inline functions the units share.
const INLINES: u32 = 3;

/// The inline function `key`, the same in every unit.
fn inline(key: u32) -> String {
    format!(
        "__attribute__((noinline)) inline unsigned fuzz_inline_{key}(unsigned x) {{\n  \
         static unsigned count = {key}u;\n  count += x | 1u;\n  return x * {}u + count;\n}}\n",
        key * 2 + 3
    )
}

/// Whether the unit has a global variable of WebAssembly's own kind, which
/// lies outside memory.
fn has_global(wasm: Wasm, id: u32) -> bool {
    wasm.globals && id % 3 == 1
}

/// What stands before unit `id`'s definitions: inline functions, and in some
/// units a global and a custom section that tells how many functions it has.
/// The first unit has data that only the host reads, by its export, and that
/// is as long as the `first` function's base says.
pub fn before(wasm: Wasm, id: u32, functions: usize, first: u32) -> String {
    let mut text = String::from("extern \"C\" {\nextern unsigned fuzz_order;\n");
    (0..INLINES).filter(|_| wasm.comdats).for_each(|key| text.push_str(&inline(key)));
    if has_global(wasm, id) {
        // Clang 18 fails on a global in a file without functions.
        text.push_str(&format!(
            "unsigned __attribute__((address_space(1))) fuzz_global_{id};\n\
             unsigned fuzz_step_{id}(unsigned x) {{ return fuzz_global_{id} += x; }}\n"
        ));
    }
    if id == 1 {
        text.push_str(&format!("unsigned fuzz_shown[{}] = {{{first}u, 1u}};\n", first % 24 + 2));
    }
    if id % 4 == 2 {
        let section = ".section .custom_section.fuzz,\\\"\\\",@";
        text.push_str(&format!("__asm__(\"{section}\\n.ascii \\\"{id}:{functions};\\\"\\n.text\\n\");\n"));
    }
    text
}

/// Statements of a function of unit `id`, which has `a` and `d`.
pub fn body(wasm: Wasm, id: u32, base: u32) -> String {
    let mut text = String::new();
    if has_global(wasm, id) && base.is_multiple_of(3) {
        text.push_str(&format!("  a ^= fuzz_step_{id}(a);\n"));
    }
    if base.is_multiple_of(5) {
        // A string that other functions' may equal or end in. The size is
        // that of the string, so that reads stay in it.
        let string = format!("{} fuzz text", base / 5 % 7);
        text.push_str(&format!("  a += (unsigned char)\"{string}\"[a % {}u];\n", string.len()));
    }
    if wasm.comdats && base % 4 == 2 {
        // Every unit that calls it holds it in a COMDAT, and its static
        // variable in another.
        text.push_str(&format!("  a ^= fuzz_inline_{}(a);\n", base / 4 % INLINES));
    }
    if base % 7 == 2 {
        // No call gets here.
        text.push_str("  if (d == 1000) __builtin_wasm_throw(0, &a);\n");
    }
    text
}

/// What follows function `name` of unit `id`: for some, a constructor that
/// notes that it ran, in the order its priority gives it.
pub fn after(wasm: Wasm, id: u32, name: &str, base: u32) -> String {
    if !wasm.comdats || base % 6 != 1 {
        return String::new();
    }
    format!(
        "__attribute__((constructor({}))) static void fuzz_start_{id}_{name}(void) \
         {{ fuzz_order = fuzz_order * 31u + {base}u; }}\n",
        200 + base / 6 % 3
    )
}
