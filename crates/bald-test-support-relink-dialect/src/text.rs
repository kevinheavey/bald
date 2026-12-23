//! Pieces of a generated program's C.

use crate::{Dialect, Vis};

/// Render one body operation.
pub fn op(template: u8, k: u32) -> String {
    match template % 5 {
        0 => format!("a += {k}u;"),
        1 => format!("a ^= {k}u;"),
        2 => format!("a = a * {}u;", k | 1),
        3 => format!("a = (a << {0}) | (a >> {1});", k % 31 + 1, 31 - k % 31),
        _ => format!("a -= x ^ {k}u;"),
    }
}

/// The attributes of a definition.
pub fn attrs(weak: bool, vis: Vis) -> String {
    let mut text = String::new();
    if weak {
        text.push_str("__attribute__((weak)) ");
    }
    match vis {
        Vis::Default => {}
        Vis::Hidden => text.push_str("__attribute__((visibility(\"hidden\"))) "),
        Vis::Protected => text.push_str("__attribute__((visibility(\"protected\"))) "),
    }
    text
}

/// What gives a constant external linkage: C++ has to be told.
pub fn outside(dialect: &Dialect) -> &'static str {
    if dialect.wasm.is_some() || dialect.cxx { "extern " } else { "" }
}

/// A switch a compiler makes a table of jumps, not one of values: each case
/// is another kind of statement.
pub fn switch(k: u32) -> String {
    format!(
        "  switch (a & 7u) {{\n  case 0: a += {k}u; break;\n  case 1: a ^= {k}u; break;\n  \
         case 2: a = a * {}u; break;\n  case 3: a -= x; break;\n  case 4: a = (a << 3) | (a >> 29); break;\n  \
         case 5: a += x * 3u; break;\n  case 6: a = ~a; break;\n  default: a -= {k}u; break;\n  }}\n",
        k | 1
    )
}

/// A function of unit `id` that hands out the address of `name` through a
/// local name of it: from code, or from a word the loader relocates.
pub fn address(id: u32, name: &str, base: u32) -> String {
    let kind = "unsigned (unsigned, int)";
    let held = if base.is_multiple_of(2) {
        format!("static __typeof__({kind}) *volatile const held = fuzz_inner_{id}_{name}; return held;")
    } else {
        format!("return fuzz_inner_{id}_{name};")
    };
    format!(
        "static __typeof__({kind}) fuzz_inner_{id}_{name} __attribute__((alias(\"{name}\")));\n\
         __attribute__((noinline)) __typeof__({kind}) *fuzz_addr_{id}_{name}(void) {{ {held} }}\n"
    )
}

/// The short companion of function `name`: nothing, or one statement while
/// the function has an odd number of operations.
pub fn tiny(name: &str, base: u32, ops: usize) -> String {
    let body = if ops.is_multiple_of(2) { String::new() } else { format!(" fuzz_tiny_sink += {base}u; ") };
    format!("__attribute__((noinline, nocf_check)) void fuzz_tiny_{name}(void) {{{body}}}\n")
}
