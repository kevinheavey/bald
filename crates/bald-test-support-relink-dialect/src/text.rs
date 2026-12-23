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
