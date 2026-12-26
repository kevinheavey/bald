//! Options with a choice of two words.

/// The value of `--pack-dyn-relocs` in GNU ld: whether to pack relative relocations.
pub fn relative(format: &str) -> Option<bool> {
    match format {
        "none" => Some(false),
        "relr" => Some(true),
        _ => None,
    }
}

/// The value of `--demangle`: whether names stay as they are. All other styles are the same to Bald.
pub fn mangled(style: &str) -> Option<bool> {
    match style {
        "none" => Some(true),
        "auto" | "gnu-v3" | "java" | "gnat" | "dlang" | "rust" => Some(false),
        _ => None,
    }
}

/// The value of `--sort-section`: whether names decide the order, or else alignments.
pub fn by_name(key: &str) -> Option<bool> {
    match key {
        "name" => Some(true),
        "alignment" => Some(false),
        _ => None,
    }
}

/// The value of `--sort-common`: whether the largest alignment comes first.
pub fn descending(direction: &str) -> Option<bool> {
    match direction {
        "descending" => Some(true),
        "ascending" => Some(false),
        _ => None,
    }
}
