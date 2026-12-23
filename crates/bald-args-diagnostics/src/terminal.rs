//! LLVM's Unix TERM rules for ANSI diagnostic colors.
use bald_env::{Var, get};

pub(super) fn has_colors() -> bool {
    get(Var::Term).is_some_and(|term| ansi_name(term.as_encoded_bytes()))
}

fn ansi_name(name: &[u8]) -> bool {
    matches!(name, b"alacritty" | b"ansi" | b"cygwin" | b"ghostty" | b"kitty" | b"linux")
        || name.starts_with(b"screen")
        || name.starts_with(b"xterm")
        || name.starts_with(b"vt100")
        || name.starts_with(b"rxvt")
        || name.ends_with(b"color")
}
