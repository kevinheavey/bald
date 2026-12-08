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

#[cfg(kani)]
mod proofs {
    use super::ansi_name;

    // Specify LLVM's Unix StringSwitch as a byte language, including names
    // containing non-UTF-8 bytes. Exercise false positives as well as matches.
    #[kani::proof]
    #[kani::unwind(18)]
    fn unix_terminal_name_language() {
        let bytes: [u8; 16] = kani::any();
        let length: usize = kani::any();
        kani::assume(length <= bytes.len());
        let name = &bytes[..length];
        let accepted = matches!(
            name,
            b"alacritty"
                | b"ansi"
                | b"cygwin"
                | b"ghostty"
                | b"kitty"
                | b"linux"
                | [b's', b'c', b'r', b'e', b'e', b'n', ..]
                | [b'x', b't', b'e', b'r', b'm', ..]
                | [b'v', b't', b'1', b'0', b'0', ..]
                | [b'r', b'x', b'v', b't', ..]
                | [.., b'c', b'o', b'l', b'o', b'r']
        );
        assert_eq!(ansi_name(name), accepted);
        kani::cover!(name == b"dumb", "a dumb terminal stays plain");
        kani::cover!(name == b"dumb-256color", "the color suffix is sufficient");
        kani::cover!(name == b"xterm-\xff", "a non-UTF-8 suffix preserves the xterm prefix");
    }
}
