//! Native adapters consume the complete linker operand. LLVMgold receives a
//! two-field prefix replacement followed by a host record carrying all three.
use crate::Control;
use std::iter::Peekable;

pub struct LinkerOption<'a> {
    pub spelling: &'a str,
    pub name: &'a str,
    pub value: Option<&'a str>,
}

/// Decode one linker's expansion, retaining the complete native operand and
/// consuming only a companion belonging to the immediately preceding option.
pub fn options<'a>(words: impl Iterator<Item = &'a str>) -> impl Iterator<Item = LinkerOption<'a>> {
    let mut words = words.peekable();
    std::iter::from_fn(move || next_option(&mut words))
}

fn next_option<'a>(words: &mut Peekable<impl Iterator<Item = &'a str>>) -> Option<LinkerOption<'a>> {
    let spelling = words.next()?;
    let (name, value) = if let Some(gold) = spelling.strip_prefix("thinlto-prefix-replace=") {
        let fields = match words.peek().copied().and_then(Control::parse) {
            Some(Control::NativePrefix(fields)) => {
                words.next();
                fields
            }
            _ => gold,
        };
        ("thinlto-prefix-replace", Some(fields))
    } else {
        match spelling.split_once('=') {
            Some((key, value)) => (key, Some(value)),
            None => (spelling, None),
        }
    };
    Some(LinkerOption { spelling, name, value })
}

/// Wasm and Mach-O require a list only when the native object directory is nonempty.
pub fn needs_module_list(prefix: &[u8]) -> bool {
    let mut separators = 0;
    for &byte in prefix {
        if separators == 2 {
            return true;
        }
        if byte == b';' {
            separators += 1;
        }
    }
    false
}
