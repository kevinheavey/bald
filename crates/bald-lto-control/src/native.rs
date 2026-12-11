//! Native adapters consume the complete linker operand. LLVMgold receives a
//! two-field prefix replacement followed by a host record carrying all three.
use crate::Control;

pub struct LinkerOption<'a> {
    pub spelling: &'a str,
    pub name: &'a str,
    pub value: Option<&'a str>,
}

/// Decode one linker's expansion, retaining the complete native operand and
/// consuming only a companion belonging to the immediately preceding option.
pub fn options<'a>(words: impl Iterator<Item = &'a str>) -> impl Iterator<Item = LinkerOption<'a>> {
    let mut words = words.peekable();
    std::iter::from_fn(move || {
        let spelling = words.next()?;
        let (name, value) = if let Some(gold) = spelling.strip_prefix("thinlto-prefix-replace=") {
            let fields = match words.peek().and_then(|next| Control::parse(next)) {
                Some(Control::NativePrefix(fields)) => {
                    words.next();
                    fields
                }
                _ => gold,
            };
            ("thinlto-prefix-replace", Some(fields))
        } else {
            spelling.split_once('=').map_or((spelling, None), |(key, value)| (key, Some(value)))
        };
        Some(LinkerOption { spelling, name, value })
    })
}

/// Wasm and Mach-O require a list only when the native object directory is nonempty.
pub fn needs_module_list(prefix: &[u8]) -> bool {
    prefix.splitn(3, |byte| *byte == b';').nth(2).is_some_and(|native| !native.is_empty())
}
