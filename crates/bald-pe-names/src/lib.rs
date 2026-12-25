pub mod chains;
pub mod names;
pub mod prefixes;
pub mod set;

use std::borrow::Cow;

/// How a link's messages spell symbol names.
#[derive(Clone, Copy)]
pub struct Spelling {
    pub i386: bool,
    /// Demangle as GNU ld does rather than LLVM.
    pub gnu: bool,
    pub demangle: bool,
}

impl Spelling {
    /// `name` demangled, if it demangles. i386's platform prefix is not part
    /// of a C++ name, and lld-link shows an import pointer's `__imp_` as the
    /// declaration that asked for it.
    pub fn name(self, name: &[u8]) -> Cow<'_, str> {
        if !self.demangle {
            return String::from_utf8_lossy(name);
        }
        let (declaration, plain) = match name.strip_prefix(b"__imp_") {
            Some(plain) if !self.gnu => ("__declspec(dllimport) ", plain),
            _ => ("", name),
        };
        let abi = if self.i386 { plain.strip_prefix(b"_").unwrap_or(plain) } else { plain };
        let text = if self.gnu { bald_demangle::gnu(abi) } else { bald_demangle::llvm(abi) };
        match text {
            Some(text) if declaration.is_empty() => Cow::Owned(text),
            Some(text) => Cow::Owned(format!("{declaration}{text}")),
            None => String::from_utf8_lossy(name),
        }
    }
}

/// Format a failed PE symbol lookup with guidance for import address symbols.
/// `references` are lines saying where the name is used, or empty.
#[cold]
pub fn undefined_symbol(name: &[u8], references: &str, spelling: Spelling) -> String {
    let mut message = format!("undefined symbol `{}`{references}", spelling.name(name));
    if name.starts_with(b"__imp_") {
        message.push_str("\nhelp: link the import library for the DLL that provides this symbol");
    }
    message
}
