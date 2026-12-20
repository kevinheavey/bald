//! Separate operands common to the driver grammars. A joined value has
//! already been queued ahead of the next argument by the spelling pass.

pub enum Operand<'arg> {
    Missing(&'static str),
    Output { path: &'arg str, explicit: bool },
    Entry(&'arg str),
    Directory(&'arg str),
    Library(&'arg str),
    Threads(&'arg str),
}

impl<'arg> Operand<'arg> {
    /// Consume exactly the word owned by a recognized spelling. Leave
    /// optional GNU thread counts to the numeric lookahead.
    #[inline]
    pub fn take(
        arg: &str,
        argv: &mut impl Iterator<Item = &'arg str>,
        llvm: bool,
        lld: bool,
        ld64: bool,
    ) -> Option<Self> {
        Some(match arg {
            "-o" | "--output" => match argv.next() {
                Some("") if lld => Self::Output { path: "a.out", explicit: false },
                Some(path) => Self::Output { path, explicit: true },
                None => Self::Missing("-o"),
            },
            "-e" | "--entry" => match argv.next() {
                Some(symbol) => Self::Entry(symbol),
                None => Self::Missing("-e"),
            },
            "-L" | "--library-path" => match argv.next() {
                Some(path) => Self::Directory(path),
                None => Self::Missing("-L"),
            },
            "-l" if ld64 => Self::Library(""),
            "-l" | "--library" => match argv.next() {
                Some(name) => Self::Library(name),
                None => Self::Missing("-l"),
            },
            "--threads" if llvm => match argv.next() {
                Some(value) => Self::Threads(value),
                None => Self::Missing("--threads"),
            },
            _ => return None,
        })
    }
}
