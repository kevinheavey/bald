//! Positional input switches are captured when each Wasm path or library is read.
//! Only the default library preference depends on the final output mode.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Search {
    #[default]
    OutputDefault,
    Static,
    Dynamic,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Mode {
    pub search: Search,
    pub whole: bool,
    lazy: bool,
}

impl Mode {
    pub fn lazy(self) -> bool {
        self.lazy
    }

    /// Mismatched delimiters leave the current scope intact. An open scope
    /// at end of argv already applies to each input read inside it.
    pub fn start_lib(&mut self) -> bool {
        !std::mem::replace(&mut self.lazy, true)
    }

    pub fn end_lib(&mut self) -> bool {
        std::mem::replace(&mut self.lazy, false)
    }
}

impl Search {
    pub fn static_only(self, pic: bool) -> bool {
        match self {
            Self::OutputDefault => !pic,
            Self::Static => true,
            Self::Dynamic => false,
        }
    }
}

/// LLVM appends a library namespec to the search directory. A leading
/// separator in the namespec does not discard a nonempty directory.
pub fn candidate_path(dir: &std::path::Path, name: &str) -> std::path::PathBuf {
    use std::path::{Component, Path, is_separator};
    let rooted = name.starts_with(is_separator)
        || cfg!(windows) && matches!(Path::new(name).components().next(), Some(Component::Prefix(_)));
    if !rooted || dir.as_os_str().is_empty() {
        return dir.join(name);
    }
    let mut path = dir.as_os_str().to_owned();
    let ends_in_separator = path.as_encoded_bytes().last().is_some_and(|&b| is_separator(char::from(b)));
    path.push(if ends_in_separator { name.trim_start_matches(is_separator) } else { name });
    path.into()
}

/// Files under a native binary input format cannot supply evidence for Wasm dispatch.
/// The parser uses this only when probing after a native parse error or early exit.
#[derive(Default)]
pub struct BinaryProbeScope {
    start: Option<usize>,
}

impl BinaryProbeScope {
    pub fn rejected_option<'a, T>(&mut self, arg: &str, rest: &mut impl Iterator<Item = &'a str>, inputs: &mut Vec<T>) {
        let format = match arg {
            "-b" | "--format" | "-format" => rest.next(),
            "-bbinary" | "-belf" | "-bdefault" => Some(&arg[2..]),
            _ => arg.strip_prefix("--format=").or_else(|| arg.strip_prefix("-format=")),
        };
        if let Some(format) = format {
            self.finish(inputs);
            self.start = (format == "binary").then_some(inputs.len());
        }
    }

    pub fn finish<T>(&mut self, inputs: &mut Vec<T>) {
        if let Some(start) = self.start.take() {
            inputs.truncate(start);
        }
    }
}

pub enum OperandError {
    JoinedOnly,
    Missing,
}

/// An inline operand owns no subsequent word. A separate operand may have
/// any spelling, including another switch or the positional separator.
pub fn operand<'a>(
    spelling: &str,
    inline: Option<&'a str>,
    rest: &mut impl Iterator<Item = &'a str>,
) -> Result<&'a str, OperandError> {
    match inline {
        Some(value) => Ok(value),
        None if bald_args_spelling::wasm::separate_value(spelling) => rest.next().ok_or(OperandError::Missing),
        None => Err(OperandError::JoinedOnly),
    }
}

#[cfg(kani)]
mod proofs;
