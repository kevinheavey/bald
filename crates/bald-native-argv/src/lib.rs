//! Cold typed transport for native paths through UTF-8 argv snapshots.
use std::ffi::OsString;
use std::path::PathBuf;

pub mod response;

pub const HEADER: &str = "--bald-internal-native-argv";
const FILE: &str = "--bald-internal-native-file=";
const LITERAL: &str = "--bald-internal-literal-file=";
const OPTION_WORD: &str = "--bald-internal-native-option=";

#[derive(Clone, Copy)]
pub enum PathOption {
    Rpath,
    RpathLink,
    DefaultLibrary,
    OsoPrefix,
}

impl PathOption {
    pub fn separate(word: &str) -> Option<Self> {
        match word {
            "-rpath" | "--rpath" => Some(Self::Rpath),
            "-rpath-link" | "--rpath-link" => Some(Self::RpathLink),
            "-oso_prefix" => Some(Self::OsoPrefix),
            _ => None,
        }
    }
}

fn joined_path(bytes: &[u8]) -> Option<(usize, PathOption)> {
    [
        (b"--rpath=".as_slice(), PathOption::Rpath),
        (b"-rpath=", PathOption::Rpath),
        (b"--rpath-link=", PathOption::RpathLink),
        (b"-rpath-link=", PathOption::RpathLink),
        (b"/defaultlib:", PathOption::DefaultLibrary),
        (b"-defaultlib:", PathOption::DefaultLibrary),
    ]
    .into_iter()
    .find(|(prefix, _)| bytes.get(..prefix.len()).is_some_and(|head| head.eq_ignore_ascii_case(prefix)))
    .map(|(prefix, kind)| (prefix.len(), kind))
}

fn output_prefix(bytes: &[u8]) -> Option<usize> {
    if bytes.starts_with(b"--output=") {
        return Some(b"--output=".len());
    }
    let head = bytes.get(..5)?;
    (head.eq_ignore_ascii_case(b"/out:") || head.eq_ignore_ascii_case(b"-out:")).then_some(head.len())
}

fn joined_prefix(bytes: &[u8]) -> Option<usize> {
    if !matches!(bytes.first(), Some(b'-' | b'/')) {
        return None;
    }
    output_prefix(bytes).or_else(|| joined_path(bytes).map(|(len, _)| len))
}

fn joined_token(text: &str) -> Option<(&str, &str)> {
    if let Some(len) = joined_prefix(text.as_bytes()) {
        let parts = text.split_at(len);
        return parts.1.starts_with(FILE).then_some(parts);
    }
    // Preserve the printable part of a short joined spelling for driver-specific
    // long-option lookup. Only the final registered suffix has native authority.
    text.starts_with("-o").then(|| embedded_file(text)).flatten()
}

fn embedded_file(text: &str) -> Option<(&str, &str)> {
    Some(text.split_at(text.rfind(FILE)?))
}

fn needs_escape(text: &str) -> bool {
    text.starts_with(FILE) || text.starts_with(OPTION_WORD) || text.starts_with(LITERAL) || joined_token(text).is_some()
}

fn encode(prefix: &str, bytes: &[u8]) -> String {
    let mut text = String::with_capacity(prefix.len() + bytes.len() * 2);
    text.push_str(prefix);
    push_hex(&mut text, bytes);
    text
}

fn push_hex(text: &mut String, bytes: &[u8]) {
    const HEX: &[u8] = b"0123456789abcdef";
    for &byte in bytes {
        text.push(HEX[(byte >> 4) as usize] as char);
        text.push(HEX[(byte & 15) as usize] as char);
    }
}

/// Convert process arguments only when native bytes require typed transport.
pub fn text_arguments(arguments: Vec<OsString>) -> Result<(Vec<String>, bool), String> {
    text_with(arguments, transport)
}

fn text_with(
    arguments: Vec<OsString>,
    native: impl FnOnce(Vec<OsString>) -> Result<Vec<String>, String>,
) -> Result<(Vec<String>, bool), String> {
    if arguments.iter().any(|arg| arg.to_str().is_none()) {
        native(arguments).map(|text| (text, true))
    } else {
        Ok((arguments.into_iter().map(|arg| arg.into_string().unwrap()).collect(), false))
    }
}

/// Called only after whole-buffer UTF-8 validation failed. Ordinary invocations
/// keep their existing single buffer, spans and allocation count.
pub fn transport(arguments: Vec<OsString>) -> Result<Vec<String>, String> {
    transport_words(arguments, false)
}

#[cold]
fn transport_words(arguments: Vec<OsString>, expand_responses: bool) -> Result<Vec<String>, String> {
    let mut result = Vec::with_capacity(arguments.len() + 1);
    for argument in arguments {
        match argument.into_string() {
            Ok(text) if needs_escape(&text) => result.push(format!("{LITERAL}{text}")),
            Ok(text) => result.push(text),
            Err(path) => {
                let bytes = path.as_encoded_bytes();
                let token = if expand_responses && bytes.starts_with(b"@") {
                    response::reference(bytes)
                } else if let Some(len) = joined_prefix(bytes).or_else(|| {
                    if !bytes.starts_with(b"-o") {
                        return None;
                    }
                    std::str::from_utf8(bytes).err().map(|error| error.valid_up_to())
                }) {
                    // Expose the option spelling to the driver and keep its original
                    // case. An earlier option can still claim this entire word.
                    let (prefix, suffix) = bytes.split_at(len);
                    let mut text = String::with_capacity(len + FILE.len() + 2 * suffix.len());
                    text.push_str(std::str::from_utf8(prefix).unwrap());
                    text.push_str(FILE);
                    push_hex(&mut text, suffix);
                    text
                } else if bytes.starts_with(b"-") || bytes.starts_with(b"@") {
                    encode(OPTION_WORD, bytes)
                } else {
                    encode(FILE, bytes)
                };
                result.push(token);
            }
        }
    }
    // Keep the process dispatch prefixes where their existing readers expect
    // them. take_flavor removes its two words before the native args parser.
    let start = usize::from(result.first().is_some_and(|arg| arg == bald_env::isolated::HEADER));
    let at = start
        + match result.get(start).map(String::as_str) {
            Some("--flavor" | "-flavor") => (result.len() - start).min(2),
            Some("-run" | "--run") => 1,
            _ => 0,
        };
    result.insert(at, HEADER.to_owned());
    Ok(result)
}

/// Quote a transport-looking response token as its original UTF-8 text. The
/// parser restores it before option handling, without granting input capability.
pub fn escape_response(text: &str) -> Option<String> {
    needs_escape(text).then(|| format!("{LITERAL}{text}"))
}

/// Whether `text` carries non-UTF-8 bytes that only a native-aware handler
/// can decode.
pub fn is_token(text: &str) -> bool {
    text.starts_with(FILE) || is_option_word(text)
}

/// Whether `text` is a whole option word with non-UTF-8 bytes (`-L<bytes>`).
pub fn is_option_word(text: &str) -> bool {
    text.starts_with(OPTION_WORD)
}

/// Parser-local accounting proves each transported token reached a handler
/// that accepts native bytes.
#[derive(Default)]
pub struct Parse {
    active: bool,
    tokens: Vec<(usize, usize)>,
    consumed: usize,
}
impl Parse {
    pub fn prepare(arguments: &mut Vec<&str>) -> Self {
        if arguments.first().copied() != Some(HEADER) {
            return Self::default();
        }
        arguments.remove(0);
        let mut tokens = Vec::new();
        for text in arguments {
            if let Some(original) = text.strip_prefix(LITERAL) {
                *text = original;
            } else if text.starts_with(FILE) || text.starts_with(OPTION_WORD) {
                tokens.push((text.as_ptr() as usize, text.len()));
            } else if let Some((_, value)) = joined_token(text) {
                tokens.push((value.as_ptr() as usize, value.len()));
            }
        }
        Self { active: true, tokens, consumed: 0 }
    }

    #[inline]
    pub fn active(&self) -> bool {
        self.active
    }
    pub fn file(&mut self, text: &str) -> Result<Option<PathBuf>, String> {
        if !self.active {
            return Ok(None);
        }
        if !self.tokens.contains(&(text.as_ptr() as usize, text.len())) {
            return Ok(None);
        }
        let payload =
            text.strip_prefix(FILE).or_else(|| text.strip_prefix(OPTION_WORD)).ok_or("invalid native input token")?;
        let bytes = payload_bytes(payload)?;
        #[cfg(unix)]
        let path = {
            use std::os::unix::ffi::OsStringExt;
            PathBuf::from(OsString::from_vec(bytes))
        };
        #[cfg(not(unix))]
        let path =
            PathBuf::from(String::from_utf8(bytes).map_err(|_| "native path is not representable on this host")?);
        self.consumed += 1;
        Ok(Some(path))
    }

    /// Decode the entire word when a parser has already claimed it as a path.
    pub fn operand(&mut self, text: &str) -> Result<Option<PathBuf>, String> {
        if !self.active {
            return Ok(None);
        }
        if (text.starts_with(FILE) || text.starts_with(OPTION_WORD))
            && let Some(path) = self.file(text)?
        {
            return Ok(Some(path));
        }
        let Some((prefix, value)) = embedded_file(text) else { return Ok(None) };
        if prefix.is_empty() {
            return Ok(None);
        }
        Ok(self.file(value)?.map(|suffix| {
            let mut word = OsString::from(prefix);
            word.push(suffix);
            PathBuf::from(word)
        }))
    }

    /// At the head of an option group this spelling cannot be a positional file.
    pub fn unclaimed_option(&mut self, text: &str) -> Result<Option<String>, String> {
        if !text.starts_with(OPTION_WORD) {
            return Ok(None);
        }
        self.separate_path_value(text)
    }

    /// Decode every argument after a positional separator, including literal
    /// filenames that look like options or encoded paths.
    pub fn positional_paths<'a>(
        &mut self,
        args: impl Iterator<Item = &'a str>,
    ) -> impl Iterator<Item = Result<PathBuf, String>> {
        args.map(|text| self.output(text))
    }

    pub fn output(&mut self, text: &str) -> Result<PathBuf, String> {
        Ok(self.operand(text)?.unwrap_or_else(|| PathBuf::from(text)))
    }
    /// A genuine separate option claims its native path after word ownership is known.
    pub fn separate_path_value(&mut self, text: &str) -> Result<Option<String>, String> {
        Ok(self.operand(text)?.map(|path| bald_input_file_name::of_path(&path).into_owned()))
    }
    pub fn path_option(&mut self, text: &str) -> Result<Option<(PathOption, String)>, String> {
        if !self.active {
            return Ok(None);
        }
        let Some((len, kind)) = joined_path(text.as_bytes()) else { return Ok(None) };
        Ok(self.file(&text[len..])?.map(|path| (kind, bald_input_file_name::of_path(&path).into_owned())))
    }
    pub fn finish(&self) -> Result<(), String> {
        if self.tokens.len() != self.consumed {
            return Err("a non-UTF-8 argument was used where native filename bytes are unsupported".into());
        }
        Ok(())
    }
}

fn payload_bytes(payload: &str) -> Result<Vec<u8>, String> {
    if !payload.len().is_multiple_of(2) {
        return Err("malformed native input transport".into());
    }
    let mut bytes = Vec::with_capacity(payload.len() / 2);
    for pair in payload.as_bytes().as_chunks::<2>().0 {
        let digit = |byte: u8| (byte as char).to_digit(16).map(|digit| digit as u8);
        let (Some(a), Some(b)) = (digit(pair[0]), digit(pair[1])) else {
            return Err("malformed native input transport".into());
        };
        bytes.push(a * 16 + b);
    }
    if bytes.contains(&0) {
        return Err("NUL in native input path".into());
    }
    Ok(bytes)
}

/// A native option that made it through path transport without a UTF-8 spelling.
pub enum NativeOption<'a> {
    LibraryDirectory(&'a [u8]),
    UnsupportedValue,
    Unknown,
}

#[inline(always)]
pub fn classify_option(bytes: &[u8], macho: bool, recognized: impl FnOnce() -> bool) -> NativeOption<'_> {
    if !macho && let Some(dir) = bytes.strip_prefix(b"-L").filter(|dir| !dir.is_empty()) {
        return NativeOption::LibraryDirectory(dir);
    }
    // Native and GNU validation can accept arbitrary spellings for later
    // parsing. An invalid byte in place of the option name is never a value.
    if bytes.iter().find(|&&b| b != b'-').is_some_and(u8::is_ascii) && recognized() {
        NativeOption::UnsupportedValue
    } else {
        NativeOption::Unknown
    }
}

#[cfg(kani)]
mod proofs;

/// Whether `/proc/self/cmdline` (`data`) holds this program's argv.
///
/// The file holds what was passed to `execve`. A program started through its
/// dynamic loader (`ld-linux.so [--library-path DIR] PROGRAM ARGS`) sees the
/// loader and its options there too, while the C runtime has already shifted
/// them out of argv and set `program_invocation_name` (glibc and musl) to the
/// shifted argv[0]. The buffer is used only when its first word is that name.
#[cfg(target_os = "linux")]
pub fn proc_cmdline_is_argv(data: &[u8]) -> bool {
    unsafe extern "C" {
        static program_invocation_name: *const std::ffi::c_char;
    }
    // SAFETY: the C runtime sets this pointer to argv[0], or leaves it null,
    // before `main` and never frees it.
    let name = unsafe { program_invocation_name };
    if name.is_null() {
        return false;
    }
    // SAFETY: argv strings are NUL-terminated and live for the whole process.
    let name = unsafe { std::ffi::CStr::from_ptr(name) }.to_bytes();
    data.split(|&b| b == 0).next() == Some(name)
}
