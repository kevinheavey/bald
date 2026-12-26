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
    let find = |prefix: &[u8], kind| if begins(bytes, prefix) { Some((prefix.len(), kind)) } else { None };
    find(b"--rpath=", PathOption::Rpath)
        .or_else(|| find(b"-rpath=", PathOption::Rpath))
        .or_else(|| find(b"--rpath-link=", PathOption::RpathLink))
        .or_else(|| find(b"-rpath-link=", PathOption::RpathLink))
        .or_else(|| find(b"/defaultlib:", PathOption::DefaultLibrary))
        .or_else(|| find(b"-defaultlib:", PathOption::DefaultLibrary))
}

fn begins(bytes: &[u8], prefix: &[u8]) -> bool {
    bytes.len() >= prefix.len() && bytes[..prefix.len()].eq_ignore_ascii_case(prefix)
}

fn output_prefix(bytes: &[u8]) -> Option<usize> {
    if bytes.starts_with(b"--output=") {
        return Some(9);
    }
    if begins(bytes, b"/out:") || begins(bytes, b"-out:") { Some(5) } else { None }
}

fn joined_prefix(bytes: &[u8]) -> Option<usize> {
    if !matches!(bytes.first(), Some(b'-' | b'/')) {
        return None;
    }
    output_prefix(bytes).or_else(|| joined_path(bytes).map(|(len, _)| len))
}

fn joined_token(text: &str) -> Option<(&str, &str)> {
    if let Some(len) = joined_prefix(text.as_bytes()) {
        return if file_at(text.as_bytes(), len) { Some(text.split_at(len)) } else { None };
    }
    // Preserve the printable part of a short joined spelling for driver-specific
    // long-option lookup. Only the final registered suffix has native authority.
    if text.starts_with("-o") { embedded_file(text) } else { None }
}

fn embedded_file(text: &str) -> Option<(&str, &str)> {
    let at = last_file(text.as_bytes());
    if at < text.len() { Some(text.split_at(at)) } else { None }
}

fn file_at(bytes: &[u8], at: usize) -> bool {
    bytes[at..].starts_with(b"--bald-internal-native-file=")
}

/// Where the last native file token starts, or the length if there is none.
fn last_file(bytes: &[u8]) -> usize {
    let mut found = bytes.len();
    let mut at = bytes.len();
    while at != 0 && found == bytes.len() {
        at -= 1;
        if file_at(bytes, at) {
            found = at;
        }
    }
    found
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
    const HEX: [u8; 16] = *b"0123456789abcdef";
    for &byte in bytes {
        text.push(char::from(HEX[usize::from(byte >> 4)]));
        text.push(char::from(HEX[usize::from(byte & 15)]));
    }
}

/// Convert process arguments only when native bytes require typed transport.
pub fn text_arguments(arguments: Vec<OsString>) -> (Vec<String>, bool) {
    text_with(arguments, transport)
}

fn text_with(arguments: Vec<OsString>, native: impl FnOnce(Vec<OsString>) -> Vec<String>) -> (Vec<String>, bool) {
    if arguments.iter().any(|arg| arg.to_str().is_none()) {
        (native(arguments), true)
    } else {
        (arguments.into_iter().map(|arg| arg.into_string().unwrap()).collect(), false)
    }
}

/// Called only after whole-buffer UTF-8 validation failed. Ordinary invocations
/// keep their existing single buffer, spans and allocation count.
pub fn transport(arguments: Vec<OsString>) -> Vec<String> {
    transport_words(arguments, false)
}

#[cold]
fn transport_words(arguments: Vec<OsString>, expand_responses: bool) -> Vec<String> {
    let mut result = Vec::with_capacity(arguments.len() + 1);
    for argument in arguments {
        result.push(token(argument, expand_responses));
    }
    let at = header_position(&result);
    let rest = result.split_off(at);
    result.push(HEADER.to_owned());
    result.extend(rest);
    result
}

/// Keep the process dispatch prefixes where their existing readers expect
/// them. `take_flavor` removes its two words before the native args parser.
fn header_position(words: &[String]) -> usize {
    let start = usize::from(!words.is_empty() && is_isolated_header(&words[0]));
    start + dispatch_words(words, start).min(words.len() - start)
}

fn is_isolated_header(word: &str) -> bool {
    word == bald_env::isolated::HEADER
}

fn dispatch_words(words: &[String], at: usize) -> usize {
    if at == words.len() {
        return 0;
    }
    match words[at].as_str() {
        "--flavor" | "-flavor" => 2,
        "-run" | "--run" => 1,
        _ => 0,
    }
}

fn token(argument: OsString, expand_responses: bool) -> String {
    match argument.into_string() {
        Ok(text) => {
            if needs_escape(&text) {
                literal(&text)
            } else {
                text
            }
        }
        Err(word) => {
            let bytes = word.as_encoded_bytes();
            if expand_responses && bytes.starts_with(b"@") { response::reference(bytes) } else { native_token(bytes) }
        }
    }
}

fn literal(text: &str) -> String {
    let mut escaped = String::with_capacity(LITERAL.len() + text.len());
    escaped.push_str(LITERAL);
    escaped.push_str(text);
    escaped
}

/// The word that stands for an argument which is not UTF-8.
fn native_token(bytes: &[u8]) -> String {
    if let Some(len) = option_prefix(bytes) {
        // Expose the option spelling to the driver and keep its original
        // case. An earlier option can still claim this entire word.
        let (prefix, suffix) = bytes.split_at(len);
        let mut text = String::with_capacity(len + FILE.len() + 2 * suffix.len());
        text.push_str(std::str::from_utf8(prefix).unwrap());
        text.push_str(FILE);
        push_hex(&mut text, suffix);
        return text;
    }
    if bytes.starts_with(b"-") || bytes.starts_with(b"@") { encode(OPTION_WORD, bytes) } else { encode(FILE, bytes) }
}

/// The length of the option spelling that a driver has to see.
fn option_prefix(bytes: &[u8]) -> Option<usize> {
    if let Some(len) = joined_prefix(bytes) {
        return Some(len);
    }
    if bytes.starts_with(b"-o") { Some(text_length(bytes)) } else { None }
}

fn text_length(bytes: &[u8]) -> usize {
    std::str::from_utf8(bytes).map_or_else(|error| error.valid_up_to(), str::len)
}

/// Quote a transport-looking response token as its original UTF-8 text. The
/// parser restores it before option handling, without granting input capability.
pub fn escape_response(text: &str) -> Option<String> {
    if needs_escape(text) { Some(literal(text)) } else { None }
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

/// An argument as the parser reads it, and the native token at its end.
fn register(text: &str) -> (&str, Option<&str>) {
    if let Some(original) = text.strip_prefix(LITERAL) {
        (original, None)
    } else if is_token(text) {
        (text, Some(text))
    } else if let Some((_, token)) = joined_token(text) {
        (text, Some(token))
    } else {
        (text, None)
    }
}

/// Where a word lies in the snapshot. A literal with the same spelling as a
/// native token lies elsewhere.
fn identity(text: &str) -> (usize, usize) {
    (end_address(text), text.len())
}

// Every registered token ends at the end of its snapshot word.
fn end_address(text: &str) -> usize {
    text.as_ptr().wrapping_add(text.len()) as usize
}

fn native_path(bytes: Vec<u8>) -> Result<PathBuf, String> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        Ok(PathBuf::from(OsString::from_vec(bytes)))
    }
    #[cfg(not(unix))]
    {
        Ok(PathBuf::from(String::from_utf8(bytes).map_err(|_| "native path is not representable on this host")?))
    }
}

/// An argument selected before literal escapes are removed.
#[derive(Clone, Copy)]
pub struct Position<'a>(&'a str);

/// In the same order as the words returned by [`Parse::prepare`]. Pass the
/// original snapshot including its header, if present.
pub fn positions<'a>(snapshot: &'a [&'a str]) -> impl DoubleEndedIterator<Item = Position<'a>> + ExactSizeIterator {
    snapshot.strip_prefix(&[HEADER]).unwrap_or(snapshot).iter().copied().map(Position)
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
        let mut parse = Self { active: true, ..Self::default() };
        for text in arguments {
            *text = parse.prepare_word(text, end_address(text));
        }
        parse
    }

    fn prepare_word<'a>(&mut self, raw: &'a str, end: usize) -> &'a str {
        let (word, native) = register(raw);
        if let Some(token) = native {
            self.tokens.push((end, token.len()));
        }
        word
    }

    #[inline]
    pub fn active(&self) -> bool {
        self.active
    }
    pub fn file(&mut self, text: &str) -> Result<Option<PathBuf>, String> {
        self.bytes(text)?.map(native_path).transpose()
    }

    /// Decode the entire word when a parser has already claimed it as a path.
    pub fn operand(&mut self, text: &str) -> Result<Option<PathBuf>, String> {
        self.word_bytes(text)?.map(native_path).transpose()
    }

    fn bytes(&mut self, text: &str) -> Result<Option<Vec<u8>>, String> {
        if !self.active || !self.tokens.contains(&identity(text)) {
            return Ok(None);
        }
        Ok(Some(self.decode(text)?))
    }

    fn decode(&mut self, text: &str) -> Result<Vec<u8>, String> {
        let payload =
            text.strip_prefix(FILE).or_else(|| text.strip_prefix(OPTION_WORD)).ok_or("invalid native input token")?;
        let bytes = payload_bytes(payload)?;
        self.consumed += 1;
        Ok(bytes)
    }

    fn word_bytes(&mut self, text: &str) -> Result<Option<Vec<u8>>, String> {
        if !self.active {
            return Ok(None);
        }
        let whole = if is_token(text) { self.bytes(text)? } else { None };
        if whole.is_some() { Ok(whole) } else { self.joined_bytes(text) }
    }

    /// The bytes of a word whose native token follows a printable prefix.
    fn joined_bytes(&mut self, text: &str) -> Result<Option<Vec<u8>>, String> {
        let Some((prefix, token)) = embedded_file(text) else { return Ok(None) };
        if prefix.is_empty() {
            return Ok(None);
        }
        let Some(suffix) = self.bytes(token)? else { return Ok(None) };
        let mut bytes = prefix.as_bytes().to_vec();
        bytes.extend_from_slice(&suffix);
        Ok(Some(bytes))
    }

    /// At the head of an option group this spelling cannot be a positional file.
    pub fn unclaimed_option(&mut self, text: &str) -> Result<Option<String>, String> {
        if !text.starts_with(OPTION_WORD) {
            return Ok(None);
        }
        self.separate_path_value(text)
    }

    /// Decode selected [`positions`] from the same snapshot as [`Self::prepare`].
    /// Select each position at most once, even if several display the same text.
    pub fn positional_paths<'a>(
        &mut self,
        args: impl Iterator<Item = Position<'a>>,
    ) -> impl Iterator<Item = Result<PathBuf, String>> {
        args.map(
            |Position(raw)| {
                if self.active { native_path(self.positional_bytes(raw)?) } else { Ok(PathBuf::from(raw)) }
            },
        )
    }

    fn positional_bytes(&mut self, raw: &str) -> Result<Vec<u8>, String> {
        let (word, native) = register(raw);
        let Some(token) = native else { return Ok(word.as_bytes().to_vec()) };
        if token.len() == word.len() {
            return self.decode(token);
        }
        let suffix = self.decode(token)?;
        let (head, _) = word.split_at(word.len() - token.len());
        let mut bytes = head.as_bytes().to_vec();
        bytes.extend_from_slice(&suffix);
        Ok(bytes)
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

fn hex_digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn hex_byte(pair: [u8; 2]) -> Option<u8> {
    match (hex_digit(pair[0]), hex_digit(pair[1])) {
        (Some(high), Some(low)) => Some(high * 16 + low),
        _ => None,
    }
}

fn payload_bytes(payload: &str) -> Result<Vec<u8>, String> {
    let mut valid = payload.len().is_multiple_of(2);
    let mut bytes = Vec::with_capacity(payload.len() / 2);
    for &pair in payload.as_bytes().as_chunks::<2>().0 {
        match hex_byte(pair) {
            Some(byte) => bytes.push(byte),
            None => valid = false,
        }
    }
    if !valid {
        return Err("malformed native input transport".into());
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
    if bytes.iter().find(|&&b| b != b'-').is_some_and(|b| b.is_ascii()) && recognized() {
        NativeOption::UnsupportedValue
    } else {
        NativeOption::Unknown
    }
}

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
