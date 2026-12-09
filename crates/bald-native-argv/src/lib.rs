//! Cold typed transport for native paths through UTF-8 argv snapshots.
use std::ffi::OsString;
use std::path::PathBuf;

pub mod response;

pub const HEADER: &str = "--bald-internal-native-argv";
const FILE: &str = "--bald-internal-native-file=";
const LITERAL: &str = "--bald-internal-literal-file=";
const RPATH: &str = "--bald-internal-native-rpath=";
const RPATH_LINK: &str = "--bald-internal-native-rpath-link=";
const DEFAULTLIB: &str = "--bald-internal-native-defaultlib=";
const OSO_PREFIX: &str = "--bald-internal-native-oso-prefix=";

#[derive(Clone, Copy)]
pub enum PathOption {
    Rpath,
    RpathLink,
    DefaultLibrary,
    OsoPrefix,
}

impl PathOption {
    fn marker(self) -> &'static str {
        match self {
            Self::Rpath => RPATH,
            Self::RpathLink => RPATH_LINK,
            Self::OsoPrefix => OSO_PREFIX,
            Self::DefaultLibrary => DEFAULTLIB,
        }
    }

    pub fn separate(word: &str) -> Option<Self> {
        match word {
            "-rpath" | "--rpath" => Some(Self::Rpath),
            "-rpath-link" | "--rpath-link" => Some(Self::RpathLink),
            "-oso_prefix" => Some(Self::OsoPrefix),
            _ => None,
        }
    }
}

fn marker(text: &str) -> Option<&str> {
    [FILE, LITERAL, RPATH, RPATH_LINK, DEFAULTLIB, OSO_PREFIX].into_iter().find_map(|prefix| text.strip_prefix(prefix))
}

fn output_prefix(bytes: &[u8]) -> Option<usize> {
    if bytes.starts_with(b"--output=") {
        return Some(b"--output=".len());
    }
    let head = bytes.get(..5)?;
    (head.eq_ignore_ascii_case(b"/out:") || head.eq_ignore_ascii_case(b"-out:")).then_some(head.len())
}

fn joined_output_token(text: &str) -> Option<&str> {
    let value = &text[output_prefix(text.as_bytes())?..];
    value.starts_with(FILE).then_some(value)
}

fn needs_escape(text: &str) -> bool {
    marker(text).is_some() || joined_output_token(text).is_some()
}

fn encode(prefix: &str, bytes: &[u8]) -> String {
    let mut text = String::with_capacity(prefix.len() + bytes.len() * 2);
    text.push_str(prefix);
    const HEX: &[u8] = b"0123456789abcdef";
    for &byte in bytes {
        text.push(HEX[(byte >> 4) as usize] as char);
        text.push(HEX[(byte & 15) as usize] as char);
    }
    text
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
    let mut literal = false;
    let mut preceding_path_option = None;
    for argument in arguments {
        match argument.into_string() {
            Ok(text) => {
                // After `--` every argument is an input, as for joined paths.
                preceding_path_option = if literal { None } else { PathOption::separate(&text) };
                if needs_escape(&text) {
                    result.push(format!("{LITERAL}{text}"));
                } else {
                    literal |= text == "--";
                    result.push(text);
                }
            }
            Err(path) => {
                let bytes = path.as_encoded_bytes();
                if let Some(option) = preceding_path_option.take()
                    && !(expand_responses && bytes.starts_with(b"@"))
                {
                    // Plain native paths are separate words even when the
                    // preceding spelling looks like a path option. An option
                    // or response-looking value keeps its literal path role.
                    let prefix = if bytes.starts_with(b"-")
                        || bytes.starts_with(b"@")
                        || output_prefix(bytes).is_some()
                        || bytes.get(..12).is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"/defaultlib:"))
                    {
                        result.pop().expect("native path option precedes its value");
                        option.marker()
                    } else {
                        FILE
                    };
                    result.push(encode(prefix, bytes));
                    continue;
                }
                if !literal && let Some(prefix) = output_prefix(bytes) {
                    let mut joined = String::from(std::str::from_utf8(&bytes[..prefix]).unwrap());
                    joined.push_str(&encode(FILE, &bytes[prefix..]));
                    result.push(joined);
                    continue;
                }
                let option = [
                    b"--rpath=".as_slice(),
                    b"-rpath=",
                    b"--rpath-link=",
                    b"-rpath-link=",
                    b"/defaultlib:",
                    b"-defaultlib:",
                ]
                .into_iter()
                .find(|prefix| bytes.get(..prefix.len()).is_some_and(|head| head.eq_ignore_ascii_case(prefix)));
                if !literal && let Some(prefix) = option {
                    let option = if prefix.ends_with(b"rpath-link=") {
                        RPATH_LINK
                    } else if prefix.ends_with(b"rpath=") {
                        RPATH
                    } else {
                        DEFAULTLIB
                    };
                    result.push(encode(option, &bytes[prefix.len()..]));
                    continue;
                }
                if bytes.first() == Some(&b'@') || (!literal && bytes.first() == Some(&b'-')) {
                    if expand_responses && bytes.first() == Some(&b'@') {
                        result.push(response::reference(bytes));
                        continue;
                    }
                    return Err("non-UTF-8 option or response filename is unsupported".into());
                }
                result.push(encode(FILE, bytes));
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

/// Parser-local accounting proves each transported token reached a handler
/// that accepts native bytes.
#[derive(Default)]
pub struct Parse {
    active: bool,
    tokens: Vec<(usize, usize)>,
    options: Vec<(usize, usize)>,
    consumed: usize,
}
impl Parse {
    pub fn prepare(arguments: &mut Vec<&str>) -> Self {
        if arguments.first().copied() != Some(HEADER) {
            return Self::default();
        }
        arguments.remove(0);
        let mut tokens = Vec::new();
        let mut options = Vec::new();
        for text in arguments {
            if let Some(original) = text.strip_prefix(LITERAL) {
                *text = original;
            } else if text.starts_with(FILE) {
                tokens.push((text.as_ptr() as usize, text.len()));
            } else if marker(text).is_some() {
                options.push((text.as_ptr() as usize, text.len()));
            } else if let Some(value) = joined_output_token(text) {
                tokens.push((value.as_ptr() as usize, value.len()));
            }
        }
        Self { active: true, tokens, options, consumed: 0 }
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
        let payload = text.strip_prefix(FILE).ok_or("invalid native input token")?;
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

    /// Decode every argument after a positional separator, including literal
    /// filenames that look like options or encoded paths.
    pub fn positional_paths<'a>(
        &mut self,
        args: impl Iterator<Item = &'a str>,
    ) -> impl Iterator<Item = Result<PathBuf, String>> {
        args.map(|text| self.output(text))
    }

    pub fn output(&mut self, text: &str) -> Result<PathBuf, String> {
        Ok(self.file(text)?.unwrap_or_else(|| PathBuf::from(text)))
    }
    /// A genuine separate option claims its native path after word ownership is known.
    pub fn separate_path_value(&mut self, text: &str) -> Result<Option<String>, String> {
        Ok(self.file(text)?.map(|path| bald_input_file_name::of_path(&path).into_owned()))
    }
    pub fn path_option(&mut self, text: &str) -> Result<Option<(PathOption, String)>, String> {
        if !self.active || !self.options.contains(&(text.as_ptr() as usize, text.len())) {
            return Ok(None);
        }
        let (kind, payload) = [
            (RPATH, PathOption::Rpath),
            (RPATH_LINK, PathOption::RpathLink),
            (DEFAULTLIB, PathOption::DefaultLibrary),
            (OSO_PREFIX, PathOption::OsoPrefix),
        ]
        .into_iter()
        .find_map(|(prefix, kind)| text.strip_prefix(prefix).map(|payload| (kind, payload)))
        .ok_or("invalid native path option")?;
        let bytes = payload_bytes(payload)?;
        self.consumed += 1;
        Ok(Some((kind, bald_input_file_name::encode(&bytes).into_owned())))
    }
    pub fn finish(&self) -> Result<(), String> {
        if self.tokens.len() + self.options.len() != self.consumed {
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
