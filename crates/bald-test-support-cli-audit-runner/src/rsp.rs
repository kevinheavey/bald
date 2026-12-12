//! Response files as the audit writes them.

use std::ffi::OsString;

/// Split `command` into the launcher that stays on the command line (the
/// program, and `-flavor NAME` when present) and the response-file text for
/// the rest. All drivers on Windows and `lld-link` on every host use
/// Windows quoting. Other drivers use POSIX double quotes.
pub(crate) fn response_file(command: &[OsString]) -> (usize, Vec<u8>) {
    let launcher = if command.get(1).is_some_and(|arg| arg == "-flavor") { 3 } else { 1 }.min(command.len());
    let windows = cfg!(windows) || (launcher == 3 && command[2] == "lld-link");
    let values = &command[launcher..];
    let mut text = Vec::new();
    for (index, value) in values.iter().enumerate() {
        if index > 0 {
            text.push(b' ');
        }
        let value = value.as_encoded_bytes();
        if windows {
            list2cmdline_word(&mut text, value);
        } else {
            text.push(b'"');
            for &byte in value {
                if byte == b'\\' || byte == b'"' {
                    text.push(b'\\');
                }
                text.push(byte);
            }
            text.push(b'"');
        }
    }
    text.push(b'\n');
    (launcher, text)
}

/// One word of Python's `subprocess.list2cmdline`.
fn list2cmdline_word(text: &mut Vec<u8>, value: &[u8]) {
    let quote = value.is_empty() || value.contains(&b' ') || value.contains(&b'\t');
    if quote {
        text.push(b'"');
    }
    let mut backslashes = 0;
    for &byte in value {
        match byte {
            b'\\' => backslashes += 1,
            b'"' => {
                text.extend(std::iter::repeat_n(b'\\', backslashes * 2));
                backslashes = 0;
                text.extend_from_slice(b"\\\"");
            }
            _ => {
                text.extend(std::iter::repeat_n(b'\\', backslashes));
                backslashes = 0;
                text.push(byte);
            }
        }
    }
    text.extend(std::iter::repeat_n(b'\\', backslashes));
    if quote {
        text.extend(std::iter::repeat_n(b'\\', backslashes));
        text.push(b'"');
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(words: &[&str]) -> Vec<OsString> {
        words.iter().map(OsString::from).collect()
    }

    #[test]
    fn default_response_quoting_follows_the_host() {
        let (launcher, text) = response_file(&words(&["bald", "-o", "a \"b\"\\c"]));
        assert_eq!(launcher, 1);
        if cfg!(windows) {
            assert_eq!(text, b"-o \"a \\\"b\\\"\\c\"\n");
        } else {
            assert_eq!(text, b"\"-o\" \"a \\\"b\\\"\\\\c\"\n");
        }
    }

    #[test]
    fn lld_link_words_follow_list2cmdline() {
        let (launcher, text) = response_file(&words(&["bald", "-flavor", "lld-link", "/out:a b\\", "x\\\"y", ""]));
        assert_eq!(launcher, 3);
        assert_eq!(text, b"\"/out:a b\\\\\" x\\\\\\\"y \"\"\n");
    }
}
