//! Exercise both public filename paths. The bracket and escape cases use
//! the original native C-locale matcher on Unix, including its NUL errors.
use bald_posix_glob::matches;
use bald_symbol_pattern::matches_wildcard_bytes;

fn result(pattern: &[u8], name: &[u8]) -> Result<bool, String> {
    matches(pattern, name).map_err(|e| e.to_string())
}

fn main() {
    let names: &[&[u8]] = &[
        b"",
        b".",
        b".a",
        b".\xff",
        b"dir/.file",
        b"/",
        b"abc",
        b"*",
        b"?",
        b"[",
        b"]",
        b"-",
        b"\0",
        b"\xff",
        b"\xc3\xa9",
        b"\n",
        b"aa",
        b"99",
    ];
    let patterns: &[&[u8]] = &[
        b"",
        b"*",
        b"?",
        b"??",
        b".*",
        b"\\.*",
        b"[.]*",
        b"[[:digit:]]*",
        b"[[:graph:]]",
        b"[!-]",
        b"[!a-z]",
        b"[^a-z]",
        b"[[.a.]]",
        b"[[=a=]]",
        b"[\\]]",
        b"[[]",
        b"[]-]",
        b"[",
        b"[\\",
        b"[z-a]",
        b"\\*",
        b"\\?",
        b"\\",
        b"*\\",
        b"a\0*",
        b"[a]\0",
    ];
    for &pattern in patterns {
        let mut row = Vec::new();
        for &name in names {
            let value = result(pattern, name);
            if !name.starts_with(b".") && !pattern.iter().any(|b| b"[\\".contains(b)) {
                assert_eq!(value, Ok(matches_wildcard_bytes(pattern, name)));
            }
            row.push(value);
        }
        println!("{pattern:?} {row:?}");
    }
    assert_eq!(result(b"*", b".hidden"), Ok(false));
    assert_eq!(result(b"[.]*", b".hidden"), Ok(false));
    assert_eq!(result(b"\\.*", b".hidden"), Ok(true));
    assert_eq!(result(b"?", b"\xff"), Ok(true));
    assert!(result(b"[a]", b"x\0").is_err());
    for b in 0..=255u8 {
        let mut row = Vec::new();
        for &pattern in patterns {
            row.push(result(pattern, &[b]));
            row.push(result(pattern, &[b'.', b]));
        }
        println!("{b} {row:?}");
    }
    for length in [254, 255, 256, 257, 1022, 1023, 1024, 1025, 4096] {
        let mut name = vec![b'a'; length];
        let mut pattern = name.clone();
        pattern.truncate(length - 3);
        pattern.extend_from_slice(b"[a]");
        name.truncate(length - 2);
        assert_eq!(result(&pattern, &name), Ok(true));
        name.push(0);
        println!("{length} {:?}", result(&pattern, &name));
    }
}
