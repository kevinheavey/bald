//! Encode the linker-visible bytes, including failures and empty paths.
use bald_script_text::{decode, native_path, script_parent, sysroot_input_path, sysroot_rest, sysroot_tail};
use std::io::Write;
use std::path::Path;

fn record(out: &mut Vec<u8>, value: Option<&Path>) {
    if let Some(path) = value {
        let raw = path.as_os_str().as_encoded_bytes();
        out.extend_from_slice(&(raw.len() as u32).to_le_bytes());
        out.extend_from_slice(raw);
    } else {
        out.extend_from_slice(&u32::MAX.to_le_bytes());
    }
}

fn inspect(raw: &[u8], out: &mut Vec<u8>) {
    let input = native_path(raw).unwrap();
    let path = input.as_path();
    let bytes = path.as_os_str().as_encoded_bytes();
    assert_eq!(raw, bytes);
    let parent = script_parent(path);
    let directory = parent.as_os_str().as_encoded_bytes();
    if !directory.is_empty() {
        assert!(directory.as_ptr() == bytes.as_ptr());
    }
    record(out, Some(parent));
    let rest = sysroot_rest(path);
    if let Some(s) = rest {
        let view = s.as_os_str().as_encoded_bytes();
        let expected = &bytes[bytes.len() - view.len()..];
        assert_eq!(view, expected);
        if !view.is_empty() {
            assert!(view.as_ptr() == expected.as_ptr());
        }
    }
    record(out, rest);
    record(out, sysroot_tail(path));
    for root in [None, Some(Path::new("/")), Some(Path::new("../stage/root"))] {
        // Pin the ancestry decision to isolate the path operations from
        // the filesystem. A prefixed filename bypasses ancestry entirely.
        let inside = std::cell::OnceCell::new();
        let _ = inside.get_or_init(|| true);
        let resolved = sysroot_input_path(root, None, Path::new("include.ld"), path, (false, &inside));
        record(out, Some(resolved.as_path()));
    }
    let source = raw.to_vec();
    let address = source.as_ptr();
    let (ok, text) = match decode(source) {
        Ok(decoded) => (1u8, decoded.into_bytes()),
        Err(error) => (0u8, error.into_bytes()),
    };
    assert_eq!(text.len(), raw.len());
    if !raw.is_empty() {
        assert!(text.as_ptr() == address);
    }
    out.push(ok);
    out.extend_from_slice(text.as_slice());
}

fn main() {
    let file = std::env::args().nth(1).unwrap();
    let input = std::fs::read(file.as_str()).unwrap();
    let mut cursor = input.as_slice();
    let mut out = Vec::new();
    while !cursor.is_empty() {
        let n = u32::from_le_bytes(cursor[..4].try_into().unwrap()) as usize;
        inspect(&cursor[4..4 + n], &mut out);
        cursor = &cursor[4 + n..];
    }
    std::io::stdout().write_all(&out).unwrap();
}
