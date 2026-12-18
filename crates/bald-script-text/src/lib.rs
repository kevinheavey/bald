//! Decode script text without imposing an encoding on ignored comments.
use std::string::FromUtf8Error;
pub mod replay;

/// Ordinary UTF-8 keeps its existing allocation and decoding path. On an
/// encoding error only, mask non-ASCII comment bytes and retry. Token bytes,
/// comment delimiters, line breaks and byte offsets are never changed.
#[inline]
pub fn decode(bytes: Vec<u8>) -> Result<String, FromUtf8Error> {
    match String::from_utf8(bytes) {
        Ok(text) => Ok(text),
        Err(error) => decode_comments(error.into_bytes()),
    }
}

#[cold]
fn decode_comments(mut bytes: Vec<u8>) -> Result<String, FromUtf8Error> {
    let mut i = 0;
    while i < bytes.len() {
        let boundary =
            i == 0 || bytes[i - 1].is_ascii_whitespace() || matches!(bytes[i - 1], b'{' | b'}' | b';' | b':' | b'"');
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1;
                }
                i += usize::from(i < bytes.len());
            }
            b'#' if boundary => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    if !bytes[i].is_ascii() {
                        bytes[i] = b' ';
                    }
                    i += 1;
                }
            }
            b'/' if boundary && bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                    if !bytes[i].is_ascii() {
                        bytes[i] = b' ';
                    }
                    i += 1;
                }
                i += 2 * usize::from(i < bytes.len());
            }
            _ => i += 1,
        }
    }
    String::from_utf8(bytes)
}

/// A script/config filename retains POSIX bytes. Hosts without byte paths
/// reject unrepresentable names instead of selecting a replacement-character
/// filename.
pub fn native_path(bytes: &[u8]) -> Result<std::path::PathBuf, String> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Ok(std::path::PathBuf::from(std::ffi::OsStr::from_bytes(bytes)))
    }
    #[cfg(not(unix))]
    {
        std::str::from_utf8(bytes)
            .map(std::path::PathBuf::from)
            .map_err(|error| format!("filename is not representable on this host: {error}"))
    }
}

/// The filename after a linker script's explicit sysroot prefix, as written.
/// Splitting native encoded bytes at ASCII syntax preserves the host's path
/// encoding.
pub fn sysroot_rest(input: &std::path::Path) -> Option<&std::path::Path> {
    let bytes = input.as_os_str().as_encoded_bytes();
    let rest = bytes
        .strip_prefix(b"=")
        .or_else(|| bytes.strip_prefix(b"${SYSROOT}"))
        .or_else(|| bytes.strip_prefix(b"$SYSROOT"))?;
    #[cfg(unix)]
    let rest: &std::ffi::OsStr = std::os::unix::ffi::OsStrExt::from_bytes(rest);
    #[cfg(not(unix))]
    // SAFETY: the slice comes from as_encoded_bytes and is split only at
    // ASCII boundaries, which cannot split a native multibyte encoding.
    let rest = unsafe { std::ffi::OsStr::from_encoded_bytes_unchecked(rest) };
    Some(std::path::Path::new(rest))
}

/// The filename after a linker script's explicit sysroot prefix, relative to
/// the sysroot.
pub fn sysroot_tail(input: &std::path::Path) -> Option<&std::path::Path> {
    let rest = sysroot_rest(input)?;
    Some(rest.strip_prefix("/").unwrap_or(rest))
}

/// A script's directory spelling without normalizing interior `.` components.
/// The reference linkers retain those bytes in opened INPUT filenames.
pub fn script_parent(script: &std::path::Path) -> &std::path::Path {
    let bytes = script.as_os_str().as_encoded_bytes();
    let parent =
        bytes.iter().rposition(|&byte| byte == b'/' || cfg!(windows) && byte == b'\\').map_or(&bytes[..0], |at| {
            let end = at + usize::from(at == 0 || cfg!(windows) && bytes.get(at.wrapping_sub(1)) == Some(&b':'));
            &bytes[..end]
        });
    #[cfg(unix)]
    let parent: &std::ffi::OsStr = std::os::unix::ffi::OsStrExt::from_bytes(parent);
    #[cfg(not(unix))]
    // SAFETY: as_encoded_bytes is split only at an ASCII directory separator.
    let parent = unsafe { std::ffi::OsStr::from_encoded_bytes_unchecked(parent) };
    std::path::Path::new(parent)
}

/// Preserve the sysroot's logical namespace until the filesystem open. Absolute
/// names in a script physically inside that root inherit it, including symlinks.
pub fn sysroot_input_path(
    root: Option<&std::path::Path>,
    chroot: Option<&std::path::Path>,
    script: &std::path::Path,
    input: &std::path::Path,
    (lld, inside): (bool, &std::cell::OnceCell<bool>),
) -> std::path::PathBuf {
    if let Some(rest) = sysroot_rest(input) {
        // Without a sysroot (or with `/`, which GNU ld trims to none) the
        // marker is dropped: `=a.o` is `a.o`, `=/usr/lib/a.o` is `/usr/lib/a.o`.
        let Some(root) = root.filter(|root| *root != std::path::Path::new("/")) else { return rest.to_path_buf() };
        return root.join(rest.strip_prefix("/").unwrap_or(rest));
    }
    if input.is_absolute()
        && let Some(root) = root
        && *inside.get_or_init(|| script_is_in_sysroot(root, chroot, script, lld))
    {
        return root.join(input.strip_prefix("/").unwrap_or(input));
    }
    input.to_path_buf()
}

/// LLD checks the named script's ancestors, including when a staging
/// symlink points out of the sysroot. GNU checks the resolved script itself.
#[cold]
fn script_is_in_sysroot(
    root: &std::path::Path,
    chroot: Option<&std::path::Path>,
    script: &std::path::Path,
    lld: bool,
) -> bool {
    if lld && root.as_os_str().is_empty() {
        return false;
    }
    let Ok(root) = bald_chroot::resolve(chroot, root).canonicalize() else {
        return false;
    };
    let script = bald_chroot::resolve(chroot, script);
    if lld {
        script
            .ancestors()
            .take_while(|path| !path.as_os_str().is_empty())
            .any(|path| path.canonicalize().is_ok_and(|path| path == root))
    } else {
        script.canonicalize().is_ok_and(|path| path.starts_with(root))
    }
}
