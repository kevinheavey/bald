//! Decode script text without imposing an encoding on ignored comments.
use std::borrow::Cow;
#[cfg(unix)]
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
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
pub fn native_path(bytes: &[u8]) -> Result<PathBuf, String> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Ok(PathBuf::from(OsStr::from_bytes(bytes)))
    }
    #[cfg(not(unix))]
    {
        std::str::from_utf8(bytes)
            .map(PathBuf::from)
            .map_err(|error| format!("filename is not representable on this host: {error}"))
    }
}

/// The path after an explicit sysroot prefix, as written.
pub fn sysroot_rest(input: &Path) -> Option<Cow<'_, Path>> {
    let marker = bald_input_selection::sysroot_marker(input.as_os_str().as_encoded_bytes());
    (marker > 0).then(|| skip_ascii(input, marker))
}

/// `path` without its first `count` characters, which must be ASCII. The rest keeps the host's path encoding.
pub fn skip_ascii(path: &Path, count: usize) -> Cow<'_, Path> {
    #[cfg(unix)]
    return Cow::Borrowed(Path::new(<OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(
        &path.as_os_str().as_encoded_bytes()[count..],
    )));
    #[cfg(windows)]
    return Cow::Owned(from_units(units(path).skip(count)));
}

/// `path` with GNU ld's sysroot prefix replaced. Without a sysroot (or with `/`, which GNU ld trims to none) the
/// prefix is dropped: `=a.o` is `a.o`, `=/usr/lib/a.o` is `/usr/lib/a.o`. None without a prefix.
pub fn expand_sysroot(root: Option<&Path>, path: &Path) -> Option<PathBuf> {
    let rest = sysroot_rest(path)?;
    Some(root.map_or_else(|| rest.to_path_buf(), |root| below_sysroot(root, &rest)))
}

/// Windows paths are split as UTF-16, which keeps unpaired surrogates.
#[cfg(windows)]
fn units(path: &Path) -> impl Iterator<Item = u16> {
    std::os::windows::ffi::OsStrExt::encode_wide(path.as_os_str())
}

#[cfg(windows)]
fn from_units(units: impl Iterator<Item = u16>) -> PathBuf {
    <std::ffi::OsString as std::os::windows::ffi::OsStringExt>::from_wide(&units.collect::<Vec<_>>()).into()
}

/// A script's directory spelling without normalizing interior `.` components.
/// The reference linkers retain those bytes in opened INPUT filenames.
pub fn script_parent(script: &Path) -> Cow<'_, Path> {
    #[cfg(unix)]
    {
        let bytes = script.as_os_str().as_encoded_bytes();
        // Only the root directory keeps its separator.
        let end = bytes.iter().rposition(|&byte| byte == b'/').map_or(0, |at| at.max(1));
        Cow::Borrowed(Path::new(<OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(&bytes[..end])))
    }
    #[cfg(windows)]
    {
        let is = |unit: u16, ascii: u8| unit == u16::from(ascii);
        let path: Vec<u16> = units(script).collect();
        let end = path
            .iter()
            .rposition(|&unit| is(unit, b'/') || is(unit, b'\\'))
            .map_or(0, |at| at + usize::from(at == 0 || is(path[at - 1], b':')));
        Cow::Owned(from_units(path[..end].iter().copied()))
    }
}

/// The directory in which GNU ld looks for a script's relative names.
pub fn gnu_script_parent(script: &Path) -> Cow<'_, Path> {
    #[cfg(unix)]
    let parent = {
        let bytes = script.as_os_str().as_encoded_bytes();
        let end = bald_input_selection::script_directory(bytes);
        Cow::Borrowed(Path::new(<OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(&bytes[..end])))
    };
    #[cfg(windows)]
    let parent = script_parent(script);
    if parent.as_os_str().is_empty() { Cow::Borrowed(Path::new(".")) } else { parent }
}

/// `path` below `root`, spelled as the reference linkers do: they put the bytes together, so `root/` and `/a.o`
/// give `root//a.o`, and `root` and `a.o` give `roota.o`. The root `/` adds nothing.
pub fn below_sysroot(root: &Path, path: &Path) -> PathBuf {
    if root.as_os_str() == "/" {
        return path.to_path_buf();
    }
    let mut joined = root.as_os_str().to_os_string();
    joined.push(path);
    joined.into()
}

/// The directory that LLD searches for `path`, whose `=` in front stands for the sysroot. None without one.
pub fn lld_directory(path: &Path, root: Option<&Path>) -> Option<PathBuf> {
    let tail = path.as_os_str().as_encoded_bytes().strip_prefix(b"=")?;
    Some(match root.filter(|root| !root.as_os_str().is_empty()) {
        Some(root) => {
            let slashes = tail.iter().take_while(|&&byte| byte == b'/').count();
            root.join(skip_ascii(path, 1 + slashes))
        }
        None => skip_ascii(path, 1).into_owned(),
    })
}

/// Preserve the sysroot's logical namespace until the filesystem open. Absolute
/// names in a script physically inside that root inherit it, including symlinks.
pub fn sysroot_input_path(
    root: Option<&Path>,
    chroot: Option<&Path>,
    script: &Path,
    input: &Path,
    (lld, inside): (bool, &std::cell::OnceCell<bool>),
) -> PathBuf {
    if let Some(path) = expand_sysroot(root, input) {
        return path;
    }
    if input.is_absolute()
        && let Some(root) = root
        && *inside.get_or_init(|| script_is_in_sysroot(root, chroot, script, lld))
    {
        return below_sysroot(root, input);
    }
    input.to_path_buf()
}

/// LLD checks the named script's ancestors, including when a staging
/// symlink points out of the sysroot. GNU checks the resolved script itself.
#[cold]
fn script_is_in_sysroot(root: &Path, chroot: Option<&Path>, script: &Path, lld: bool) -> bool {
    if lld && root.as_os_str().is_empty() {
        return false;
    }
    let root = bald_chroot::resolve(chroot, root);
    let script = bald_chroot::resolve(chroot, script);
    if lld {
        // As LLD's `sys::fs::equivalent`. Resolving every ancestor's links
        // took 38,000 system calls for TensorFlow's 960 `-lpthread`s and such.
        let Some(root) = directory_identity(&root) else { return false };
        script
            .ancestors()
            .take_while(|path| !path.as_os_str().is_empty())
            .any(|path| directory_identity(path).is_some_and(|path| path == root))
    } else {
        root.canonicalize().is_ok_and(|root| script.canonicalize().is_ok_and(|path| path.starts_with(root)))
    }
}

#[cfg(unix)]
fn directory_identity(path: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    path.metadata().ok().map(|metadata| (metadata.dev(), metadata.ino()))
}

#[cfg(not(unix))]
fn directory_identity(path: &Path) -> Option<PathBuf> {
    path.canonicalize().ok()
}
