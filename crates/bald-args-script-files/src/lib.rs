pub mod opening;
pub mod symbols;
use anyhow::{Context, Result};
pub mod memory;
use bald_args_values::{parse_remap_bytes, parse_remap_bytes_for};
use bald_symbol_list::SymbolList;
use std::path::{Path, PathBuf};
pub mod named;

/// Overlap a mapped version script's fingerprint with its syntax check.
/// On a large rustc export list the single hash thread can outlast the
/// parallel parser if the scheduler puts it on an efficiency core.
pub fn hash_while_parsing<T>(bytes: &[u8], parse: impl FnOnce() -> T) -> (u64, T) {
    // The embedded call's scope is local to the caller. Only the new
    // thread may narrow its own CPU mask.
    let prefer_fast = bytes.len() >= 96 << 20 && !bald_execution::embedded();
    std::thread::scope(|scope| {
        let hash = bald_execution::threads::spawn_scoped(scope, || {
            if prefer_fast {
                bald_pool_topology::TopologySnapshot::prefer_performance_core_for_helper();
            }
            bald_args_values::content_hash(bytes)
        });
        let text = parse();
        (hash.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)), text)
    })
}

/// Record an option file and fold its contents into the null-link fingerprint.
#[inline]
pub fn read_aux_file<const ROTATION: u32>(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    aux_hash: &mut u64,
) -> std::io::Result<Vec<u8>> {
    aux_files.push(path.into());
    let bytes = std::fs::read(bald_chroot::resolve(root, Path::new(path)))?;
    *aux_hash = aux_hash.rotate_left(ROTATION) ^ bald_args_values::content_hash(&bytes);
    Ok(bytes)
}

fn list_space(byte: &u8) -> bool {
    byte.is_ascii_whitespace() || *byte == 0x0b
}

/// Trim the ASCII separators used by LLD's text input files, including VT.
#[inline]
pub fn trim_list_line(line: &[u8]) -> &[u8] {
    &line[trimmed(line)]
}

#[inline]
fn trimmed(line: &[u8]) -> std::ops::Range<usize> {
    let start = line.iter().position(|byte| !list_space(byte)).unwrap_or(line.len());
    start..line.iter().rposition(|byte| !list_space(byte)).map_or(start, |i| i + 1)
}

/// Read LLD line-based symbol/section lists, or GNU retain-file tokens.
pub fn read_symbol_list(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    aux_hash: &mut u64,
    gnu_tokens: bool,
) -> Result<Vec<Vec<u8>>> {
    let text =
        read_aux_file::<9>(aux_files, root, path, aux_hash).with_context(|| format!("reading symbol list {path}"))?;
    if gnu_tokens {
        return Ok(text.split(list_space).filter(|name| !name.is_empty()).map(<[u8]>::to_vec).collect());
    }
    let lines = text.split(|&b| b == b'\n').map(|line| &line[listed_name(line)]);
    Ok(lines.filter(|name| !name.is_empty()).map(<[u8]>::to_vec).collect())
}

/// Where the name is on a line of an LLD list: nowhere on a blank line or a comment.
fn listed_name(line: &[u8]) -> std::ops::Range<usize> {
    let name = trimmed(line);
    if line[name.clone()].starts_with(b"#") { 0..0 } else { name }
}

/// [`read_symbol_list`]'s line-based form, for lists as long as a program.
pub fn read_symbol_order(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    aux_hash: &mut u64,
) -> Result<SymbolList> {
    let text =
        read_aux_file::<9>(aux_files, root, path, aux_hash).with_context(|| format!("reading symbol list {path}"))?;
    SymbolList::from_lines(path, text, listed_name).with_context(|| format!("symbol list {path} is larger than 4 GiB"))
}

pub fn read_remap_file(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    rules: &mut Vec<(Vec<u8>, PathBuf)>,
    aux_hash: &mut u64,
) -> Result<()> {
    read_remap_file_for(aux_files, root, path, rules, aux_hash, true)
}

fn read_remap_file_for(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    rules: &mut Vec<(Vec<u8>, PathBuf)>,
    aux_hash: &mut u64,
    lld: bool,
) -> Result<()> {
    let text = read_aux_file::<7>(aux_files, root, path, aux_hash).with_context(|| format!("cannot read {path}"))?;
    for line in text.split(|b| *b == b'\n') {
        if !lld {
            if let Some(rule) = gnu_remap(line)? {
                rules.push(rule);
            }
            continue;
        }
        // LLD trims ASCII separators and recognizes only whole-line comments.
        // Hashes and Unicode whitespace within a rule are filename bytes.
        let line = trim_list_line(line);
        if !line.is_empty() && !line.starts_with(b"#") {
            rules.push(parse_remap_bytes(line)?);
        }
    }
    Ok(())
}

// GNU's file grammar reads two words separated by whitespace or a single
// equals. Further words are ignored; unlike direct rules, filenames cannot
// contain those separators. In particular a second equals yields an empty name.
fn gnu_remap(line: &[u8]) -> Result<Option<(Vec<u8>, PathBuf)>> {
    let space = |b: &u8| b.is_ascii_whitespace();
    let Some(start) = line.iter().position(|b| !space(b)) else {
        return Ok(None);
    };
    let line = &line[start..];
    if line.starts_with(b"#") {
        return Ok(None);
    }
    let separator = |b: &u8| space(b) || *b == b'=';
    let at = line
        .iter()
        .position(|b| separator(b) || *b == b'#')
        .filter(|&at| line[at] != b'#')
        .with_context(|| format!("malformed remap file entry: {:?}", String::from_utf8_lossy(line)))?;
    let rest = &line[at + 1..];
    let start = rest
        .iter()
        .position(|b| !space(b))
        .filter(|&start| rest[start] != b'#')
        .with_context(|| format!("malformed remap file entry: {:?}", String::from_utf8_lossy(line)))?;
    let rest = &rest[start..];
    let to = &rest[..rest.iter().position(|b| separator(b) || *b == b'#').unwrap_or(rest.len())];
    #[cfg(unix)]
    let path = {
        use std::os::unix::ffi::OsStrExt;
        PathBuf::from(std::ffi::OsStr::from_bytes(to))
    };
    #[cfg(not(unix))]
    let path = PathBuf::from(std::str::from_utf8(to)?);
    Ok(Some((line[..at].to_vec(), path)))
}

/// Store source positions only on opt-in remapping rules.
pub fn push_remap_rule(
    rules: &mut Vec<(Vec<u8>, PathBuf, usize)>,
    text: &str,
    (position, lld): (usize, bool),
) -> Result<()> {
    let (pattern, path) = parse_remap_bytes_for(text.as_bytes(), lld)?;
    rules.push((pattern, path, position));
    Ok(())
}
pub fn read_positioned_remap_file(
    aux_files: &mut Vec<PathBuf>,
    root: Option<&Path>,
    path: &str,
    rules: &mut Vec<(Vec<u8>, PathBuf, usize)>,
    aux_hash: &mut u64,
    (position, lld): (usize, bool),
) -> Result<()> {
    let mut parsed = Vec::new();
    read_remap_file_for(aux_files, root, path, &mut parsed, aux_hash, lld)?;
    rules.extend(parsed.into_iter().map(|(pattern, path)| (pattern, path, position)));
    Ok(())
}

/// INPUT opening names: GNU uses cwd/-L, LLD first tries its containing script.
pub fn script_input_path(root: Option<&Path>, script: &Path, input: PathBuf, dirs: &[PathBuf], lld: bool) -> PathBuf {
    let exists = |path: &Path| bald_chroot::resolve(root, path).is_file();
    if input.is_absolute() {
        return input;
    }
    if lld {
        let local = bald_script_text::script_parent(script).join(&input);
        if exists(&local) {
            return local;
        }
    }
    std::iter::once(input.clone())
        .chain(dirs.iter().map(|dir| dir.join(&input)))
        .find(|path| exists(path))
        .unwrap_or(input)
}
