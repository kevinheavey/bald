//! Read an overlay as LLVM's `RedirectingFileSystemParser` does: in one pass
//! over LLVM's lazy YAML walk. A walk can end early without a diagnostic
//! (LLVM's scanner drops a malformed verbatim tag that way, along with the
//! lookahead before it), and LLVM then uses what it had read. So a root or
//! setting after that point never takes effect, and a setting that applies
//! to roots only applies to the roots read after it.
use crate::Redirect;
use anyhow::{Context, Result, bail, ensure};
use bald_llvm_yaml::{NodeId, NodeKind, Stream};
use std::borrow::Cow;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    File,
    Directory,
    DirectoryRemap,
}

pub(crate) struct Entry<'a> {
    pub kind: Kind,
    pub name: Cow<'a, str>,
    pub contents: Option<Vec<Entry<'a>>>,
    pub external_contents: Option<Cow<'a, str>>,
    pub use_external_name: Option<bool>,
}

#[derive(Default)]
pub(crate) struct Document<'a> {
    pub case_sensitive: Option<bool>,
    pub use_external_names: Option<bool>,
    pub redirect: Option<Redirect>,
    /// `root-relative: overlay-dir`, as it was when the roots were read.
    pub roots_from_overlay_dir: bool,
    /// `overlay-relative`, as it was when the roots were read.
    pub overlay_relative: bool,
    pub roots: Vec<Entry<'a>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DocumentKey {
    Version,
    Roots,
    CaseSensitive,
    UseExternalNames,
    RootRelative,
    OverlayRelative,
    Fallthrough,
    RedirectingWith,
}
const DOCUMENT_KEYS: [(&str, DocumentKey); 8] = [
    ("version", DocumentKey::Version),
    ("roots", DocumentKey::Roots),
    ("case-sensitive", DocumentKey::CaseSensitive),
    ("use-external-names", DocumentKey::UseExternalNames),
    ("root-relative", DocumentKey::RootRelative),
    ("overlay-relative", DocumentKey::OverlayRelative),
    ("fallthrough", DocumentKey::Fallthrough),
    ("redirecting-with", DocumentKey::RedirectingWith),
];
#[derive(Clone, Copy, PartialEq, Eq)]
enum EntryKey {
    Name,
    Type,
    Contents,
    ExternalContents,
    UseExternalName,
}
const ENTRY_KEYS: [(&str, EntryKey); 5] = [
    ("name", EntryKey::Name),
    ("type", EntryKey::Type),
    ("contents", EntryKey::Contents),
    ("external-contents", EntryKey::ExternalContents),
    ("use-external-name", EntryKey::UseExternalName),
];

pub(crate) fn read(text: &str) -> Result<Document<'_>> {
    let mut stream = Stream::new(text);
    stream.next_document();
    let root = stream.root().filter(|&root| stream.kind(root) == NodeKind::Mapping);
    let result = root.context("Invalid vfs overlay: expected a mapping").and_then(|root| document(&mut stream, root));
    match stream.error() {
        Some(error) => bail!("Invalid vfs overlay YAML: {error}"),
        None => result,
    }
}

fn document<'a>(stream: &mut Stream<'a>, root: NodeId) -> Result<Document<'a>> {
    let mut document = Document::default();
    let mut seen = [false; DOCUMENT_KEYS.len()];
    let (mut overlay_dir, mut overlay_relative) = (false, false);
    while let Some(entry) = stream.next(root) {
        let (tag, key, value) = field(stream, entry, &DOCUMENT_KEYS, &mut seen)?;
        match tag {
            DocumentKey::Version => {
                ensure!(version(&string(stream, value, key)?), "Invalid vfs overlay: version must be 0")
            }
            DocumentKey::Roots => {
                let roots = sequence(stream, value, key)?;
                (document.roots_from_overlay_dir, document.overlay_relative) = (overlay_dir, overlay_relative);
                while let Some(root) = stream.next(roots) {
                    document.roots.push(read_entry(stream, root)?);
                }
            }
            DocumentKey::CaseSensitive => document.case_sensitive = Some(boolean(stream, value, key)?),
            DocumentKey::UseExternalNames => document.use_external_names = Some(boolean(stream, value, key)?),
            DocumentKey::OverlayRelative => overlay_relative = boolean(stream, value, key)?,
            DocumentKey::RootRelative => {
                let kind = string(stream, value, key)?;
                overlay_dir = match kind.to_ascii_lowercase().as_str() {
                    "cwd" => false,
                    "overlay-dir" => true,
                    _ => bail!("Invalid vfs overlay root-relative: {kind}"),
                };
            }
            DocumentKey::Fallthrough | DocumentKey::RedirectingWith => {
                ensure!(
                    document.redirect.is_none(),
                    "Invalid vfs overlay: fallthrough and redirecting-with are mutually exclusive"
                );
                document.redirect = Some(if tag == DocumentKey::Fallthrough {
                    if boolean(stream, value, key)? { Redirect::Fallthrough } else { Redirect::Only }
                } else {
                    let kind = string(stream, value, key)?;
                    match kind.to_ascii_lowercase().as_str() {
                        "fallthrough" => Redirect::Fallthrough,
                        "fallback" => Redirect::Fallback,
                        "redirect-only" => Redirect::Only,
                        _ => bail!("Invalid vfs overlay redirecting-with: {kind}"),
                    }
                });
            }
        }
    }
    ensure!(!stream.failed(), "Invalid vfs overlay YAML");
    ensure!(seen[DocumentKey::Version as usize], "Invalid vfs overlay: missing version");
    ensure!(seen[DocumentKey::Roots as usize], "Invalid vfs overlay: missing roots");
    Ok(document)
}

fn read_entry<'a>(stream: &mut Stream<'a>, node: NodeId) -> Result<Entry<'a>> {
    ensure!(stream.kind(node) == NodeKind::Mapping, "Invalid vfs overlay: expected a mapping");
    let mut seen = [false; ENTRY_KEYS.len()];
    let (mut kind, mut name, mut contents, mut external_contents, mut use_external_name) =
        (None, None, None, None, None);
    while let Some(entry) = stream.next(node) {
        let (tag, key, value) = field(stream, entry, &ENTRY_KEYS, &mut seen)?;
        match tag {
            EntryKey::Name => name = Some(string(stream, value, key)?),
            EntryKey::Type => {
                let text = string(stream, value, key)?;
                kind = Some(match text.as_ref() {
                    "file" => Kind::File,
                    "directory" => Kind::Directory,
                    "directory-remap" => Kind::DirectoryRemap,
                    _ => bail!("Invalid vfs overlay entry type: {text}"),
                });
            }
            EntryKey::Contents | EntryKey::ExternalContents => {
                ensure!(contents.is_none() && external_contents.is_none(), "Invalid vfs overlay: conflicting contents");
                if tag == EntryKey::Contents {
                    let children = sequence(stream, value, key)?;
                    let mut entries = Vec::new();
                    while let Some(child) = stream.next(children) {
                        entries.push(read_entry(stream, child)?);
                    }
                    contents = Some(entries);
                } else {
                    external_contents = Some(string(stream, value, key)?);
                }
            }
            EntryKey::UseExternalName => use_external_name = Some(boolean(stream, value, key)?),
        }
    }
    ensure!(!stream.failed(), "Invalid vfs overlay YAML");
    Ok(Entry {
        kind: kind.context("Invalid vfs overlay: missing type")?,
        name: name.context("Invalid vfs overlay: missing name")?,
        contents,
        external_contents,
        use_external_name,
    })
}

/// A mapping entry's key, which must be one of `keys` and new, and its value.
fn field<'k, K: Copy, const N: usize>(
    stream: &mut Stream<'_>,
    entry: NodeId,
    keys: &[(&'k str, K); N],
    seen: &mut [bool; N],
) -> Result<(K, &'k str, Option<NodeId>)> {
    let node = stream.key(entry);
    let key = string(stream, node, "key")?;
    let index = keys
        .iter()
        .position(|(known, _)| *known == key)
        .with_context(|| format!("Invalid vfs overlay: unknown key {key}"))?;
    ensure!(!seen[index], "Invalid vfs overlay: duplicate key {key}");
    seen[index] = true;
    Ok((keys[index].1, keys[index].0, stream.value(entry)))
}

/// LLVM's schema reads plain and quoted scalars only: not block scalars,
/// aliases or empty nodes.
fn string<'a>(stream: &mut Stream<'a>, node: Option<NodeId>, what: &str) -> Result<Cow<'a, str>> {
    let node = node.filter(|&node| stream.kind(node) == NodeKind::Scalar);
    node.and_then(|node| stream.scalar(node)).with_context(|| format!("Invalid vfs overlay: {what} must be a string"))
}

fn sequence(stream: &Stream<'_>, node: Option<NodeId>, what: &str) -> Result<NodeId> {
    node.filter(|&node| stream.kind(node) == NodeKind::Sequence)
        .with_context(|| format!("Invalid vfs overlay: {what} must be a sequence"))
}

fn boolean(stream: &mut Stream<'_>, node: Option<NodeId>, what: &str) -> Result<bool> {
    let text = string(stream, node, what)?;
    if ["true", "on", "yes"].iter().any(|v| text.eq_ignore_ascii_case(v)) || text == "1" {
        Ok(true)
    } else if ["false", "off", "no"].iter().any(|v| text.eq_ignore_ascii_case(v)) || text == "0" {
        Ok(false)
    } else {
        bail!("Invalid vfs overlay: {what} must be a boolean")
    }
}

/// LLVM's `getAsInteger<int>(10)` of a version that must then be 0.
fn version(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b == b'0')
}

#[test]
fn schema_keys_have_distinct_domains() {
    for (index, (_, key)) in DOCUMENT_KEYS.iter().enumerate() {
        assert_eq!(*key as usize, index);
    }
    for (input, reason) in [
        ("{version: 0, roots: [{version: 0}]}", "unknown key version"),
        ("{version: 0, roots: [], name: file}", "unknown key name"),
        ("{version: 0, version: 0, roots: []}", "duplicate key version"),
        ("{version: 0, roots: [], fallthrough: true, redirecting-with: fallback}", "mutually exclusive"),
    ] {
        let error = read(input).err().unwrap();
        assert!(error.to_string().contains(reason), "{error}");
    }
}
