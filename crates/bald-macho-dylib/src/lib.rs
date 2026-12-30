use anyhow::{Context, Result, bail};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use std::path::{Path, PathBuf};
mod reexports;
mod tbd_v5;
mod yaml;
use bald_macho_fat::dylib_slice;
use bald_macho_read::{array_bounds, command_iter, read_at, validate_string_table};
use bald_macho_tbd_json_schema::values::is_json_tbd;
use bald_macho_types::{
    DyldInfoCommand, DylibCommand, LC_DYLD_EXPORTS_TRIE, LC_DYLD_INFO, LC_DYLD_INFO_ONLY, LC_ID_DYLIB,
    LC_REEXPORT_DYLIB, LC_SUB_CLIENT, LC_SUB_FRAMEWORK, LC_SYMTAB, LinkeditDataCommand, MH_BUNDLE, MH_EXECUTE,
    MachHeader64, Nlist64, SymtabCommand,
};
/// A shared library on the link line: its install name (recorded as an
/// `LC_LOAD_DYLIB` dependency) and the set of symbols it exports.
#[derive(Clone, Default)]
pub struct MachoDylib {
    pub app_extension_unsafe: bool,
    pub warnings: Vec<String>,
    pub dead_strippable: bool,
    pub install_name: String,
    pub exports: Vec<Vec<u8>>,
    /// Weak definitions, wanted or not, require MH_WEAK_DEFINES for coalescing.
    pub weak_exports: Vec<Vec<u8>>,
    pub thread_local_exports: Vec<Vec<u8>>,
    /// Required re-exported install names whose symbols this library republishes.
    pub reexported: Vec<String>,
    /// Packed LC_ID_DYLIB versions; dyld requires at least this compatibility.
    pub compatibility_version: u32,
    pub current_version: u32,
    /// Own exports precede re-exports, preserving their strength when merging.
    pub own_exports: usize,
    /// Later stub documents whose exports follow the root library's own.
    pub inlined: Vec<Inlined>,
    /// Explicit clients permitted to link this library directly.
    pub allowable_clients: Vec<String>,
    /// The umbrella it belongs to, whose framework and siblings may link it.
    pub parent_umbrella: Option<String>,
    /// Exports taken from dependencies `-flat_namespace` loads, not re-exports.
    pub flat_inherited: Vec<Vec<u8>>,
}
/// Search result for a library inlined in a stub. Only a hit through
/// an explicit library or framework directory overrides that document.
#[derive(Debug, PartialEq, Eq)]
pub enum ExternalStub {
    Missing,
    UserDirectory(PathBuf),
    Fallback(PathBuf),
}

impl ExternalStub {
    #[inline]
    pub fn path(&self) -> Option<&Path> {
        match self {
            Self::Missing => None,
            Self::UserDirectory(path) | Self::Fallback(path) => Some(path),
        }
    }

    #[inline]
    pub fn overrides_inline(&self) -> bool {
        matches!(self, Self::UserDirectory(_))
    }
}

/// A library inlined in a later stub document.
#[derive(Clone, Debug, Default)]
pub struct Inlined {
    pub install_name: String,
    /// Where its exports, weak and thread-local exports, sit in the stub's lists.
    pub exports: std::ops::Range<usize>,
    pub weak_exports: std::ops::Range<usize>,
    pub thread_local_exports: std::ops::Range<usize>,
    pub compatibility_version: u32,
    pub current_version: u32,
    /// The stub re-exports it: one of its documents lists it.
    pub reexported: bool,
    /// It names allowable clients, which ld64 never links implicitly.
    pub allowable_clients: bool,
    /// Its own document says that application extensions may not use it.
    pub app_extension_unsafe: bool,
}
pub fn parse_dylib_bytes(
    name: &str,
    whole: &[u8],
    cputype: i32,
    subtype: Option<i32>,
) -> bald_error_core::Result<MachoDylib> {
    dylib_slice::<false>(name, whole, cputype, subtype)
        .and_then(|data| parse_dylib_bytes_impl(name, data, cputype))
        .with_kind(ErrorKind::InvalidInput)
}
/// `parse_dylib_bytes` for the executable a `-bundle_loader` binds to.
pub fn parse_loader_bytes(
    name: &str,
    whole: &[u8],
    cputype: i32,
    subtype: Option<i32>,
) -> bald_error_core::Result<MachoDylib> {
    dylib_slice::<true>(name, whole, cputype, subtype)
        .and_then(|data| parse_dylib_bytes_impl(name, data, cputype))
        .with_kind(ErrorKind::InvalidInput)
}
/// Binary LC_RPATH or target-filtered v5 stub paths, unexpanded. Only a re-export that is not found otherwise
/// needs them, so they are read on that miss rather than with the exports.
pub fn rpaths(whole: &[u8], cputype: i32, subtype: Option<i32>, arch: Option<&str>) -> Vec<Vec<u8>> {
    if is_json_tbd(whole) {
        return bald_macho_tbd_json_schema::rpaths(whole, arch).into_iter().map(String::into_bytes).collect();
    }
    bald_macho_tbd_policy::binary_rpaths(whole, cputype, subtype)
}
fn parse_dylib_bytes_impl(name: &str, data: &[u8], cputype: i32) -> Result<MachoDylib> {
    read_dylib(name, data, cputype).map_err(|error| bald_macho_read::error_in(name, error))
}

/// What the load commands of a dylib say.
#[derive(Default)]
struct Found {
    dylib: MachoDylib,
    install_name: Option<String>,
    /// An export command is authoritative even when it exports nothing.
    has_export_trie: bool,
    symtab: Option<SymtabCommand>,
}

fn read_dylib(name: &str, data: &[u8], cputype: i32) -> Result<MachoDylib> {
    let hdr: MachHeader64 = bald_macho_read::read_header(data)?;
    if hdr.cputype != cputype {
        bail!("{name}: Mach-O dylib architecture does not match the requested CPU");
    }
    let Found { mut dylib, install_name, has_export_trie, symtab } = read_commands(name, data, &hdr)?;
    dylib.install_name = match install_name {
        Some(install_name) => install_name,
        None if matches!(hdr.filetype, MH_EXECUTE | MH_BUNDLE) => name.to_owned(),
        None => bail!("{name}: dylib missing LC_ID_DYLIB load command"),
    };
    // Only older dylibs without a trie use the external-defined symbol table.
    if let Some(symtab) = symtab.filter(|_| !has_export_trie) {
        symbol_exports(name, data, &hdr, &symtab, &mut dylib)?;
    }
    dylib.app_extension_unsafe = hdr.flags & bald_macho_types::MH_APP_EXTENSION_SAFE == 0;
    dylib.dead_strippable = hdr.flags & bald_macho_types::MH_DEAD_STRIPPABLE_DYLIB != 0;
    dylib.own_exports = dylib.exports.len();
    Ok(dylib)
}

fn read_commands(name: &str, data: &[u8], hdr: &MachHeader64) -> Result<Found> {
    let mut found = Found::default();
    found.dylib.compatibility_version = 0x1_0000;
    found.dylib.current_version = 0x1_0000;
    for (_, lc, command) in command_iter(data, hdr)? {
        read_command(name, data, hdr.flags, lc.cmd, command, &mut found)?;
    }
    Ok(found)
}

fn read_command(name: &str, data: &[u8], flags: u32, code: u32, command: &[u8], found: &mut Found) -> Result<()> {
    match code {
        LC_SUB_CLIENT => found.dylib.allowable_clients.push(command_text(command, 12, "LC_SUB_CLIENT")?),
        LC_SUB_FRAMEWORK => found.dylib.parent_umbrella = Some(command_text(command, 12, "LC_SUB_FRAMEWORK")?),
        LC_ID_DYLIB => {
            let id: DylibCommand = read_at(command, 0, "LC_ID_DYLIB")?;
            found.dylib.compatibility_version = id.compatibility_version;
            found.dylib.current_version = id.current_version;
            found.install_name = Some(command_text(command, size_of::<DylibCommand>(), "LC_ID_DYLIB")?);
        }
        LC_REEXPORT_DYLIB => {
            let library = command_text(command, size_of::<DylibCommand>(), "LC_REEXPORT_DYLIB")?;
            // As ld64.lld: the flag promises dyld no re-exports.
            if flags & bald_macho_types::MH_NO_REEXPORTED_DYLIBS == 0 {
                found.dylib.reexported.push(library);
            }
        }
        LC_DYLD_EXPORTS_TRIE => {
            let trie: LinkeditDataCommand = read_at(command, 0, "LC_DYLD_EXPORTS_TRIE")?;
            trie_exports(name, data, trie.dataoff, trie.datasize, found)?;
        }
        LC_DYLD_INFO_ONLY | LC_DYLD_INFO => {
            let info: DyldInfoCommand = read_at(command, 0, "LC_DYLD_INFO")?;
            trie_exports(name, data, info.export_off, info.export_size, found)?;
        }
        LC_SYMTAB => found.symtab = Some(read_at(command, 0, "LC_SYMTAB")?),
        _ => {}
    }
    Ok(())
}

/// The text of a load command, whose offset is at 8, after its fixed part.
fn command_text(command: &[u8], fixed: usize, what: &str) -> Result<String> {
    let start = read_at::<u32>(command, 8, what)? as usize;
    let rest = command.get(start..).filter(|_| start >= fixed).with_context(|| format!("invalid {what} offset"))?;
    let end = memchr::memchr(0, rest).with_context(|| format!("unterminated {what}"))?;
    let text = std::str::from_utf8(&rest[..end]).with_context(|| format!("{what} name is not UTF-8"))?;
    Ok(text.to_owned())
}

fn trie_exports(name: &str, data: &[u8], start: u32, size: u32, found: &mut Found) -> Result<()> {
    found.has_export_trie = true;
    if size > 0 {
        let start = start as usize;
        let end = array_bounds::<1>(data, start, size as usize, "export trie")?;
        let names = bald_macho_export_trie::decode(&data[start..end])
            .with_context(|| format!("{name}: malformed export trie"))?;
        found.dylib.exports.extend(names.all);
        found.dylib.weak_exports.extend(names.weak);
        found.dylib.thread_local_exports.extend(names.tlv);
    }
    Ok(())
}

/// The type of each section.
fn section_kinds(data: &[u8], hdr: &MachHeader64) -> Result<Vec<u32>> {
    let arm = hdr.magic == bald_macho_types::MH_MAGIC;
    let segment = if arm { bald_macho_types::LC_SEGMENT } else { bald_macho_types::LC_SEGMENT_64 };
    let mut kinds = Vec::new();
    for (_, lc, command) in command_iter(data, hdr)? {
        if lc.cmd == segment {
            segment_kinds(command, arm, &mut kinds)?;
        }
    }
    Ok(kinds)
}

fn segment_kinds(command: &[u8], arm: bool, kinds: &mut Vec<u32>) -> Result<()> {
    for section in bald_macho_read::section_headers(command, arm)? {
        let section = section?;
        kinds.push(section.flags & bald_macho_types::SECTION_TYPE);
    }
    Ok(())
}

/// Export what the symbol table defines for others.
fn symbol_exports(
    name: &str,
    data: &[u8],
    hdr: &MachHeader64,
    symtab: &SymtabCommand,
    dylib: &mut MachoDylib,
) -> Result<()> {
    let kinds = section_kinds(data, hdr)?;
    let arm = hdr.magic == bald_macho_types::MH_MAGIC;
    let start = symtab.stroff as usize;
    let end = array_bounds::<1>(data, start, symtab.strsize as usize, "dylib string table")?;
    let strings = &data[start..end];
    validate_string_table(name, strings, "dylib string table")?;
    let rows =
        bald_macho_read::symbols(data, symtab.symoff as usize, symtab.nsyms as usize, arm, "dylib symbol table")?;
    for (i, row) in rows.enumerate() {
        symbol_export(name, strings, &kinds, i, &row?, dylib)?;
    }
    Ok(())
}

#[inline]
fn is_export(sym: &Nlist64) -> bool {
    !sym.is_stab() && sym.is_ext() && (sym.is_defined_sect() || sym.is_absolute())
}

#[inline]
fn symbol_export(
    name: &str,
    strings: &[u8],
    kinds: &[u32],
    i: usize,
    sym: &Nlist64,
    dylib: &mut MachoDylib,
) -> Result<()> {
    let offset = sym.n_strx as usize;
    if offset >= strings.len() {
        bail!("{name}: dylib symbol {i} name offset {offset} is outside its string table");
    }
    if !is_export(sym) {
        return Ok(());
    }
    if offset == 0 {
        bail!("{name}: exported dylib symbol {i} has an empty name");
    }
    let rest = &strings[offset..];
    let end = memchr::memchr(0, rest).context("unterminated dylib symbol name")?;
    let symbol = &rest[..end];
    // As in ld64 and LLD, the bit also counts for an absolute symbol.
    if sym.n_desc & bald_macho_types::N_WEAK_DEF != 0 {
        dylib.weak_exports.push(symbol.to_vec());
    }
    if sym.is_defined_sect()
        && sym.n_sect != 0
        && kinds.get(usize::from(sym.n_sect) - 1) == Some(&bald_macho_types::S_THREAD_LOCAL_VARIABLES)
    {
        dylib.thread_local_exports.push(symbol.to_vec());
    }
    dylib.exports.push(symbol.to_vec());
    Ok(())
}

pub fn is_tbd(data: &[u8]) -> bool {
    // Bytes, not text: 64 bytes may end inside a UTF-8 sequence. TAPI v1
    // opens with a bare `---`; the later YAML versions name their tag.
    let head = data[..data.len().min(64)].trim_ascii_start();
    head.starts_with(b"--- !tapi-tbd")
        || (head.starts_with(b"---") && memchr::memmem::find(head, b"\narchs:").is_some())
        || is_json_tbd(data)
}
pub fn parse_tbd_bytes(
    path: &Path,
    data: &[u8],
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
) -> bald_error_core::Result<MachoDylib> {
    parse_tbd_bytes_impl::<true, false>(path, data, arch, keep).with_kind(ErrorKind::InvalidInput)
}
fn parse_tbd_bytes_impl<const EXPORTS: bool, const IMPLICIT: bool>(
    path: &Path,
    data: &[u8],
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
) -> Result<MachoDylib> {
    let text = std::str::from_utf8(data).with_context(|| format!("reading {}", path.display()))?;
    (bald_macho_tbd_policy::ensure_whole(text, is_json_tbd(data)))
        .and_then(|()| parse_tbd_text_impl::<EXPORTS>(text, arch, keep, IMPLICIT))
        .with_context(|| format!("{}: cannot parse text stub", path.display()))
}
pub fn parse_tbd_implicit(
    path: &Path,
    data: &[u8],
    arch: Option<&str>,
    metadata: bool,
) -> bald_error_core::Result<MachoDylib> {
    if metadata {
        parse_tbd_bytes_impl::<false, true>(path, data, arch, &|_| false)
    } else {
        parse_tbd_bytes_impl::<true, true>(path, data, arch, &|_| true)
    }
    .with_kind(ErrorKind::InvalidInput)
}
pub fn parse_tbd_metadata_bytes(path: &Path, data: &[u8], arch: Option<&str>) -> bald_error_core::Result<MachoDylib> {
    parse_tbd_bytes_impl::<false, false>(path, data, arch, &|_| false).with_kind(ErrorKind::InvalidInput)
}
#[doc(hidden)]
pub fn parse_tbd_text<const EXPORTS: bool>(
    text: &str,
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
) -> bald_error_core::Result<MachoDylib> {
    parse_tbd_text_impl::<EXPORTS>(text, arch, keep, false).with_kind(ErrorKind::InvalidInput)
}
fn parse_tbd_text_impl<const EXPORTS: bool>(
    text: &str,
    arch: Option<&str>,
    keep: &dyn Fn(&[u8]) -> bool,
    implicit: bool,
) -> Result<MachoDylib> {
    if is_json_tbd(text.as_bytes()) {
        return tbd_v5::parse::<EXPORTS>(text, arch, keep, implicit);
    }
    if !bald_macho_tbd_syntax::properties::has_properties(text)
        && let Some(dylib) = yaml::parse_records::<EXPORTS>(text, arch, keep, implicit)?
    {
        return Ok(dylib);
    }
    let value = bald_macho_tbd_policy::property_json(text, arch, implicit)?;
    tbd_v5::parse_value::<EXPORTS, false>(value, arch, keep, implicit)
}
