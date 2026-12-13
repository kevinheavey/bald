//! Check a GNU-style frozen, direct list of small ELF providers against the
//! imported function calls of a PIE. No preload, transitive dependencies,
//! IFUNC or runtime plug-ins.
#![forbid(unsafe_code)]

mod dispatch;
mod providers;
mod versions;

use bald_validate_dynsym::{HashStyle, Library, hash};
use bald_validate_elf::{Elf, ReadError, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Dependency<'a> {
    pub library: &'a Library<'a>,
    pub as_needed: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Search<'a> {
    Rpath(&'a [u8]),
    Runpath(&'a [u8]),
}

#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    pub libraries: &'a [Dependency<'a>],
    pub interpreter: Option<&'a [u8]>,
    pub search: Option<Search<'a>>,
    pub hashes: HashStyle,
}

#[derive(Clone, Copy, Debug)]
pub struct Import<'a> {
    pub row: usize,
    pub name: &'a [u8],
    pub version: Option<&'a [u8]>,
    pub weak: bool,
    /// (Dependency index in the request, provider dynamic symbol row).
    /// None denotes an unprovided weak symbol in this frozen scope.
    pub definition: Option<(usize, usize)>,
    pub plt: u64,
}

#[derive(Debug)]
pub struct Client<'a> {
    needed: Vec<usize>,
    imports: Vec<Import<'a>>,
    references: BTreeMap<(usize, usize), usize>,
}

impl<'a> Client<'a> {
    pub fn needed(&self) -> &[usize] {
        &self.needed
    }

    pub fn imports(&self) -> &[Import<'a>] {
        &self.imports
    }

    /// The ordinary field checker must verify each call at its actual
    /// location against this unbiased PLT address.
    pub fn target(&self, file: usize, symbol: usize) -> Option<u64> {
        let &row = self.references.get(&(file, symbol))?;
        Some(self.imports[row - 1].plt)
    }
}

pub fn generated(name: &[u8]) -> bool {
    matches!(
        name,
        b".interp"
            | b".dynsym"
            | b".dynstr"
            | b".hash"
            | b".gnu.hash"
            | b".gnu.version"
            | b".gnu.version_r"
            | b".dynamic"
            | b".plt"
            | b".got.plt"
            | b".rela.plt"
    )
}

fn half(bytes: &[u8]) -> u16 {
    u16::from_le_bytes(bytes[..2].try_into().unwrap())
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

fn string(data: &[u8], offset: u64) -> Result<&[u8], ReadError> {
    let at = usize::try_from(offset).map_err(|_| "invalid .dynstr index")?;
    let tail = data.get(at..).ok_or("offset outside .dynstr")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated dynamic name")?;
    Ok(&tail[..end])
}

fn interpreter(image: &Elf<'_>, view: &dynamic::Tables<'_>, expected: Option<&[u8]>) -> Result<(), ReadError> {
    let mut headers = image.segments.iter().enumerate().filter(|(_, p)| p.kind == elf::PT_INTERP);
    let Some(path) = expected else {
        if headers.next().is_some() || view.section(b".interp").is_some() {
            return Err("unexpected ELF interpreter".into());
        }
        return Ok(());
    };
    let s = view.section(b".interp").ok_or("missing interpreter path")?;
    let (index, p) = headers.next().ok_or("missing PT_INTERP")?;
    if headers.next().is_some()
        || image.segments[..index].iter().any(|p| p.kind == elf::PT_LOAD)
        || (p.vaddr, p.offset, p.filesz, p.memsz) != (s.addr, s.offset, s.size, s.size)
        || p.flags != elf::PF_R
        || p.align != 1
        || path.is_empty()
        || path.contains(&0)
        || s.data.strip_suffix(&[0]) != Some(path)
    {
        return Err("wrong PT_INTERP or interpreter path".into());
    }
    Ok(())
}

fn search<'a>(
    view: &mut dynamic::Tables<'a>,
    request: Request<'_>,
    needed: &[usize],
    names: &mut BTreeSet<&'a [u8]>,
) -> Result<(), ReadError> {
    let offsets = view.tags.take_needed();
    if offsets.len() != needed.len() {
        return Err("wrong DT_NEEDED count".into());
    }
    for (offset, &provider) in offsets.into_iter().zip(needed) {
        let actual = string(view.strings.data, offset)?;
        if actual != request.libraries[provider].library.soname() {
            return Err(format!("wrong DT_NEEDED name or order at provider {provider}").into());
        }
        names.insert(actual);
    }
    if let Some(path) = request.search {
        let (tag, expected) = match path {
            Search::Rpath(name) => (elf::DT_RPATH, name),
            Search::Runpath(name) => (elf::DT_RUNPATH, name),
        };
        let actual = string(view.strings.data, view.tags.take(tag).ok_or("missing library search path")?)?;
        if actual != expected {
            return Err("wrong library search path".into());
        }
        names.insert(actual);
    }
    if view.tags.take(elf::DT_RUNPATH).is_some() || view.tags.take(elf::DT_RPATH).is_some() {
        return Err("unexpected library search path".into());
    }
    Ok(())
}

fn hashes(view: &dynamic::Tables<'_>, expected: HashStyle, imports: &[Import<'_>]) -> Result<(), ReadError> {
    if view.sysv.is_some() != (expected != HashStyle::Gnu) || view.gnu.is_some() != (expected != HashStyle::Sysv) {
        return Err("wrong client hash style".into());
    }
    if let Some(table) = view.sysv {
        hash::check_sysv(table.data, imports.len() + 1, |row| imports[row - 1].name)?;
    }
    if let Some(table) = view.gnu {
        // No exported symbols. GNU ld points at row one, Bald at the end.
        let data = table.data;
        if data.len() != 28
            || word(data) != 1
            || !matches!(word(&data[4..]) as usize, n if n == 1 || n == imports.len() + 1)
            || word(&data[8..]) != 1
            || word(&data[12..]) >= 32
            || data[16..] != [0; 12]
        {
            return Err("wrong client GNU hash".into());
        }
    }
    Ok(())
}

/// All direct objects precede the supplied libraries. Call after mapping
/// has been checked and before validating static fields against Client::target.
pub fn check<'a>(
    objects: &[Elf<'_>],
    image: &Elf<'a>,
    live: impl Fn(usize, usize) -> bool,
    request: Request<'_>,
) -> Result<Client<'a>, ReadError> {
    let (needed, mut expected) = providers::resolve(objects, live, request.libraries)?;
    let mut view = dynamic::read(image, generated)?;
    let mut names = BTreeSet::new();
    interpreter(image, &view, request.interpreter)?;
    search(&mut view, request, &needed, &mut names)?;
    view.tags.require(elf::DT_FLAGS_1, u64::from(elf::DF_1_PIE))?;
    view.tags.require(elf::DT_DEBUG, 0)?;
    let versions = versions::read(&mut view, request.libraries, &expected)?;
    let mut client = Client { needed, imports: Vec::new(), references: BTreeMap::new() };
    for (row, record) in view.symbols.data.as_chunks::<24>().0.iter().enumerate().skip(1) {
        let name = string(view.strings.data, u64::from(word(record)))?;
        let (index, version) = versions.lookup(row)?;
        let Some(symbol) = expected.remove(&(name, version)) else {
            return Err(format!("unexpected import or version at row {row}").into());
        };
        if record[4] != symbol.info || record[5..] != [0; 19] || index == 0 && symbol.definition.is_some() {
            return Err(format!("wrong client symbol metadata at row {row}").into());
        }
        let version = version.map(|(_, name)| name);
        names.insert(name);
        names.extend(version);
        client.imports.push(Import {
            row,
            name,
            version,
            weak: record[4] >> 4 == elf::STB_WEAK,
            definition: symbol.definition,
            plt: 0,
        });
        for reference in symbol.references {
            client.references.insert(reference, row);
        }
    }
    if !expected.is_empty() {
        return Err("missing client import".into());
    }
    if view.strings.data.split(|&b| b == 0).any(|s| !s.is_empty() && !names.contains(s)) {
        return Err("unexplained client dynamic string".into());
    }
    hashes(&view, request.hashes, &client.imports)?;
    dispatch::check(&mut view, &mut client.imports)?;
    view.tags.finish()?;
    Ok(client)
}
