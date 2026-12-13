//! Check a GNU-style frozen, direct list of small ELF providers against the
//! imported function calls of a PIE. No preload, transitive dependencies,
//! IFUNC or runtime plug-ins.
#![forbid(unsafe_code)]

mod providers;
mod rebases;
mod versions;

use bald_validate_dynsym::{HashStyle, Library, dispatch};
use bald_validate_elf::{Elf, ReadError, dynamic, hash};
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
    /// True for -z now, false for the default lazy binding.
    pub now: bool,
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
    /// For an initial-exec TLS import, the GOT write must denote
    /// TLS_base(definition's dependency) + tls_offset - TP.
    pub tls_offset: Option<u64>,
    /// A canonical address assigned by the executable. A function
    /// stays undefined, but its dynamic value must name its own PLT.
    /// An object designates storage populated by its COPY relocation.
    pub address: Option<u64>,
    pub plt: Option<u64>,
    pub got: Option<u64>,
}

/// A provider's own exported function may be interposed by an earlier
/// definition in this executable's frozen search scope. Both identities
/// use the dependency index in Request and the dynamic symbol table row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProviderCall {
    pub reference: (usize, usize),
    pub definition: (usize, usize),
}

/// Binding of a DSO's preemptible TLS access. The module is the
/// defining dependency, which need not be the referencing dependency.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProviderTls {
    pub reference: (usize, usize),
    pub definition: (usize, usize),
    pub offset: u64,
}

#[derive(Debug)]
pub struct Client<'a> {
    needed: Vec<usize>,
    imports: Vec<Import<'a>>,
    references: BTreeMap<(usize, usize), usize>,
    imported_pointers: BTreeMap<(usize, usize), usize>,
    dynamic_fields: usize,
    pie: bool,
    local: BTreeMap<u64, u64>,
    provider_calls: Vec<ProviderCall>,
    provider_tls: Vec<ProviderTls>,
}

impl<'a> Client<'a> {
    pub fn needed(&self) -> &[usize] {
        &self.needed
    }

    /// Use this table for the ordinary code checks. Finishing the table
    /// proves every candidate local GOT slot has a live code reference.
    pub fn local_got(&self) -> bald_validate_got::Table<'static> {
        bald_validate_got::Table::client_with_locals(self.pie, &self.local)
    }

    /// Distinct verified loader writes. A folded PLT stub and its GOT
    /// address can share a GLOB_DAT relocation.
    pub fn dynamic_fields(&self) -> usize {
        self.dynamic_fields
    }

    pub fn provider_calls(&self) -> &[ProviderCall] {
        &self.provider_calls
    }

    pub fn provider_tls(&self) -> &[ProviderTls] {
        &self.provider_tls
    }

    pub fn imports(&self) -> &[Import<'a>] {
        &self.imports
    }

    /// The ordinary field checker must verify each call at its actual
    /// location against this unbiased PLT address.
    pub fn target(&self, file: usize, symbol: usize) -> Option<u64> {
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].plt
    }

    /// Bald stores just the input addend before the loader writes S + A.
    pub fn has_pointer(&self, file: usize, symbol: usize) -> bool {
        self.imported_pointers.contains_key(&(file, symbol))
    }

    pub fn direct(&self, file: usize, symbol: usize) -> Option<u64> {
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].address
    }

    /// The GLOB_DAT or TPOFF64 slot used by a GOT input relocation.
    pub fn got(&self, file: usize, symbol: usize) -> Option<u64> {
        let &row = self.references.get(&(file, symbol))?;
        self.imports[row - 1].got
    }
}

pub fn generated_for_client(image: &Elf<'_>) -> impl Fn(&[u8]) -> bool {
    let copies = bald_validate_provider::copy::sections(image);
    move |name| generated(name) || copies.contains(name)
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
            | b".got"
            | b".plt.got"
            | b".rela.dyn"
            | b".relr.dyn"
            | b".rela.plt"
    )
}

fn half(bytes: &[u8]) -> u16 {
    u16::from_le_bytes(bytes[..2].try_into().unwrap())
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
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
        // A canonical address must be searchable by other modules.
        // GNU ld also hashes import rows with a folded PLT GOT entry.
        let folded = view.section(b".plt.got");
        let hashed = |i: &Import<'_>| {
            i.address.is_some()
                || folded.is_some_and(|s| i.plt.is_some_and(|va| (s.addr..s.addr + s.size).contains(&va)))
        };
        if let Some(first) = imports.iter().find(|i| hashed(i)).map(|i| i.row) {
            if !imports[first - 1..].iter().all(hashed) {
                return Err("wrong hashed client rows".into());
            }
            hash::check_gnu(table.data, first..imports.len() + 1, |row| imports[row - 1].name)?;
            return Ok(());
        }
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
    address: impl Fn(usize, usize) -> Option<u64>,
    request: Request<'_>,
    reserved: bool,
    lld: bool,
    mode: bald_validate_pie::Mode,
) -> Result<Client<'a>, ReadError> {
    let providers::Scope { needed, mut expected, resolver } = providers::resolve(
        objects,
        |f, s| address(f, s).is_some(),
        request.libraries,
        image.kind == elf::ET_EXEC,
        lld,
    )?;
    let mut view = dynamic::read(image, generated)?;
    bald_validate_startup::check_tags(image, &mut view.tags)?;
    let mut names = BTreeSet::new();
    interpreter(image, &view, request.interpreter)?;
    search(&mut view, request, &needed, &mut names)?;
    if request.now {
        view.tags.require(elf::DT_FLAGS, u64::from(elf::DF_BIND_NOW))?;
    }
    let flags = if image.kind == elf::ET_DYN { elf::DF_1_PIE } else { 0 } | if request.now { elf::DF_1_NOW } else { 0 };
    if flags != 0 {
        view.tags.require(elf::DT_FLAGS_1, u64::from(flags))?;
    }
    let local = dispatch::local_slots(&view, reserved)?;
    view.tags.require(elf::DT_DEBUG, 0)?;
    let abi = if mode == bald_validate_pie::Mode::Relr {
        versions::relr_requirement(request.libraries, &needed)?
    } else {
        None
    };
    let versions = versions::read(&mut view, request.libraries, &expected, abi)?;
    if let Some((_, name)) = abi {
        names.insert(name);
    }
    let mut uses = Vec::new();
    let mut copies = bald_validate_provider::copy::Copies::default();
    let dynamic_fields = [b".rela.plt", b".rela.dyn"]
        .iter()
        .filter_map(|&name| view.section(name))
        .map(|s| s.data.as_chunks::<24>().0.iter().filter(|row| **row != [0; 24]).count())
        .sum::<usize>();
    let (provider_calls, provider_tls) = providers::bindings(&needed, request.libraries)?;
    let mut client = Client {
        needed,
        imports: Vec::new(),
        references: BTreeMap::new(),
        imported_pointers: BTreeMap::new(),
        dynamic_fields,
        local,
        pie: image.kind == elf::ET_DYN,
        provider_calls,
        provider_tls,
    };
    for (row, record) in view.symbols.data.as_chunks::<24>().0.iter().enumerate().skip(1) {
        let name = string(view.strings.data, u64::from(word(record)))?;
        let (index, version) = versions.lookup(row)?;
        let Some(symbol) = expected.remove(&(name, version)) else {
            return Err(format!("unexpected import or version at row {row}").into());
        };
        let direct = symbol
            .references
            .iter()
            .any(|&(_, _, access)| matches!(access, providers::Access::Copy | providers::Access::Direct));
        let value = u64::from_le_bytes(record[8..16].try_into().unwrap());
        let copy = direct && symbol.info & 15 == elf::STT_OBJECT;
        if copy {
            if index == 0 {
                return Err("local COPY symbol".into());
            }
            let (provider, source) = symbol.definition.ok_or("unresolved COPY")?;
            copies.register(row, record, request.libraries[provider].library, source)?;
        } else if record[4] != symbol.info
            || record[5..8] != [0; 3]
            || record[16..] != [0; 8]
            || (value != 0) != direct
            || index == 0 && symbol.definition.is_some()
        {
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
            tls_offset: symbol.tls_offset,
            address: direct.then_some(value),
            plt: None,
            got: None,
        });
        let mut plt = false;
        let mut got = false;
        for (file, symbol, access) in symbol.references {
            match access {
                providers::Access::Copy => {}
                providers::Access::Direct | providers::Access::DynamicPointer if copy => {}
                providers::Access::Got if copy => return Err(ReadError::Unsupported("mixed COPY and GOT".into())),
                providers::Access::Got => got = true,
                providers::Access::Plt | providers::Access::Direct => plt = true,
                providers::Access::DynamicPointer => {
                    client.imported_pointers.insert((file, symbol), row);
                }
            }
            client.references.insert((file, symbol), row);
        }
        uses.push((plt, got));
    }
    if !expected.is_empty() {
        return Err("missing client import".into());
    }
    if view.strings.data.split(|&b| b == 0).any(|s| !s.is_empty() && !names.contains(s)) {
        return Err("unexplained client dynamic string".into());
    }
    let (relatives, packed, trailing) =
        rebases::check(objects, image, &mut view, address, mode, &client.imported_pointers, &client.local)?;
    let trailing = copies.check(image, &view, trailing, lld)?;
    client.dynamic_fields += packed;
    let slots =
        dispatch::check(image, &mut view, request.now, resolver, reserved, (relatives, trailing), client.local.len())?;
    for (import, slot) in client.imports.iter_mut().zip(slots) {
        if import.address.is_some() && !copies.contains(import.row) && import.address != slot.plt {
            return Err(format!("wrong canonical PLT address for import {}", import.row).into());
        }
        import.plt = slot.plt;
        import.got = slot.got;
    }
    hashes(&view, request.hashes, &client.imports)?;
    for (import, expected) in client.imports.iter().zip(uses) {
        if (import.plt.is_some(), import.got.is_some()) != expected {
            return Err(format!("wrong PLT or GOT use for import {}", import.row).into());
        }
    }
    view.tags.finish()?;
    Ok(client)
}
