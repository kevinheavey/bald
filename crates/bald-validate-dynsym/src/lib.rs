//! Dynamic symbol contract for small, individually checked x86-64 ELF libraries.
//! The caller checks load mapping and contribution bytes. This checker
//! derives the loader-visible symbols directly from input definitions.
#![forbid(unsafe_code)]

mod dependencies;
pub mod script {
    pub type Script<'a> = bald_validate_version_script::Script<'a>;
}
mod tables;

use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Symbol, hash, storage};
use bald_validate_got::fields;
use object::elf;
use script::Script;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HashStyle {
    Sysv,
    Gnu,
    Both,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Binding {
    Preemptible,
    Symbolic,
    SymbolicFunctions,
}

#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    pub soname: &'a [u8],
    pub hashes: HashStyle,
    pub version_script: Option<&'a [u8]>,
    /// The GNU personality emits an extra absolute OBJECT symbol for each version
    /// definition. The LLD personality omits those symbols.
    pub version_symbols: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Export<'a> {
    pub row: usize,
    pub symbol: Symbol<'a>,
    pub version: Option<&'a [u8]>,
    pub default: bool,
}

/// Link-time providers after all regular objects. A single --as-needed
/// setting applies to this entire ordered list.
#[derive(Clone, Copy, Debug, Default)]
pub struct Dependencies<'a> {
    pub libraries: &'a [&'a Library<'a>],
    pub as_needed: bool,
    pub runpath: Option<&'a [u8]>,
}

#[derive(Clone, Copy, Debug)]
pub struct Import<'a> {
    pub row: usize,
    pub name: &'a [u8],
    pub kind: u8,
    /// The required (SONAME, version) pair. An earlier definition
    /// might still interpose when this library is loaded.
    pub required: Option<(&'a [u8], &'a [u8])>,
    /// Size of the definition selected at link time.
    pub size: u64,
}

#[derive(Debug)]
pub struct Library<'a> {
    needed: Vec<&'a [u8]>,
    imports: Vec<Import<'a>>,
    soname: &'a [u8],
    exports: Vec<Export<'a>>,
    storage: BTreeMap<usize, storage::Object>,
    versym: Option<&'a [u8]>,
    targets: BTreeMap<(usize, usize), u64>,
    preemptible: BTreeSet<usize>,
    pub local_got: BTreeMap<u64, u64>,
    sizes: BTreeMap<(usize, usize), Option<u64>>,
    pub relative_fields: usize,
    got: BTreeSet<(usize, usize)>,
    tls: bald_validate_tls::shared::Plan,
}

impl<'a> Library<'a> {
    /// Edges of the checked dependency graph, in DT_NEEDED order.
    /// Externally trusted providers are leaves.
    pub fn needed(&self) -> &[&'a [u8]] {
        &self.needed
    }

    pub fn imports(&self) -> &[Import<'a>] {
        &self.imports
    }

    pub fn tls(&self) -> &bald_validate_tls::shared::Plan {
        &self.tls
    }

    /// Metadata from an independently inspected, trusted provider DSO.
    /// The rows are original .dynsym indices, possibly sparse. No internal
    /// calls or preemption claims are inferred from the provider's exports.
    pub fn external(soname: &'a [u8], exports: Vec<Export<'a>>) -> Self {
        Self {
            needed: Vec::new(),
            imports: Vec::new(),
            soname,
            exports,
            storage: BTreeMap::new(),
            versym: None,
            targets: BTreeMap::new(),
            preemptible: BTreeSet::new(),
            relative_fields: 0,
            sizes: BTreeMap::new(),
            local_got: BTreeMap::new(),
            got: BTreeSet::new(),
            tls: Default::default(),
        }
    }

    /// Keep mapped storage evidence when the external provider bytes
    /// are available. An exports-only promise cannot justify a COPY.
    pub fn external_image(soname: &'a [u8], exports: Vec<Export<'a>>, image: &Elf<'a>) -> Self {
        let storage = exports.iter().filter_map(|e| Some((e.row, storage::mapped(image, e.symbol)?))).collect();
        let versym = image.sections.iter().find(|s| s.kind == elf::SHT_GNU_VERSYM).map(|s| s.data);
        Self { storage, versym, ..Self::external(soname, exports) }
    }

    /// The original version index including its hidden bit.
    pub fn version_index(&self, row: usize) -> Option<u16> {
        Some(half(self.versym?.as_chunks::<2>().0.get(row)?))
    }

    pub fn storage(&self, row: usize) -> Option<storage::Object> {
        self.storage.get(&row).copied()
    }

    pub fn soname(&self) -> &'a [u8] {
        self.soname
    }

    pub fn exports(&self) -> &[Export<'a>] {
        &self.exports
    }

    /// Unbiased call or data target, possibly the checked PLT stub.
    pub fn target(&self, file: usize, row: usize) -> Option<u64> {
        self.targets.get(&(file, row)).copied()
    }

    pub fn field(&self, file: usize, r: &bald_validate_elf::Rela) -> Option<u64> {
        if matches!(r.kind, fields::SIZE32 | fields::SIZE64) {
            // RELA writes Z+A at load time. Check the unbiased file seed is zero.
            return self
                .sizes
                .get(&(file, r.symbol))
                .map(|size| size.unwrap_or_else(|| 0u64.wrapping_sub_signed(r.addend)));
        }
        self.target(file, r.symbol)
    }

    pub fn through_got(&self, file: usize, symbol: usize) -> bool {
        self.got.contains(&(file, symbol))
    }

    /// The loader decides the provider for each of these calls or data accesses.
    pub fn preemptible(&self) -> impl ExactSizeIterator<Item = Export<'a>> + '_ {
        let first = 1 + self.imports.len() + usize::from(self.tls.calls_helper());
        self.preemptible.iter().map(move |&row| self.exports[row - first])
    }

    /// An unversioned reference sees only a default definition. Both
    /// versions remain reachable through an explicit version name.
    pub fn lookup(&self, name: &[u8], version: Option<&[u8]>) -> Option<Export<'a>> {
        self.exports
            .iter()
            .copied()
            .find(|e| e.symbol.name == name && version.map_or(e.default, |version| e.version == Some(version)))
    }
}

/// Generated sections covered by this check.
pub fn generated(name: &[u8]) -> bool {
    matches!(
        name,
        b".dynstr"
            | b".dynsym"
            | b".dynamic"
            | b".hash"
            | b".gnu.hash"
            | b".gnu.version"
            | b".gnu.version_d"
            | b".gnu.version_r"
            | b".plt"
            | b".plt.sec"
            | b".rela.plt"
            | b".got.plt"
            | b".got"
            | b".rela.dyn"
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

type Definitions<'a> = BTreeMap<(&'a [u8], u16), Symbol<'a>>;

fn definitions<'a>(
    objects: &[Elf<'a>],
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    script: &Script<'a>,
    version_symbols: bool,
    tls_base: Option<u64>,
    imports: &dependencies::Expected<'_>,
) -> Result<Definitions<'a>, ReadError> {
    let mut result = BTreeMap::new();
    let mut defaults = BTreeSet::new();
    let mut names = BTreeSet::new();
    for (file, object) in objects.iter().enumerate() {
        if object.kind != elf::ET_REL {
            return Err(Unsupported("expected direct ET_REL library input".into()));
        }
        for (row, &s) in object.symbols.iter().enumerate().filter(|(_, s)| s.bind != elf::STB_LOCAL) {
            if imports.references.contains_key(&(file, row)) || imports.internal.contains_key(&(file, row)) {
                continue;
            }
            if bald_validate_tls::shared::marker(&s)
                || bald_validate_tls::shared::helper(&s)
                    && object.relas.iter().any(|r| matches!(r.kind, elf::R_X86_64_TLSGD | elf::R_X86_64_TLSLD))
            {
                continue;
            }
            if s.section == 0
                || !matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK)
                || !matches!(s.kind, elf::STT_OBJECT | elf::STT_FUNC | elf::STT_NOTYPE | elf::STT_TLS)
                || s.name.is_empty()
                || imports.symbols.contains_key(s.name)
                || !names.insert(s.name)
            {
                return Err(Unsupported(format!(
                    "unsupported library definition {:?}",
                    String::from_utf8_lossy(s.name)
                )));
            }
            let input = object.sections.get(s.section).ok_or_else(|| Unsupported("special library symbol".into()))?;
            if input.flags & 2 == 0 || s.value.checked_add(s.size).is_none_or(|end| end > input.size) {
                return Err(Unsupported("library definition outside input contribution".into()));
            }
            if (s.kind == elf::STT_TLS) != (input.flags & u64::from(elf::SHF_TLS) != 0)
                || s.kind == elf::STT_TLS && s.value == input.size
            {
                return Err(Unsupported("TLS symbol outside library template".into()));
            }
            let (section, base) = location(file, s.section).ok_or("missing library contribution placement")?;
            if matches!(s.vis, elf::STV_HIDDEN | elf::STV_INTERNAL) {
                continue;
            }
            let Some((name, version)) = script.assign(s.name)? else { continue };
            let value = base.checked_add(s.value).ok_or("library symbol address overflow")?;
            // A TLS export is a module-relative byte offset, never an
            // ordinary unbiased virtual address or a fixed TP displacement.
            let value = if s.kind == elf::STT_TLS {
                value.checked_sub(tls_base.ok_or("missing TLS module")?).ok_or("TLS offset underflow")?
            } else {
                value
            };
            let symbol = Symbol { name, section, value, ..s };
            if (version & elf::VERSYM_HIDDEN == 0 && !defaults.insert(name))
                || result.insert((name, version), symbol).is_some()
            {
                return Err(Unsupported("ambiguous library export".into()));
            }
        }
    }
    if version_symbols {
        for (i, &name) in script.nodes().iter().enumerate() {
            if !defaults.insert(name) {
                return Err(Unsupported("version node shadows default export".into()));
            }
            let symbol = Symbol {
                name,
                section: usize::from(elf::SHN_ABS),
                value: 0,
                size: 0,
                bind: elf::STB_GLOBAL,
                kind: elf::STT_OBJECT,
                vis: elf::STV_DEFAULT,
            };
            result.insert((name, i as u16 + 2), symbol);
        }
    }
    Ok(result)
}

/// Check a shared library's public contract. `location(file, input_section)`
/// gives the corresponding output section index and unbiased contribution
/// address previously established by the ordinary placement checker.
pub fn check<'a>(
    objects: &[Elf<'_>],
    image: &Elf<'a>,
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    request: Request<'_>,
) -> Result<Library<'a>, ReadError> {
    check_with_binding(objects, image, location, request, Binding::Preemptible)
}

pub fn check_with_binding<'a>(
    objects: &[Elf<'_>],
    image: &Elf<'a>,
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    request: Request<'_>,
    binding: Binding,
) -> Result<Library<'a>, ReadError> {
    check_with_dependencies(objects, image, location, request, binding, Dependencies::default())
}

pub fn check_with_dependencies<'a>(
    objects: &[Elf<'_>],
    image: &Elf<'a>,
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    request: Request<'_>,
    binding: Binding,
    dependencies: Dependencies<'_>,
) -> Result<Library<'a>, ReadError> {
    check_with_debug_imports(objects, image, location, request, binding, dependencies, BTreeSet::new())
}

/// Also check the undefined names independently recovered from retained
/// debug fields after regular definitions have been resolved.
pub fn check_with_debug_imports<'a, 'i>(
    objects: &[Elf<'i>],
    image: &Elf<'a>,
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    request: Request<'_>,
    binding: Binding,
    dependencies: Dependencies<'_>,
    debug_imports: BTreeSet<&'i [u8]>,
) -> Result<Library<'a>, ReadError> {
    let mut demands = dependencies::derive(objects, &location, request.soname, dependencies, debug_imports)?;
    let script = Script::for_output(request.version_script, request.version_symbols)?;
    let tls_base = image.segments.iter().find(|p| p.kind == elf::PT_TLS).map(|p| p.vaddr);
    let mut expected = definitions(objects, &location, &script, request.version_symbols, tls_base, &demands)?;
    let got = |kind| fields::slot_offset(kind) || bald_validate_got::is_got(kind);
    let got_input = objects.iter().enumerate().any(|(file, o)| {
        o.relas.iter().any(|r| {
            (r.kind == elf::R_X86_64_DTPOFF64 || got(r.kind) || fields::got_offset(r.kind))
                && location(file, r.section).is_some()
        })
    });
    // An absolute local pointer must have one loader rebase. The field
    // checker independently proves its pre-bias word against the definition.
    let mut rebases = bald_validate_pie::Rebases::new(bald_validate_pie::Mode::Rela);
    let mut relative_fields = 0;
    for (file, object) in objects.iter().enumerate() {
        for r in object.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            if let Some((_, base)) = location(file, r.section) {
                rebases.insert(&object.sections[r.section], base, r, image)?;
                relative_fields += 1;
            }
        }
    }
    let tables = tables::read(image, request, &script, binding, got_input, rebases, &demands)?;
    let mut exports = Vec::new();
    let mut names = BTreeSet::from([tables.soname]);
    names.extend(tables.nodes.iter().copied());
    names.extend(tables.needed.iter().copied());
    names.extend(tables.runpath);
    let mut imports = Vec::new();
    let helper = tables.tls.as_ref().is_some_and(|s| s.calls_helper());
    let first = 1 + usize::from(helper) + demands.symbols.len();
    let mut unique = BTreeSet::new();
    for (row, record) in tables.symbols.as_chunks::<24>().0.iter().enumerate().skip(1) {
        let name = bald_validate_elf::dynamic::string(tables.strings, word(record))?;
        let version = tables.versions.index(row)?;
        let index = version & elf::VERSYM_VERSION;
        let default = version & elf::VERSYM_HIDDEN == 0;
        if !unique.insert((name, index)) {
            return Err(format!("ambiguous dynamic definition at row {row}").into());
        }
        if row < first {
            if !helper {
                let import = demands.check_import(row, name, record, &tables)?;
                if let Some((_, version)) = import.required {
                    names.insert(version);
                }
                imports.push(import);
            } else if name != b"__tls_get_addr"
                || version != elf::VER_NDX_GLOBAL
                || record[4] != 16
                || record[5..] != [0; 19]
            {
                return Err("invalid dynamic TLS helper import".into());
            }
            names.insert(name);
            continue;
        }
        let Some(symbol) = expected.remove(&(name, version)) else {
            return Err(format!("unexpected dynamic symbol or version at row {row}").into());
        };
        if record[4] != (symbol.bind << 4) | symbol.kind
            || record[5] != symbol.vis
            || usize::from(half(&record[6..])) != symbol.section
            || long(&record[8..]) != symbol.value
            || long(&record[16..]) != symbol.size
        {
            return Err(format!("wrong dynamic symbol metadata at row {row}").into());
        }
        names.insert(name);
        let version = match index {
            elf::VER_NDX_LOCAL => return Err("local dynamic export".into()),
            elf::VER_NDX_GLOBAL => None,
            _ => Some(*tables.nodes.get(usize::from(index) - 2).ok_or("unknown symbol version")?),
        };
        exports.push(Export { row, symbol: Symbol { name, ..symbol }, version, default });
    }
    if tables.symbols.len() / 24 < first {
        return Err("missing dynamic import".into());
    }
    if let Some(((name, _), _)) = expected.first_key_value() {
        return Err(format!("missing dynamic export {:?}", String::from_utf8_lossy(name)).into());
    }
    // String table suffix sharing and repeated names are legal. Every
    // complete nonempty string must still have a source in the contract.
    if tables.strings.split(|&b| b == 0).any(|s| !s.is_empty() && !names.contains(s)) {
        return Err("unexplained dynamic string".into());
    }
    if let Some(bytes) = tables.sysv {
        hash::check_sysv(bytes, exports.len() + first, |row| {
            if row >= first {
                exports[row - first].symbol.name
            } else if helper {
                b"__tls_get_addr"
            } else {
                imports[row - 1].name
            }
        })?;
    }
    if let Some(bytes) = tables.gnu {
        hash::check_gnu(bytes, first..exports.len() + first, |row| exports[row - first].symbol.name)?;
    }
    let mut library = Library::external_image(tables.soname, exports, image);
    library.imports = imports;
    library.relative_fields = relative_fields + tables.local.len();
    let mut writes = BTreeMap::new();
    library.local_got = tables.local;
    library.needed = tables.needed;
    demands.bind(&tables.slots, &mut library)?;
    if let Some(tls) = tables.tls {
        library.tls = tls.bind(
            objects,
            tls_base,
            |file, section| location(file, section).map(|(_, addr)| addr),
            |name| {
                library
                    .lookup(name, None)
                    .filter(|e| e.version.is_none() && e.symbol.kind == elf::STT_TLS)
                    .map(|e| e.row)
            },
        )?;
    }
    for (file, object) in objects.iter().enumerate() {
        for r in &object.relas {
            if location(file, r.section).is_none() || library.tls.target(file, r).is_some() {
                continue;
            }
            if !got(r.kind)
                && !fields::got_offset(r.kind)
                && !matches!(r.kind, 1 | 2 | 4 | 13 | 15 | 17 | 24 | fields::SIZE32 | fields::SIZE64)
            {
                return Err(Unsupported("unsupported shared field".into()));
            }
            let s = object.symbols.get(r.symbol).ok_or("missing shared relocation symbol")?;
            if fields::uses_anchor(r.kind) {
                if !bald_validate_tls::shared::marker(s) || s.name != b"_GLOBAL_OFFSET_TABLE_" {
                    return Err(Unsupported("shared GOTPC without marker".into()));
                }
                let base = image.sections.iter().find(|s| s.name == b".got.plt").ok_or("missing shared GOT header")?;
                library.targets.insert((file, r.symbol), base.addr);
                continue;
            }
            let import = demands.references.get(&(file, r.symbol));
            let (owner, row) = demands.internal.get(&(file, r.symbol)).copied().unwrap_or((file, r.symbol));
            let s = &objects[owner].symbols[row];
            let local = s.bind == elf::STB_LOCAL
                || s.vis != elf::STV_DEFAULT
                || binding == Binding::Symbolic
                || binding == Binding::SymbolicFunctions && s.kind == elf::STT_FUNC;
            if matches!(r.kind, fields::SIZE32 | fields::SIZE64) {
                let dynamic = if let Some(name) = import {
                    Some(library.imports.iter().find(|i| i.name == *name).ok_or("missing SIZE import")?.row)
                } else if !local {
                    library.lookup(s.name, None).map(|export| export.row)
                } else {
                    None
                };
                if let Some(index) = dynamic {
                    let source = &object.sections[r.section];
                    if source.flags & 7 != 3 || source.kind != elf::SHT_PROGBITS {
                        return Err(Unsupported("dynamic SIZE outside writable data".into()));
                    }
                    let (_, base) = location(file, r.section).ok_or("missing SIZE field location")?;
                    bald_validate_pie::writes::import(&mut writes, source, s, base, r, index)?;
                    library.sizes.insert((file, r.symbol), None);
                } else {
                    if location(owner, s.section).is_none() || !matches!(s.kind, 0..=2 | 6) {
                        return Err(Unsupported("unplaced shared SIZE".into()));
                    }
                    library.sizes.insert((file, r.symbol), Some(s.size));
                }
                continue;
            }
            if import.is_some() {
                continue;
            }
            if r.kind == elf::R_X86_64_DTPOFF64 {
                if !local
                    || s.kind != elf::STT_TLS
                    || objects[owner]
                        .sections
                        .get(s.section)
                        .is_none_or(|t| !bald_validate_tls::is_tls(t) || s.value >= t.size)
                {
                    return Err(Unsupported("nonlocal shared DTPOFF64".into()));
                }
                let (_, base) = location(owner, s.section).ok_or("unplaced TLS target")?;
                let offset = base
                    .checked_sub(tls_base.ok_or("missing TLS module")?)
                    .and_then(|v| v.checked_add(s.value))
                    .ok_or("invalid module offset")?;
                library.targets.insert((file, r.symbol), offset);
                continue;
            }
            // A local mergeable reference is resolved per field by
            // the caller's independent pool checker, never via a GOT.
            if s.bind == 0
                && !got(r.kind)
                && objects[owner].sections.get(s.section).is_some_and(|sec| sec.flags & 0x12 == 0x12)
            {
                continue;
            }
            let (_, base) =
                location(owner, s.section).ok_or_else(|| Unsupported("nonlocal shared relocation".into()))?;
            if objects[owner]
                .sections
                .get(s.section)
                .is_none_or(|t| s.value > t.size || t.flags & u64::from(elf::SHF_TLS) != 0)
                || s.kind == elf::STT_TLS
            {
                return Err(Unsupported("special shared reference".into()));
            }
            let name = if let Some(at) = s.name.iter().position(|&c| c == b'@') {
                if !s.name[at..].starts_with(b"@@") {
                    return Err(Unsupported("reference to nondefault alias".into()));
                }
                &s.name[..at]
            } else {
                s.name
            };
            let target = if !local && let Some(export) = library.lookup(name, None) {
                // A script-versioned default is reached via the same
                // verified .dynsym row, including its checked version.
                let slot = tables.slots.get(export.row - 1).ok_or("missing preemptible dispatch")?;
                library.preemptible.insert(export.row);
                if matches!(r.kind, 4 | 31) && s.kind == elf::STT_FUNC {
                    slot.plt.ok_or("missing preemptible PLT entry")?
                } else if got(r.kind)
                    && (r.addend == -4 || fields::slot_offset(r.kind))
                    && matches!(s.kind, elf::STT_OBJECT | elf::STT_FUNC)
                {
                    library.got.insert((file, r.symbol));
                    slot.got.ok_or("missing preemptible GOT entry")?
                } else {
                    return Err(Unsupported("unsupported preemptible DSO reference".into()));
                }
            } else {
                base.checked_add(s.value).ok_or("shared target overflow")?
            };
            if library.targets.insert((file, r.symbol), target).is_some_and(|old| old != target) {
                return Err(Unsupported("shared reference needs distinct GOT and PLT targets".into()));
            }
        }
    }
    if writes.len() != tables.sizes.len() {
        return Err("unmatched dynamic SIZE relocations".into());
    }
    library.relative_fields += writes.len();
    bald_validate_dispatch::pointers(tables.sizes, writes, 0, false)?;
    if tables.slots.iter().map(|s| usize::from(s.plt.is_some()) + usize::from(s.got.is_some())).sum::<usize>()
        != library.preemptible.len() + demands.dispatch.len()
    {
        return Err("unexpected shared dispatch entry".into());
    }
    Ok(library)
}
