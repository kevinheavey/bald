//! The dynamic definitions published by a hosted executable or library. This profile
//! derives export roots from the invocation and resolved inputs before collection.
#![forbid(unsafe_code)]
pub mod anonymous;
use bald_validate_dynsym::{HashStyle, Library, script::Script};
use bald_validate_elf::{Elf, ReadError, Symbol, dynamic, hash};
use bald_validate_invocation::{Driver, Invocation};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

struct Definition<'a> {
    file: usize,
    symbol: Symbol<'a>,
    entry: Option<(u64, u64)>,
    explicit: bool,
    location: Option<(usize, u64)>,
    clashes: Vec<usize>,
}

#[derive(Default)]
pub struct Exports<'a> {
    definitions: BTreeMap<&'a [u8], Definition<'a>>,
    assigned: BTreeMap<(&'a [u8], u16), &'a [u8]>,
    soname: Option<&'a [u8]>,
    script: Script<'a>,
    markers: BTreeMap<&'a [u8], u16>,
    export_all: bool,
    lld: bool,
    limits: BTreeSet<&'static [u8]>,
    pub plugin: bool,
    // The version script binds these winning TLS definitions to this module.
    local_tls: BTreeMap<&'a [u8], (usize, Symbol<'a>)>,
}

impl<'a> Exports<'a> {
    /// Start with the independently resolved regular definitions. A name
    /// requested by the driver but absent from the link creates no symbol.
    pub fn derive<'b>(
        cmd: Option<&'a Invocation>,
        plugin: Option<[&[u8]; 2]>,
        objects: &[Elf<'_>],
        definitions: impl Iterator<Item = (usize, Symbol<'a>)>,
        libraries: impl Iterator<Item = &'b Library<'b>>,
    ) -> Result<Self, ReadError> {
        let soname = cmd.and_then(|c| c.soname.as_deref().map(str::as_bytes));
        let export_all = cmd.is_some_and(Invocation::export_dynamic);
        let explicit: BTreeSet<_> = cmd
            .into_iter()
            .flat_map(|c| &c.unchecked)
            .filter_map(|s| s.strip_prefix("--export-dynamic-symbol=").map(str::as_bytes))
            .collect();
        let mut providers = BTreeMap::<_, Vec<_>>::new();
        let mut shared_objects = BTreeMap::new();
        for (i, library) in libraries.enumerate() {
            // A retained DSO's import also causes a matching executable
            // definition to be exported, even for an indirect supplier.
            for import in library.imports() {
                providers.entry(import.name).or_default().push(i);
            }
            for e in library.exports() {
                if e.default {
                    providers.entry(e.symbol.name).or_default().push(i);
                    if (e.symbol.kind, e.symbol.vis) == (elf::STT_OBJECT, elf::STV_DEFAULT) {
                        shared_objects.insert(e.symbol.name, (e.symbol.bind, e.symbol.size));
                    }
                }
            }
        }
        let lld = cmd.is_some_and(|c| c.driver == Driver::Lld);
        let script = match cmd.filter(|_| soname.is_some()).and_then(|c| c.version_script.as_ref()) {
            Some((_, source)) => Script::for_output(Some(source), !lld)?,
            None => Script::default(),
        };
        let mut exports = Self { soname, script, export_all, lld, plugin: plugin.is_some(), ..Self::default() };
        if export_all && cmd.is_some_and(|c| c.driver == Driver::Gnu) {
            exports.limits.extend([b"_edata".as_slice(), b"__bss_start", b"_end"]);
        }
        for (file, symbol) in definitions {
            let name = symbol.name;
            if plugin.is_some_and(|names| !names.contains(&name)) {
                continue;
            }
            exports.limits.remove(name);
            let explicit = export_all || exports.shared() || explicit.contains(name);
            if symbol.vis == elf::STV_HIDDEN || !explicit && !providers.contains_key(name) {
                continue;
            }
            // A selected regular definition can preempt a DSO's default
            // definition. Require one compatible provider, and only a strong
            // regular definition for a strong provider. The executable owns
            // the storage and publishes an unversioned symbol. A GNU unique
            // object (GCC's C++ static members, which libstdc++.so also
            // defines) is strong, and keeps its binding in the export.
            let strong = matches!(symbol.bind, elf::STB_GLOBAL | elf::STB_GNU_UNIQUE);
            let shadows_object = !explicit
                && symbol.kind == elf::STT_OBJECT
                && providers[name].len() == 1
                && shared_objects.get(name).is_some_and(|&(bind, size)| {
                    size == symbol.size && (bind == elf::STB_WEAK || bind == elf::STB_GLOBAL && strong)
                });
            // CRT data labels such as __data_start are zero-sized STT_NOTYPE.
            // Require a real section contribution, never a guessed COMMON or ABS address.
            if (export_all || shadows_object)
                && !objects[file].sections.get(symbol.section).is_some_and(|s| s.flags & u64::from(elf::SHF_ALLOC) != 0)
            {
                return Err(ReadError::Unsupported(format!("export storage {:?}", String::from_utf8_lossy(name))));
            }
            // Bindings has proved that this is the winning grouped definition.
            // Keep GNU_UNIQUE in the output check, including its distinction from GLOBAL.
            let unique_object = (export_all || shadows_object)
                && !exports.shared()
                && (symbol.bind, symbol.kind) == (elf::STB_GNU_UNIQUE, elf::STT_OBJECT);
            if !(symbol.kind == elf::STT_FUNC
                || export_all && matches!(symbol.kind, elf::STT_NOTYPE | elf::STT_OBJECT | elf::STT_TLS)
                || shadows_object
                || exports.shared() && matches!(symbol.kind, elf::STT_OBJECT | elf::STT_GNU_IFUNC | elf::STT_TLS))
                || !unique_object && !matches!(symbol.bind, elf::STB_GLOBAL | elf::STB_WEAK)
                || symbol.vis != elf::STV_DEFAULT
                // A script-local zero-sized data label never reaches the loader.
                // It still needs an ordinary placement and symbol check.
                || symbol.size == 0
                    && !(export_all && symbol.kind == elf::STT_NOTYPE)
                    && !(symbol.kind == elf::STT_OBJECT && soname.is_some() && exports.script.assign(name)?.is_none())
            {
                return Err(ReadError::Unsupported(format!("executable export {:?}", String::from_utf8_lossy(name))));
            }
            exports.definitions.insert(
                name,
                Definition {
                    file,
                    symbol,
                    entry: None,
                    location: None,
                    explicit,
                    clashes: providers.remove(name).unwrap_or_default(),
                },
            );
        }
        if exports.shared() {
            for object in objects {
                if object.sections.iter().any(|s| s.kind == elf::SHT_PREINIT_ARRAY) {
                    return Err(ReadError::Unsupported("preinitializers in hosted shared object".into()));
                }
            }
        }
        Ok(exports)
    }

    /// GNU publishes one absolute object for each named version definition.
    pub fn versioned(mut self, mut localize: impl FnMut(&'a [u8])) -> Result<Self, ReadError> {
        if self.soname.is_none() {
            return Err(ReadError::Unsupported("hosted version script requires a SONAME".into()));
        }
        if !self.lld {
            for (i, &name) in self.script.nodes().iter().enumerate() {
                self.markers.insert(name, i as u16 + 2);
            }
        }
        // Two versions may share the same ELF name and hash. A version
        // index identifies the requested body, and the hidden bit decides
        // whether a newly linked unqualified caller can select it.
        let mut defaults = BTreeSet::new();
        let mut versions = BTreeSet::new();
        for (raw, definition) in std::mem::take(&mut self.definitions) {
            let Some((name, version)) = self.script.assign(raw)? else {
                if definition.symbol.kind == elf::STT_TLS {
                    self.local_tls.insert(raw, (definition.file, definition.symbol));
                }
                localize(raw);
                continue;
            };
            if self.markers.contains_key(name)
                || !versions.insert((name, version & elf::VERSYM_VERSION))
                || version & elf::VERSYM_HIDDEN == 0 && !defaults.insert(name)
            {
                return Err(ReadError::Unsupported("ambiguous versioned shared export".into()));
            }
            self.assigned.insert((name, version), raw);
            self.definitions.insert(raw, definition);
        }
        Ok(self)
    }

    pub fn local_tls(&self) -> &BTreeMap<&'a [u8], (usize, Symbol<'a>)> {
        &self.local_tls
    }

    pub fn version_count(&self) -> usize {
        self.script.nodes().len()
    }

    /// An anonymous plugin has no SONAME. Neither DSO requests DT_DEBUG
    /// or DF_1_PIE. All other loader checks are shared with executables.
    pub fn tags<'b>(
        &self,
        image: &Elf<'_>,
        view: &mut dynamic::Tables<'b>,
        names: &mut BTreeSet<&'b [u8]>,
        now: bool,
        static_tls: bool,
        legacy: bool,
    ) -> Result<(), ReadError> {
        let mode = if now { elf::DF_BIND_NOW } else { 0 } | if static_tls { elf::DF_STATIC_TLS } else { 0 };
        // GNU ld uses the standalone tag unless static TLS requires DT_FLAGS.
        if legacy && now && !static_tls {
            view.tags.require(elf::DT_BIND_NOW, 0)?;
        } else if mode != 0 {
            view.tags.require(elf::DT_FLAGS, u64::from(mode))?;
        }
        names.extend(self.script.verify_nodes(view, self.soname.unwrap_or_default())?);
        let mut flags = if now { elf::DF_1_NOW } else { 0 };
        if let Some(expected) = self.soname {
            let at = view.tags.take(elf::DT_SONAME).ok_or("missing shared SONAME")?;
            let actual = dynamic::string(view.strings.data, at)?;
            if expected.is_empty() || actual != expected {
                return Err("wrong shared SONAME".into());
            }
            names.insert(actual);
        } else if !self.plugin {
            view.tags.require(elf::DT_DEBUG, 0)?;
            if image.kind == elf::ET_DYN {
                flags |= elf::DF_1_PIE;
            }
        }
        if flags != 0 {
            view.tags.require(elf::DT_FLAGS_1, u64::from(flags))?;
        }
        Ok(())
    }

    pub fn shared(&self) -> bool {
        self.soname.is_some() || self.plugin
    }

    pub fn roots(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.definitions.values().map(|f| (f.file, f.symbol.section))
    }

    pub fn len_rows(&self) -> usize {
        self.definitions.len() + self.markers.len() + self.limits.len()
    }

    /// Check the exact storage of implicitly exported objects and of all
    /// -E exports, including labels that can fit either adjacent section.
    /// Use the independently placed contribution to select the section.
    pub fn locate<E>(&mut self, place: impl Fn(Symbol<'a>, usize) -> Result<(usize, u64), E>) -> Result<(), E> {
        for f in self.definitions.values_mut() {
            if self.export_all || !f.explicit && f.symbol.kind == elf::STT_OBJECT {
                f.location = Some(place(f.symbol, f.file)?);
            }
        }
        Ok(())
    }

    pub fn check_scope(&self, needed: &[usize]) -> Result<(), ReadError> {
        // A possibly dropped provider cannot justify an extra GC root.
        if self.definitions.values().any(|f| !f.explicit && !f.clashes.iter().any(|i| needed.contains(i))) {
            return Err(ReadError::Unsupported("export overlaps only an omitted provider".into()));
        }
        Ok(())
    }

    /// A shared function can keep a stable dynamic address. The caller has
    /// checked the entire former slot and the jump to the new body.
    pub fn forward<'b>(&mut self, entries: impl Iterator<Item = (u64, u64, &'b [u8])>) -> Result<(), ReadError> {
        if self.soname.is_none() {
            return Ok(());
        }
        for (entry, body, name) in entries {
            let f = self.definitions.get_mut(name).ok_or("missing forwarded export")?;
            if (f.symbol.bind, f.symbol.kind) != (elf::STB_GLOBAL, elf::STT_FUNC)
                || f.entry.replace((entry, body)).is_some()
            {
                return Err("invalid forwarded export".into());
            }
        }
        Ok(())
    }

    pub fn consume(
        &mut self,
        image: &Elf<'_>,
        address: &impl Fn(usize, usize) -> Option<u64>,
        name: &[u8],
        record: &[u8; 24],
        version: u16,
    ) -> Result<(), ReadError> {
        if self.limits.remove(name) {
            return check_limit(image, name, record, version);
        }
        if let Some(index) = self.markers.remove(name) {
            if version != index
                || record[4] != (elf::STB_GLOBAL << 4 | elf::STT_OBJECT)
                || record[5] != elf::STV_DEFAULT
                || record[6..8] != elf::SHN_ABS.to_le_bytes()
                || record[8..] != [0; 16]
            {
                return Err("wrong GNU version symbol".into());
            }
            return Ok(());
        }
        let raw = if self.script.nodes().is_empty() {
            if version != elf::VER_NDX_GLOBAL || name.contains(&b'@') {
                return Err("wrong executable export version".into());
            }
            name
        } else {
            *self
                .assigned
                .get(&(name, version))
                .ok_or_else(|| format!("wrong shared export version {:?}", String::from_utf8_lossy(name)))?
        };
        let f = self.definitions.remove(raw).ok_or("unexpected executable export")?;
        let symbol = f.symbol;
        let value = f
            .location
            .map(|(_, value)| value)
            .or_else(|| address(f.file, symbol.section).and_then(|base| base.checked_add(symbol.value)))
            .ok_or("missing executable export section")?;
        let output = usize::from(u16::from_le_bytes(record[6..8].try_into().unwrap()));
        let section = image.sections.get(output).ok_or("bad executable export section")?;
        let (value, size) = if let Some((entry, body)) = f.entry {
            if value != body || section.name != b".text" {
                return Err("wrong shared export body".into());
            }
            // This profile has independently decoded an x86-64 E9 rel32
            // at the old entry. Only the ordinary symbol spans the body.
            (entry, if bald_validate_elf::properties::ibt(image)? { 9 } else { 5 })
        } else {
            (value, symbol.size)
        };
        let encoded = if symbol.kind == elf::STT_TLS {
            image
                .segments
                .iter()
                .find(|p| p.kind == elf::PT_TLS)
                .filter(|_| section.flags & u64::from(elf::SHF_TLS) != 0)
                .and_then(|p| value.checked_sub(p.vaddr))
                .ok_or("shared TLS export outside module")?
        } else {
            value
        };
        if f.location.is_some_and(|(expected, _)| expected != output)
            || record[4] != ((symbol.bind << 4) | symbol.kind)
            || record[5] != symbol.vis
            || matches!(symbol.kind, elf::STT_FUNC | elf::STT_GNU_IFUNC) && section.flags & 6 != 6
            || symbol.kind == elf::STT_OBJECT
                && if self.plugin && name.starts_with(b"rust_metadata_") {
                    section.name != b".rustc"
                } else {
                    bald_validate_elf::storage::mapped_export(image, Symbol { section: output, value, ..symbol })
                        .is_none()
                }
            || value < section.addr
            || value.checked_add(size).is_none_or(|end| end > section.addr.saturating_add(section.size))
            || record[8..16] != encoded.to_le_bytes()
            || record[16..] != size.to_le_bytes()
        {
            let kind = if self.shared() { "shared" } else { "executable" };
            return Err(format!("wrong {kind} export {:?}", String::from_utf8_lossy(name)).into());
        }
        Ok(())
    }
}

/// GNU mode exports the limits of ordinary initialized and zero-filled data.
/// Compute them without using either symbol table as a source of addresses.
fn check_limit(image: &Elf<'_>, name: &[u8], record: &[u8; 24], version: u16) -> Result<(), ReadError> {
    let (section, kind) = if name == b"_edata" {
        (b".data".as_slice(), elf::SHT_PROGBITS)
    } else {
        (b".bss".as_slice(), elf::SHT_NOBITS)
    };
    let (index, s) = image
        .sections
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == section && s.kind == kind && s.flags == 3 && s.size != 0)
        .ok_or_else(|| ReadError::Unsupported("GNU export requires ordinary data and BSS".into()))?;
    let value =
        if name == b"__bss_start" { s.addr } else { s.addr.checked_add(s.size).ok_or("data limit overflow")? };
    let mut expected = [0; 24];
    expected[..4].copy_from_slice(&record[..4]);
    expected[4] = elf::STB_GLOBAL << 4;
    expected[6..8].copy_from_slice(&u16::try_from(index).map_err(|_| "data limit section index")?.to_le_bytes());
    expected[8..16].copy_from_slice(&value.to_le_bytes());
    if version != elf::VER_NDX_GLOBAL || *record != expected {
        return Err("wrong GNU data limit export".into());
    }
    if !image.symbols.is_empty() {
        let mut symbols = image.symbols.iter().filter(|s| s.name == name && s.bind != 0);
        if !symbols
            .next()
            .is_some_and(|s| (s.bind, s.kind, s.vis, s.section, s.value, s.size) == (1, 0, 0, index, value, 0))
            || symbols.next().is_some()
        {
            return Err("wrong GNU data limit symbol".into());
        }
    }
    Ok(())
}

/// Each row records a verified name and whether the name belongs in
/// the GNU hashed suffix, including canonical PLT addresses and copies.
pub fn hashes(view: &dynamic::Tables<'_>, expected: HashStyle, rows: &[(&[u8], bool)]) -> Result<(), ReadError> {
    if view.sysv.is_some() != (expected != HashStyle::Gnu) || view.gnu.is_some() != (expected != HashStyle::Sysv) {
        return Err("wrong client hash style".into());
    }
    if let Some(table) = view.sysv {
        hash::check_sysv(table.data, rows.len() + 1, |row| rows[row - 1].0)?;
    }
    if let Some(table) = view.gnu {
        if let Some(index) = rows.iter().position(|row| row.1) {
            if rows[index..].iter().any(|row| !row.1) {
                return Err("wrong hashed client rows".into());
            }
            hash::check_gnu(table.data, index + 1..rows.len() + 1, |row| rows[row - 1].0)?;
            return Ok(());
        }
        let data = table.data;
        let word = |i: usize| u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
        // No exported symbols. GNU ld points at row one, Bald at the end.
        if data.len() != 28
            || word(0) != 1
            || !matches!(word(4) as usize,n if n==1||n==rows.len()+1)
            || word(8) != 1
            || word(12) >= 32
            || data[16..] != [0; 12]
        {
            return Err("wrong client GNU hash".into());
        }
    }
    Ok(())
}

/// Packed glibc links require an ABI version even though no imported
/// symbol refers to it. Require the exact version marker in the frozen
/// provider, not a string found in the candidate executable.
pub fn relr_requirement<'a>(
    library: impl Fn(usize) -> &'a Library<'a>,
    needed: &[usize],
) -> Result<Option<(usize, &'static [u8])>, ReadError> {
    const ABI: &[u8] = b"GLIBC_ABI_DT_RELR";
    let Some(&index) = needed.iter().find(|&&i| library(i).soname() == b"libc.so.6") else {
        return Ok(None);
    };
    let marker = library(index).lookup(ABI, Some(ABI));
    if !marker.is_some_and(|e| {
        let s = e.symbol;
        e.default
            && (s.bind, s.kind, s.vis, s.section, s.value, s.size)
                == (elf::STB_GLOBAL, elf::STT_OBJECT, elf::STV_DEFAULT, usize::from(elf::SHN_ABS), 0, 0)
    }) {
        return Err(ReadError::Unsupported("libc without a GLIBC_ABI_DT_RELR provider marker".into()));
    }
    Ok(Some((index, ABI)))
}

pub fn interpreter(image: &Elf<'_>, view: &dynamic::Tables<'_>, expected: Option<&[u8]>) -> Result<(), ReadError> {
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
