//! Conservative conflict sets for archive selection. These include even
//! non-default and weak definitions. Use the full provider reader to
//! establish that a particular reference can actually be satisfied.
use bald_validate_elf::{Elf, ReadError};
use object::{LittleEndian as Le, SymbolIndex, elf, read::elf::FileHeader};
use std::collections::{BTreeMap, BTreeSet};

type Requirement<'a> = (&'a [u8], &'a [u8]);

/// Versioned providers in argument order. An unproved provider cannot
/// discharge a reference in the archive-selection proof.
pub struct Providers<'a>(Vec<(usize, bald_validate_dynsym::Library<'a>)>);

impl<'a> Providers<'a> {
    pub fn read(files: &[(usize, &'a [u8])]) -> Self {
        Self(files.iter().filter_map(|(i, data)| crate::read(data).ok().map(|p| (*i, p))).collect())
    }

    pub fn available(&self, uses: &BTreeSet<Option<Requirement<'_>>>, name: &[u8], first: usize, pos: usize) -> bool {
        uses.iter().all(|need| {
            need.is_some_and(|(owner, version)| {
                self.0.iter().any(|(index, lib)| {
                    (pos < first || *index < pos) && lib.soname() == owner && lib.lookup(name, Some(version)).is_some()
                })
            })
        })
    }
}

#[derive(Default)]
pub struct Names<'a> {
    strong: BTreeMap<usize, Vec<&'a [u8]>>,
    first: BTreeMap<&'a [u8], usize>,
    loaded: BTreeMap<usize, usize>,
    pulls: BTreeSet<&'a [u8]>,
    pub independent: BTreeSet<usize>,
    pub defined: BTreeSet<&'a [u8]>,
    /// Definitions that may satisfy unversioned references. A hidden
    /// version (name@VER) is only a candidate for explicit version demands.
    pub unqualified: BTreeSet<&'a [u8]>,
    pub requirements: BTreeMap<&'a [u8], BTreeSet<Option<Requirement<'a>>>>,
}

impl<'a> Names<'a> {
    /// A direct foo@@V may serve a plain call if no archive member,
    /// ordinary definition or DSO can supply or demand a competing row.
    pub fn shared_aliases(
        &self,
        defs: impl Iterator<Item = (usize, &'a [u8], bool)> + Clone,
        plain: impl Iterator<Item = &'a [u8]>,
        selected: &[usize],
    ) -> Result<(), &'static str> {
        if !defs.clone().any(|(_, n, _)| n.contains(&b'@')) {
            return Ok(());
        }
        let chosen: BTreeSet<_> = selected.iter().copied().collect();
        let plain: BTreeSet<_> = plain.collect();
        let mut defaults = BTreeMap::new();
        let mut definitions = BTreeSet::new();
        for (_, name, direct) in defs.clone() {
            definitions.insert(name);
            if let Some(at) = name.windows(2).position(|s| s == b"@@") {
                defaults.entry(&name[..at]).and_modify(|v| *v = false).or_insert(direct);
            }
        }
        for (i, name, _) in defs {
            let Some(at) = name.iter().position(|&b| b == b'@') else { continue };
            let base = &name[..at];
            let active = chosen.contains(&i) || name[at + 1..].contains(&b'@') || at + 1 == name.len();
            let ambiguous = plain.contains(base) && (definitions.contains(base) || defaults.get(base) != Some(&true));
            if self.requirements.contains_key(base) || active && (self.defined.contains(base) || ambiguous) {
                return Err("versioned export participates in symbol selection");
            }
        }
        Ok(())
    }

    /// A default-visible global function can satisfy an ordinary strong
    /// demand. Demand order and competing definitions are checked by the
    /// caller. An incomplete provider proof cannot discharge any demand.
    pub fn functions(&self, data: &'a [u8], entry: &[u8], versioned: bool) -> BTreeSet<&'a [u8]> {
        let mut supplied = BTreeSet::new();
        let Ok(provider) = crate::read(data) else { return supplied };
        for e in provider.exports() {
            let s = e.symbol;
            if e.default
                && (versioned || e.version.is_none())
                && (s.kind, s.bind, s.vis) == (elf::STT_FUNC, elf::STB_GLOBAL, elf::STV_DEFAULT)
                && s.name != entry
                && !self.requirements.contains_key(s.name)
            {
                supplied.insert(s.name);
            }
        }
        supplied
    }

    /// At DSO read time an LLD strong plain function reference can
    /// extract a preceding lazy member, even for an as-needed DSO.
    /// Restrict to names for which no DSO has a competing definition.
    pub fn pulls(&mut self, pos: usize, loaded: usize) -> impl Iterator<Item = &'a [u8]> + '_ {
        if let Some(count) = self.loaded.get_mut(&pos) {
            *count = loaded;
        }
        self.strong.get(&pos).into_iter().flatten().copied().filter(|n| self.may_pull(n))
    }

    /// Sorting later placement batches cannot move an earlier pull.
    pub fn before(&self) -> usize {
        self.loaded.first_key_value().map_or(0, |(_, &count)| count)
    }

    /// The regular member at this selection ordinal was already loaded
    /// before any DSO could satisfy or demand this exact plain name.
    pub fn precedes(&self, name: &[u8], ordinal: usize) -> bool {
        self.first.get(name).and_then(|pos| self.loaded.get(pos)).is_some_and(|&count| ordinal < count)
    }

    /// A member selected when first offered cannot be skipped or delayed
    /// if even one outstanding demand is independent of all earlier DSOs.
    pub fn forward(&mut self, pos: usize, i: usize, mut owed: impl Iterator<Item = &'a [u8]>) {
        if owed.any(|n| self.first.get(n).is_none_or(|&d| d > pos)) {
            self.independent.insert(i);
        }
    }

    /// An earlier default DSO function already satisfies plain calls
    /// when every regular fallback is a later weak lazy definition. Another
    /// demand may still select that member. Binding checks its actual winner.
    pub fn weak_fallbacks(
        &mut self,
        files: &[(usize, &'a [u8])],
        definitions: impl Iterator<Item = (usize, &'a [u8], bool)>,
        non_plain: impl Iterator<Item = &'a [u8]>,
        entry: &[u8],
    ) -> BTreeSet<&'a [u8]> {
        let mut weak = BTreeMap::new();
        for &(pos, bytes) in files {
            let Ok(provider) = crate::read(bytes) else { continue };
            for export in provider.exports() {
                let s = export.symbol;
                if export.default
                    && s.name != entry
                    && self.first.get(s.name) == Some(&pos)
                    && matches!(s.bind, elf::STB_WEAK | elf::STB_GLOBAL)
                    && s.vis == elf::STV_DEFAULT
                    && matches!(s.kind, elf::STT_FUNC | elf::STT_GNU_IFUNC)
                    && !self.requirements.get(s.name).is_some_and(|r| r.contains(&None))
                {
                    weak.insert(s.name, pos);
                }
            }
        }
        let mut fallbacks = BTreeSet::new();
        for (pos, name, lazy_weak) in definitions {
            if let Some(&at) = weak.get(name) {
                if lazy_weak && pos > at {
                    fallbacks.insert(name);
                } else {
                    weak.remove(name);
                }
            }
        }
        fallbacks.retain(|name| weak.contains_key(name));
        for name in non_plain {
            fallbacks.remove(name);
        }
        for name in &fallbacks {
            self.unqualified.remove(name);
        }
        fallbacks
    }

    pub fn may_pull(&self, name: &[u8]) -> bool {
        self.pulls.contains(name) && !self.defined.contains(name)
    }

    pub fn record(&mut self, pos: usize, dso: &Elf<'a>, bytes: &'a [u8]) -> Result<(), ReadError> {
        self.loaded.insert(pos, 0);
        let mut tables = dso.sections.iter().filter(|s| s.kind == elf::SHT_DYNSYM);
        let invalid = || ReadError::Unsupported("expected one ordinary dynamic symbol table".into());
        let symbols = tables.next().ok_or_else(invalid)?;
        let strings = dso.sections.get(symbols.link).filter(|s| s.kind == elf::SHT_STRTAB).ok_or_else(invalid)?;
        if tables.next().is_some() || symbols.data.get(..24) != Some(&[0; 24]) || strings.data.first() != Some(&0) {
            return Err(invalid());
        }
        // Overapproximate both sets: even weak, hidden or versioned symbols
        // count as possible conflicts. ELF64 widths are checked by parse_pie.
        let entries = object::pod::slice_from_all_bytes::<elf::Sym64<Le>>(symbols.data).map_err(|_| invalid())?;
        let sections =
            elf::FileHeader64::<Le>::parse(bytes).and_then(|h| h.sections(Le, bytes)).map_err(|_| invalid())?;
        let versions = sections.versions(Le, bytes).map_err(|_| invalid())?;
        for (row, symbol) in entries.iter().enumerate().skip(1) {
            let name =
                bald_validate_elf::dynamic::string(strings.data, symbol.st_name.get(Le)).map_err(|_| invalid())?;
            if name.contains(&b'@') {
                return Err(ReadError::Unsupported("version suffix in raw DSO symbol name".into()));
            }
            if symbol.st_shndx.get(Le) == elf::SHN_UNDEF {
                let version = match &versions {
                    Some(v) => v.version(v.version_index(Le, SymbolIndex(row))).map_err(|_| invalid())?,
                    None => None,
                };
                if version.is_none() && symbol.st_info == (elf::STB_GLOBAL << 4) | elf::STT_FUNC && symbol.st_other == 0
                {
                    self.strong.entry(pos).or_default().push(name);
                    self.pulls.insert(name);
                }
                let required = version.and_then(|v| {
                    let owner = v.file()?;
                    (bald_validate_elf::hash::sysv(v.name()) == v.hash()).then_some((owner, v.name()))
                });
                if required.is_none() {
                    self.first.entry(name).or_insert(pos);
                }
                self.requirements.entry(name).or_default().insert(required);
            } else {
                self.defined.insert(name);
                if !versions.as_ref().is_some_and(|v| v.version_index(Le, SymbolIndex(row)).is_hidden()) {
                    self.unqualified.insert(name);
                    self.first.entry(name).or_insert(pos);
                }
            }
        }
        Ok(())
    }
}

/// Only referenced global imports and unreferenced, ordinary function
/// definitions may carry explicit versions in archive selection.
pub fn versioned_symbol(
    s: &bald_validate_elf::Symbol<'_>,
    aliases: bool,
    imports: bool,
    grouped: bool,
    used: bool,
) -> bool {
    if s.bind != elf::STB_GLOBAL || s.vis != elf::STV_DEFAULT {
        return false;
    }
    if s.section == 0 {
        imports
            && matches!(s.kind, elf::STT_NOTYPE | elf::STT_FUNC)
            && s.name.split(|&c| c == b'@').count() == 2
            && used
    } else {
        aliases && s.kind == elf::STT_FUNC && s.size > 0 && !grouped && !used
    }
}

impl<'a> Names<'a> {
    /// For LLD executables, project an isolated default foo@@V to foo.
    /// The raw archive index must already have been checked. No ELF
    /// dependency or explicit version demand may mention that alias family.
    pub fn executable_aliases(
        &self,
        definitions: impl Iterator<Item = &'a [u8]> + Clone,
        demands: impl Iterator<Item = &'a [u8]>,
    ) -> Result<BTreeMap<&'a [u8], &'a [u8]>, &'static str> {
        let mut families = BTreeSet::new();
        let mut defaults = BTreeSet::new();
        let mut versions = BTreeSet::new();
        let mut aliases = BTreeMap::new();
        for name in definitions.clone() {
            let Some(at) = name.iter().position(|&c| c == b'@') else { continue };
            let base = &name[..at];
            let suffix = &name[at + 1..];
            let default = suffix.strip_prefix(b"@");
            let version = default.unwrap_or(suffix);
            if base.is_empty()
                || version.is_empty()
                || version.contains(&b'@')
                || self.defined.contains(base)
                || self.requirements.contains_key(base)
                || !versions.insert((base, version))
            {
                return Err("ambiguous executable version alias");
            }
            families.insert(base);
            if default.is_some() {
                if !defaults.insert(base) {
                    return Err("multiple executable default versions");
                }
                aliases.insert(name, base);
            }
        }
        if !families.is_empty() {
            if definitions.into_iter().any(|name| families.contains(name)) {
                return Err("ordinary definition competes with a version alias");
            }
            for name in demands {
                if let Some(at) = name.iter().position(|&c| c == b'@')
                    && families.contains(&name[..at])
                {
                    return Err("explicit demand for executable version alias");
                }
            }
        }
        Ok(aliases)
    }
}

pub fn bitcode(data: &[u8]) -> bool {
    data.starts_with(b"BC\xc0\xde") || data.starts_with(&[0xde, 0xc0, 0x17, 0x0b])
}

/// Match inert metadata of native Rust/LLVM input objects. Do not treat
/// labels, referenced bytes or linker-plugin bitcode as opaque metadata.
pub fn excluded_metadata(obj: &Elf<'_>, index: usize) -> bool {
    use object::elf;
    let Some(s) = obj.sections.get(index) else { return false };
    if s.flags != u64::from(elf::SHF_EXCLUDE)
        || s.kind != elf::SHT_PROGBITS
        || (s.align, s.addr, s.link, s.info, s.entsize) != (1, 0, 0, 0, 0)
        || s.data.len() as u64 != s.size
        || obj.symbols.iter().any(|sym| sym.section == index)
        || obj.relas.iter().any(|r| r.section == index)
    {
        return false;
    }
    match s.name {
        b".rmeta" => s.data.starts_with(b"rust\0\0\0"),
        b".rmeta-link" => s.data.ends_with(b"rust-end-file"),
        b".llvmbc" => bitcode(s.data),
        b".llvmcmd" => s.data.is_empty() && obj.sections.iter().any(|section| section.name == b".llvmbc"),
        _ => false,
    }
}
