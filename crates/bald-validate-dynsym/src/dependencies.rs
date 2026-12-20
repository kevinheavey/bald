//! Derive the undefined prefix of .dynsym from uses in the library's
//! input objects and the directly supplied providers, before consulting
//! the linked image. A run-time interposer may later replace a provider.
use crate::{Dependencies, Elf, Import, ReadError, Unsupported, elf, tables};
use bald_validate_dispatch::{
    Slots,
    versions::{self, Version, Versions},
};
use bald_validate_elf::dynamic;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Interface<'a> {
    kind: u8,
    size: u64,
    version: Option<Version<'a>>,
}

pub(super) struct Expected<'a> {
    pub symbols: BTreeMap<&'a [u8], Interface<'a>>,
    pub internal: BTreeMap<(usize, usize), (usize, usize)>,
    pub dispatch: BTreeSet<&'a [u8]>,
    pub references: BTreeMap<(usize, usize), &'a [u8]>,
    needed: Vec<&'a [u8]>,
    runpath: Option<&'a [u8]>,
}

pub(super) fn derive<'a>(
    objects: &[Elf<'a>],
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    soname: &[u8],
    deps: Dependencies<'a>,
    debug_imports: BTreeSet<&'a [u8]>,
) -> Result<Expected<'a>, ReadError> {
    // Object definitions precede dependency imports. definitions()
    // separately rejects duplicate names, including weak ones.
    let mut defined = BTreeMap::new();
    for (file, object) in objects.iter().enumerate() {
        for (row, s) in object.symbols.iter().enumerate() {
            if s.section != 0 && matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK) {
                let name = if let Some(at) = s.name.windows(2).position(|w| w == b"@@") {
                    if s.vis != elf::STV_DEFAULT {
                        return Err(Unsupported("non-public default alias".into()));
                    }
                    &s.name[..at]
                } else {
                    s.name
                };
                if defined.insert(name, (file, row)).is_some() {
                    return Err(Unsupported("competing shared definitions".into()));
                }
            }
        }
    }
    let mut internal = BTreeMap::new();
    let mut dispatch = BTreeSet::new();
    let mut references = BTreeMap::new();
    let mut demands = BTreeMap::new();
    for (file, object) in objects.iter().enumerate() {
        for r in &object.relas {
            let s = object.symbols.get(r.symbol).ok_or("missing shared relocation symbol")?;
            if s.section != 0
                || location(file, r.section).is_none()
                || bald_validate_tls::shared::marker(s)
                || bald_validate_tls::shared::helper(s)
            {
                continue;
            }
            if matches!(r.kind, 13 | 15 | 17 | 25 | 32 | 33)
                && let Some(&id) = defined.get(s.name)
            {
                if s.name.contains(&b'@') || s.bind == 0 || s.vis != 0 && s.vis != objects[id.0].symbols[id.1].vis {
                    return Err(Unsupported("incompatible local shared field".into()));
                }
                internal.insert((file, r.symbol), id);
                continue;
            }
            let kind = match r.kind {
                32 | 33 if s.kind == elf::STT_FUNC => elf::STT_FUNC,
                32 | 33 => elf::STT_OBJECT,
                4 | 31 => elf::STT_FUNC,
                3 | 9 | 27 | 28 | 30 | 41..=43 | 46 | 49 => elf::STT_OBJECT,
                _ => return Err(Unsupported("shared import outside PLT or GOT".into())),
            };
            let mut parts = s.name.split(|&b| b == b'@');
            let name = parts.next().unwrap();
            let version = parts.next();
            if r.addend != -4 && !matches!(r.kind, 3 | 27 | 28 | 30..=33)
                || name.is_empty()
                || version == Some(&[])
                || parts.next().is_some()
                || !matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK)
                || (s.size, s.value) != (0, 0)
                || s.kind != elf::STT_NOTYPE && s.kind != kind
            {
                return Err(Unsupported("unsupported or conflicting shared import".into()));
            }
            if let Some(&(owner, row)) = defined.get(name) {
                let definition = objects[owner].symbols[row];
                if version.is_some() || definition.kind != kind || s.vis != elf::STV_DEFAULT && s.vis != definition.vis
                {
                    return Err(Unsupported("incompatible shared input reference".into()));
                }
                internal.insert((file, r.symbol), (owner, row));
                continue;
            }
            if (s.bind, s.vis) != (elf::STB_GLOBAL, elf::STV_DEFAULT) {
                return Err(Unsupported("weak or hidden external shared import".into()));
            }
            if demands.insert(name, (kind, version)).is_some_and(|old| old != (kind, version)) {
                return Err(Unsupported("conflicting shared import".into()));
            }
            if !matches!(r.kind, 32 | 33) {
                dispatch.insert(name);
            }
            references.insert((file, r.symbol), name);
        }
    }
    let mut names = BTreeSet::from([soname]);
    let mut needed = Vec::new();
    let mut symbols = BTreeMap::new();
    for &provider in deps.libraries {
        if provider.soname().is_empty() || !names.insert(provider.soname()) {
            return Err(Unsupported("repeated or empty library SONAME".into()));
        }
        let mut retain = !deps.as_needed;
        for (&name, &(kind, version)) in &demands {
            if symbols.contains_key(name) {
                continue;
            }
            if let Some(e) = provider.lookup(name, version) {
                if (e.symbol.kind, e.symbol.bind, e.symbol.vis) != (kind, elf::STB_GLOBAL, elf::STV_DEFAULT) {
                    return Err(Unsupported("incompatible shared import".into()));
                }
                let version = e.version.map(|v| (needed.len(), v));
                symbols.insert(name, Interface { kind, size: e.symbol.size, version });
                retain = true;
            }
        }
        if retain {
            needed.push(provider.soname());
        }
    }
    if symbols.len() != demands.len() {
        return Err(Unsupported("unresolved shared object import".into()));
    }
    // A debug-only reference has no PLT or GOT slot. Keep the ordinary
    // provider and dispatch checks above for every runtime use.
    for name in debug_imports {
        if symbols.contains_key(name) {
            continue;
        }
        if name.contains(&b'@') || deps.libraries.iter().any(|p| p.lookup(name, None).is_some()) {
            return Err(Unsupported("versioned or provider-backed DWARF import".into()));
        }
        symbols.insert(name, Interface { kind: elf::STT_NOTYPE, size: 0, version: None });
    }
    Ok(Expected { symbols, dispatch, references, internal, needed, runpath: deps.runpath })
}

impl Expected<'_> {
    pub fn check(&self, view: &mut dynamic::Tables<'_>, tables: &mut tables::Tables<'_>) -> Result<(), ReadError> {
        let read = |offset| dynamic::string(tables.strings, offset);
        tables.needed = view.tags.take_needed().into_iter().map(read).collect::<Result<_, _>>()?;
        tables.runpath = view.tags.take(elf::DT_RUNPATH).map(read).transpose()?;
        if tables.needed != self.needed || tables.runpath != self.runpath {
            return Err("wrong shared DT_NEEDED list or DT_RUNPATH".into());
        }
        Ok(())
    }

    pub fn versions<'a>(&self, view: &mut dynamic::Tables<'a>, definitions: usize) -> Result<Versions<'a>, ReadError> {
        let required = self.symbols.values().filter_map(|s| s.version.map(|v| (v, false)));
        versions::read(view, |soname| self.needed.iter().position(|&n| n == soname), required, false, definitions)
    }

    pub fn check_import<'a>(
        &mut self,
        row: usize,
        name: &'a [u8],
        record: &[u8; 24],
        tables: &tables::Tables<'a>,
    ) -> Result<Import<'a>, ReadError> {
        let Interface { kind, size, version } = self.symbols.remove(name).ok_or("unexpected shared import")?;
        let (index, actual) = tables.versions.lookup(row)?;
        if index == elf::VER_NDX_LOCAL
            || version != actual
            || record[4] != (elf::STB_GLOBAL << 4) | kind
            || record[5..] != [0; 19]
        {
            return Err("wrong shared import metadata".into());
        }
        let required = actual.map(|(i, name)| (tables.needed[i], name));
        Ok(Import { row, name, kind, size, required })
    }

    pub fn bind(&self, slots: &[Slots], library: &mut crate::Library<'_>) -> Result<(), ReadError> {
        let by_name: BTreeMap<_, _> = library.imports.iter().map(|i| (i.name, i)).collect();
        for (&reference, &name) in &self.references {
            if !self.dispatch.contains(name) {
                continue;
            }
            let i = by_name.get(name).ok_or("missing shared import")?;
            let slot = slots.get(i.row - 1).ok_or("missing shared import dispatch")?;
            let target = if i.kind == elf::STT_FUNC {
                slot.plt.ok_or("missing imported PLT slot")?
            } else {
                library.got.insert(reference);
                slot.got.ok_or("missing imported GOT slot")?
            };
            library.targets.insert(reference, target);
        }
        Ok(())
    }
}
