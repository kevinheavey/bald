//! Derive the undefined prefix of .dynsym from uses in the library's
//! input objects and the directly supplied providers, before consulting
//! the linked image. A run-time interposer may later replace a provider.
use crate::{Dependencies, Elf, Import, ReadError, Unsupported, elf, tables};
use bald_validate_dispatch::Slots;
use bald_validate_elf::dynamic;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Expected<'a> {
    pub symbols: BTreeMap<&'a [u8], (u8, u64)>,
    pub references: BTreeMap<(usize, usize), &'a [u8]>,
    needed: Vec<&'a [u8]>,
    runpath: Option<&'a [u8]>,
}

pub(super) fn derive<'a>(
    objects: &[Elf<'a>],
    location: impl Fn(usize, usize) -> Option<(usize, u64)>,
    soname: &[u8],
    deps: Dependencies<'a>,
) -> Result<Expected<'a>, ReadError> {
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
            let kind = match r.kind {
                elf::R_X86_64_PLT32 => elf::STT_FUNC,
                elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX => elf::STT_OBJECT,
                _ => return Err(Unsupported("shared import outside PLT or GOT".into())),
            };
            if r.addend != -4
                || s.name.is_empty()
                || s.name.contains(&b'@')
                || (s.bind, s.vis, s.size, s.value) != (elf::STB_GLOBAL, elf::STV_DEFAULT, 0, 0)
                || s.kind != elf::STT_NOTYPE && s.kind != kind
                || demands.insert(s.name, kind).is_some_and(|old| old != kind)
            {
                return Err(Unsupported("unsupported or conflicting shared import".into()));
            }
            references.insert((file, r.symbol), s.name);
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
        for (&name, &kind) in &demands {
            if symbols.contains_key(name) {
                continue;
            }
            if let Some(e) = provider.lookup(name, None) {
                if e.version.is_some()
                    || (e.symbol.kind, e.symbol.bind, e.symbol.vis) != (kind, elf::STB_GLOBAL, elf::STV_DEFAULT)
                {
                    return Err(Unsupported("versioned or incompatible shared import".into()));
                }
                symbols.insert(name, (kind, e.symbol.size));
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
    Ok(Expected { symbols, references, needed, runpath: deps.runpath })
}

impl Expected<'_> {
    pub fn check(&self, view: &mut dynamic::Tables<'_>, tables: &mut tables::Tables<'_>) -> Result<(), ReadError> {
        let read =
            |offset| tables::string(tables.strings, u32::try_from(offset).map_err(|_| "invalid dependency offset")?);
        tables.needed = view.tags.take_needed().into_iter().map(read).collect::<Result<_, _>>()?;
        tables.runpath = view.tags.take(elf::DT_RUNPATH).map(read).transpose()?;
        if tables.needed != self.needed || tables.runpath != self.runpath {
            return Err("wrong shared DT_NEEDED list or DT_RUNPATH".into());
        }
        Ok(())
    }

    pub fn check_import<'a>(
        &mut self,
        row: usize,
        name: &'a [u8],
        record: &[u8; 24],
        version: u16,
    ) -> Result<Import<'a>, ReadError> {
        let (kind, size) = self.symbols.remove(name).ok_or("unexpected shared import")?;
        if version != elf::VER_NDX_GLOBAL || record[4] != (elf::STB_GLOBAL << 4) | kind || record[5..] != [0; 19] {
            return Err("wrong shared import metadata".into());
        }
        Ok(Import { row, name, kind, size })
    }

    pub fn bind(self, slots: &[Slots], library: &mut crate::Library<'_>) -> Result<(), ReadError> {
        let by_name: BTreeMap<_, _> = library.imports.iter().map(|i| (i.name, i)).collect();
        for (reference, name) in self.references {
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
