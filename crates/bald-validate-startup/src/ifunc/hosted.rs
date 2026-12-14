//! GNU puts IGOT initializers after the ordinary JUMP_SLOT rows.
//! LLD puts them at the end of .rela.dyn. Neither check evaluates
//! resolver code, and every address comes from an input definition.
use super::{Id, Table};
use bald_validate_elf::{Elf, ReadError, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Debug)]
pub struct Plan {
    references: BTreeMap<Id, (u64, u64)>,
    canonical: BTreeMap<Id, (usize, u64)>,
    indirect: BTreeSet<Id>,
    pub dyn_tail: usize,
    pub plt_tail: usize,
}

impl Plan {
    pub fn stub(&self, id: Id) -> Option<u64> {
        self.references.get(&id).map(|p| p.0)
    }
    pub fn got(&self, id: Id) -> Option<u64> {
        self.references.get(&id).map(|p| p.1)
    }
    pub fn relocated(&self, id: Id) -> bool {
        self.indirect.contains(&id)
    }
    pub fn canonical(&self, id: Id) -> Option<(usize, u64)> {
        self.canonical.get(&id).copied()
    }
}

fn suffix<'a>(view: &dynamic::Tables<'a>, name: &[u8], count: usize) -> Result<&'a [u8], ReadError> {
    let data = view.section(name).map_or(&[][..], |s| s.data);
    let at = data
        .len()
        .checked_sub(count.checked_mul(24).ok_or("IRELATIVE count overflow")?)
        .ok_or("missing IRELATIVE suffix")?;
    Ok(&data[at..])
}

pub fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    view: &dynamic::Tables<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    lld: bool,
    reserved: bool,
) -> Result<Plan, ReadError> {
    let mut plan = Plan::default();
    let mut definitions = BTreeMap::new();
    let mut resolvers = BTreeSet::new();
    for (file, obj) in objects.iter().enumerate() {
        for (row, s) in obj.symbols.iter().enumerate().filter(|(_, s)| s.kind == elf::STT_GNU_IFUNC) {
            let Some(base) = address(file, s.section) else { continue };
            let resolver = base.checked_add(s.value).ok_or("resolver address overflow")?;
            if s.bind != elf::STB_GLOBAL
                || !resolvers.insert(resolver)
                || s.vis != elf::STV_DEFAULT
                || definitions.insert(s.name, ((file, row), resolver)).is_some()
            {
                return Err(ReadError::Unsupported("ambiguous hosted IFUNC definition".into()));
            }
        }
    }
    let plt = view.section(b".iplt");
    let got = view.section(b".igot");
    // Shared objects publish the resolver through .dynsym. Their calls
    // must use preemptible PLT or GOT rows checked by published::check.
    if (definitions.is_empty() || !dynamic::is_client(image)) && plt.is_none() && got.is_none() {
        return Ok(plan);
    }
    if !dynamic::is_client(image) || reserved {
        return Err(ReadError::Unsupported("expected a full hosted IFUNC executable".into()));
    }
    let plt = plt.ok_or("missing dynamic IPLT")?;
    let got = got.ok_or("missing dynamic IGOT")?;
    let owner = image.sections.iter().position(|s| s.name == b".iplt").ok_or("missing IPLT index")?;
    let n = plt.data.len() / 16;
    if n == 0
        || !plt.size.is_multiple_of(16)
        || got.size != n as u64 * 8
        || plt.addr.checked_add(plt.size).is_none()
        || got.addr.checked_add(got.size).is_none()
    {
        return Err("wrong dynamic IPLT dimensions".into());
    }
    let mut table = Table::default();
    let initializers = if lld {
        plan.dyn_tail = n;
        suffix(view, b".rela.dyn", n)?
    } else {
        plan.plt_tail = n;
        suffix(view, b".rela.plt", n)?
    };
    table.slots(image, plt, got, initializers)?;
    let mut pointers = BTreeMap::new();
    let mut called = BTreeSet::new();
    for (file, obj) in objects.iter().enumerate() {
        for r in &obj.relas {
            let Some(base) = address(file, r.section) else {
                continue;
            };
            let s = obj.symbols.get(r.symbol).ok_or("missing IFUNC symbol")?;
            if s.bind == elf::STB_LOCAL {
                continue;
            }
            let Some(&(winner, resolver)) = definitions.get(s.name) else {
                continue;
            };
            let source = obj.sections.get(r.section).ok_or("missing IFUNC source")?;
            let id = (file, r.symbol);
            if id != winner && (s.section != 0 || !matches!(s.kind, elf::STT_NOTYPE | elf::STT_FUNC)) {
                return Err(ReadError::Unsupported("ambiguous IFUNC use".into()));
            }
            let entry = table.unclaimed.get(&resolver).ok_or("no dynamic IPLT entry for resolver")?;
            let &[stub] = entry.as_slice() else {
                return Err(ReadError::Unsupported("aliased dynamic IPLT".into()));
            };
            let slot = got.addr + (stub - plt.addr) / 2;
            plan.references.insert(id, (stub, slot));
            match r.kind {
                elf::R_X86_64_PLT32 | elf::R_X86_64_GOTPCRELX if r.addend == -4 && source.flags & 4 != 0 => {
                    called.insert(resolver);
                }
                elf::R_X86_64_64 if source.flags & 3 == 3 && r.addend == 0 && source.name.starts_with(b".data") => {
                    let at = base.checked_add(r.offset).ok_or("IFUNC pointer overflow")?;
                    if !at.is_multiple_of(8) || r.offset.checked_add(8).is_none_or(|v| v > source.size) {
                        return Err(ReadError::Unsupported("misaligned IFUNC pointer".into()));
                    }
                    // LLD canonicalizes the symbol itself to a FUNC at the
                    // IPLT, so the usual PIE RELATIVE proof still applies.
                    if lld {
                        plan.canonical.insert(winner, (owner, stub));
                    } else if image.kind == elf::ET_DYN {
                        plan.indirect.insert(id);
                        if pointers.insert(at, resolver).is_some() {
                            return Err("duplicate IFUNC pointer".into());
                        }
                    }
                }
                _ => return Err(ReadError::Unsupported("unsupported hosted IFUNC use".into())),
            }
        }
    }
    if called.len() != n {
        return Err("missing or unexplained dynamic IFUNC calls".into());
    }
    if !pointers.is_empty() {
        plan.dyn_tail = pointers.len();
        let data = suffix(view, b".rela.dyn", plan.dyn_tail)?;
        for (row, (place, resolver)) in data.as_chunks::<24>().0.iter().zip(pointers) {
            if row[..8] != place.to_le_bytes()
                || row[8..16] != u64::from(elf::R_X86_64_IRELATIVE).to_le_bytes()
                || row[16..] != resolver.to_le_bytes()
            {
                return Err("wrong or reordered IFUNC pointer resolver".into());
            }
        }
    }
    Ok(plan)
}
