//! Unrelaxed initial-exec and TLSDESC references in a shared library.
//! A dynamic slot either names a particular exported symbol (preemptible)
//! or holds a module-relative offset with symbol index zero (local).
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Rela, Section, Symbol, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

type Key = (usize, u64);
type Site = (usize, usize, u64);

pub struct Slots {
    descriptor: bool,
    entries: BTreeMap<Key, u64>,
}

#[derive(Debug, Default)]
pub struct Plan {
    checked: BTreeMap<Site, (u32, u64)>,
    preemptible: BTreeSet<usize>,
    writes: usize,
}

impl Plan {
    pub fn writes(&self) -> usize {
        self.writes
    }

    /// The client must resolve each of these rows in its actual scope.
    pub fn preemptible(&self) -> &BTreeSet<usize> {
        &self.preemptible
    }

    pub fn target(&self, file: usize, r: &Rela) -> Option<u64> {
        self.checked.get(&(file, r.section, r.offset)).map(|(_, address)| *address)
    }

    /// Use the ordinary checker for the PC-relative load or signed
    /// module offset. A TLSDESC_CALL marker changes no bytes, so the
    /// entire two-byte instruction must pass the unchanged-byte check.
    pub fn fields(&self, file: usize, rows: &mut Vec<Rela>) -> usize {
        let count = rows.len();
        rows.retain_mut(|r| {
            let Some(&(kind, _)) = self.checked.get(&(file, r.section, r.offset)) else {
                return true;
            };
            r.kind = kind;
            kind != elf::R_X86_64_TLSDESC_CALL
        });
        count - rows.len()
    }
}

/// Assembler markers with no independently exported definition.
pub fn marker(s: &Symbol<'_>) -> bool {
    (s.section, s.bind, s.value, s.size, s.vis) == (0, 1, 0, 0, 0)
        && matches!(
            (s.name, s.kind),
            (b"_GLOBAL_OFFSET_TABLE_", elf::STT_NOTYPE) | (b"_TLS_MODULE_BASE_", elf::STT_TLS)
        )
}

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

fn rip(code: &[u8], place: u64) -> Option<u64> {
    let displacement = i32::from_le_bytes(code[..4].try_into().ok()?);
    place.checked_add(4)?.checked_add_signed(i64::from(displacement))
}

// The second PLT entry has ENDBR64 and the same link_map push as
// PLT0. Its final jump must use the dedicated TLS resolver word.
fn resolver(plt: Section<'_>, header: u64, got: u64) -> bool {
    let b = plt.data;
    b.len() == 32
        && b[..2] == [0xff, 0x35]
        && rip(&b[2..], plt.addr + 2) == Some(header + 8)
        && b[6..8] == [0xff, 0x25]
        && rip(&b[8..], plt.addr + 8) == Some(header + 16)
        && (b[12..16] == [0x90; 4] || b[12..16] == [0x0f, 0x1f, 0x40, 0])
        && b[16..22] == [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x35]
        && rip(&b[22..], plt.addr + 22) == Some(header + 8)
        && b[26..28] == [0xff, 0x25]
        && rip(&b[28..], plt.addr + 28) == Some(got)
}

/// Called after the load map and dynamic section metadata checks.
pub fn read(image: &Elf<'_>, view: &mut dynamic::Tables<'_>) -> Result<Slots, ReadError> {
    let dynamic = view.section(b".dynamic").ok_or("missing .dynamic")?;
    let header = view.section(b".got.plt").ok_or("missing TLS PLT GOT")?;
    let got = view.section(b".got").ok_or("missing TLS GOT")?;
    let relro = image.segments.iter().find(|p| p.kind == elf::PT_GNU_RELRO).ok_or("missing TLS RELRO")?;
    let limit = relro.vaddr.checked_add(relro.memsz).ok_or("TLS RELRO overflow")?;
    if got.addr < relro.vaddr
        || got.addr + got.size > limit
        || got.data.iter().any(|&b| b != 0)
        || header.size < 24
        || long(header.data) != dynamic.addr
        || header.data[8..].iter().any(|&b| b != 0)
        || header.addr < relro.vaddr
        || header.addr + 24 > limit
    {
        return Err("wrong TLS GOT or protection".into());
    }
    let descriptor = view.section(b".rela.plt").is_some();
    let (kind, reloc, start, stride) = if descriptor {
        let plt = view.section(b".plt").ok_or("missing TLSDESC resolver")?;
        let rel = view.section(b".rela.plt").unwrap();
        if view.section(b".rela.dyn").is_some()
            || got.size != 8
            || header.addr + 24 != limit
            || header.size != 24 + rel.size / 24 * 16
            || !resolver(plt, header.addr, got.addr)
        {
            return Err("invalid TLSDESC resolver or table".into());
        }
        view.tags.require(elf::DT_TLSDESC_PLT, plt.addr + 16)?;
        view.tags.require(elf::DT_TLSDESC_GOT, got.addr)?;
        view.tags.require(elf::DT_PLTGOT, header.addr)?;
        view.tags.require(elf::DT_JMPREL, rel.addr)?;
        view.tags.require(elf::DT_PLTRELSZ, rel.size)?;
        view.tags.require(elf::DT_PLTREL, u64::from(elf::DT_RELA))?;
        (elf::R_X86_64_TLSDESC, rel, header.addr + 24, 16)
    } else {
        let rel = view.section(b".rela.dyn").ok_or("missing TLS slot records")?;
        if view.section(b".plt").is_some() || header.size != 24 || got.size != rel.size / 24 * 8 {
            return Err("invalid initial-exec TLS table".into());
        }
        view.tags.require(elf::DT_FLAGS, u64::from(elf::DF_STATIC_TLS))?;
        view.tags.require(elf::DT_RELA, rel.addr)?;
        view.tags.require(elf::DT_RELASZ, rel.size)?;
        view.tags.require(elf::DT_RELAENT, 24)?;
        (elf::R_X86_64_TPOFF64, rel, got.addr, 8)
    };
    let mut entries = BTreeMap::new();
    let mut sites = BTreeSet::new();
    for row in reloc.data.as_chunks::<24>().0 {
        let slot = long(row);
        let info = long(&row[8..]);
        let key = ((info >> 32) as usize, long(&row[16..]));
        if info as u32 != kind
            || slot < start
            || !(slot - start).is_multiple_of(stride)
            || (slot - start) / stride >= reloc.size / 24
            || !sites.insert(slot)
            || entries.insert(key, slot).is_some()
        {
            return Err("invalid TLS relocation, duplicate slot or key".into());
        }
    }
    if entries.is_empty() {
        return Err("empty TLS slot table".into());
    }
    Ok(Slots { descriptor, entries })
}

fn local_offset(
    object: &Elf<'_>,
    s: Symbol<'_>,
    address: impl Fn(usize) -> Option<u64>,
    base: u64,
) -> Result<u64, ReadError> {
    if s.kind != elf::STT_TLS || object.sections.get(s.section).is_none_or(|t| !super::is_tls(t) || s.value >= t.size) {
        return Err(Unsupported("reference outside local TLS template".into()));
    }
    let start = address(s.section).ok_or("missing local TLS contribution")?;
    start.checked_sub(base).and_then(|v| v.checked_add(s.value)).ok_or_else(|| "TLS offset overflow".into())
}

impl Slots {
    pub fn bind(
        self,
        objects: &[Elf<'_>],
        base: Option<u64>,
        address: impl Fn(usize, usize) -> Option<u64>,
        export: impl Fn(&[u8]) -> Option<usize>,
    ) -> Result<Plan, ReadError> {
        let base = base.ok_or("TLS slots without a module")?;
        let mut plan = Plan { writes: self.entries.len(), ..Plan::default() };
        let mut used = BTreeSet::new();
        for (file, obj) in objects.iter().enumerate() {
            let mut rows = obj.relas.clone();
            rows.sort_by_key(|r| (r.section, r.offset));
            let mut previous_end = None;
            let mut iter = rows.iter();
            while let Some(r) = iter.next() {
                if previous_end.is_some_and(|(section, end)| r.section == section && r.offset < end) {
                    return Err(Unsupported("overlapping descriptor call".into()));
                }
                let s = obj.symbols[r.symbol];
                let indirect = if self.descriptor { elf::R_X86_64_GOTPC32_TLSDESC } else { elf::R_X86_64_GOTTPOFF };
                if r.kind != indirect && r.kind != elf::R_X86_64_DTPOFF32 {
                    continue;
                }
                let code = obj.sections[r.section];
                if code.flags & 6 != 6 || s.kind != elf::STT_TLS {
                    return Err(Unsupported("expected shared TLS code".into()));
                }
                let key = if marker(&s) && self.descriptor {
                    (0, 0)
                } else {
                    let offset = local_offset(obj, s, |idx| address(file, idx), base)?;
                    if s.bind != elf::STB_LOCAL && s.vis == elf::STV_DEFAULT {
                        let row = export(s.name).ok_or_else(|| Unsupported("nonlocal shared TLS symbol".into()))?;
                        plan.preemptible.insert(row);
                        (row, 0)
                    } else {
                        (0, offset)
                    }
                };
                let (kind, target) = if r.kind == elf::R_X86_64_DTPOFF32 {
                    if !self.descriptor
                        || !self.entries.contains_key(&(0, 0))
                        || key.0 != 0
                        || marker(&s)
                        || r.addend != 0
                    {
                        return Err(Unsupported("nonlocal DTPOFF32 reference".into()));
                    }
                    (elf::R_X86_64_32S, key.1)
                } else {
                    if r.addend != -4 {
                        return Err(Unsupported("unexpected TLS GOT addend".into()));
                    }
                    if self.descriptor {
                        let call = iter.next().ok_or("missing TLSDESC_CALL")?;
                        let before = usize::try_from(r.offset)
                            .ok()
                            .and_then(|at| at.checked_sub(3))
                            .ok_or("invalid TLSDESC site")?;
                        let input =
                            code.data.get(before..).and_then(|tail| tail.get(..9)).ok_or("short TLSDESC sequence")?;
                        if (call.kind, call.symbol, call.section, call.offset, call.addend)
                            != (elf::R_X86_64_TLSDESC_CALL, r.symbol, r.section, r.offset + 4, 0)
                            || input[..3] != [0x48, 0x8d, 5]
                            || input[7..] != [0xff, 0x10]
                        {
                            return Err(Unsupported("unexpected shared TLSDESC pair".into()));
                        }
                        previous_end = Some((call.section, call.offset + 2));
                        plan.checked.insert((file, call.section, call.offset), (call.kind, 0));
                    }
                    let &slot = self.entries.get(&key).ok_or("missing expected TLS slot")?;
                    used.insert(key);
                    (elf::R_X86_64_PC32, slot)
                };
                plan.checked.insert((file, r.section, r.offset), (kind, target));
            }
        }
        if used.len() != self.entries.len() {
            return Err("unexplained shared TLS slot".into());
        }
        Ok(plan)
    }
}
