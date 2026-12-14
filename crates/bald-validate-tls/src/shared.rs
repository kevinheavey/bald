//! Unrelaxed initial-exec, GD, LD and TLSDESC references in a shared library.
//! A dynamic slot either names a particular exported symbol (preemptible)
//! or holds a module-relative offset with symbol index zero (local).
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Rela, Section, Symbol, dynamic};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

pub mod hosted;

type Key = (usize, u64);
type Site = (usize, usize, u64);

pub struct Slots {
    localized: bool,
    descriptor: bool,
    helper: Option<u64>,
    writes: usize,
    entries: BTreeMap<Key, u64>,
}

#[derive(Debug, Default)]
pub struct Plan {
    checked: BTreeMap<Site, (u32, u64)>,
    preemptible: BTreeSet<usize>,
    helper: bool,
    writes: usize,
}

impl Plan {
    pub fn calls_helper(&self) -> bool {
        self.helper
    }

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
    pub fn fields(&self, file: usize, rows: &mut Vec<Rela>, mut normalized: impl FnMut(u32, u32)) -> usize {
        let count = rows.len();
        rows.retain_mut(|r| {
            let Some(&(kind, _)) = self.checked.get(&(file, r.section, r.offset)) else {
                return true;
            };
            normalized(r.kind, kind);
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

pub fn helper(s: &Symbol<'_>) -> bool {
    s.name == b"__tls_get_addr" && (s.bind, s.kind, s.vis, s.section, s.value, s.size) == (1, 0, 0, 0, 0, 0)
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
        && resolver_stub(&b[16..], plt.addr + 16, header, got)
}

fn resolver_stub(b: &[u8], address: u64, header: u64, got: u64) -> bool {
    address.checked_add(16).is_some()
        && header.checked_add(8).is_some()
        && b.len() == 16
        && b[..6] == [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x35]
        && rip(&b[6..], address + 6) == Some(header + 8)
        && b[10..12] == [0xff, 0x25]
        && rip(&b[12..], address + 12) == Some(got)
}

#[cfg(kani)]
#[kani::proof]
fn descriptor_resolver_reaches_the_link_map_and_exact_resolver_word() {
    let (address, header, got, push, jump): (u64, u64, u64, i32, i32) = kani::any();
    let mut stub = [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x35, 0, 0, 0, 0, 0xff, 0x25, 0, 0, 0, 0];
    stub[6..10].copy_from_slice(&push.to_le_bytes());
    stub[12..].copy_from_slice(&jump.to_le_bytes());
    let valid = resolver_stub(&stub, address, header, got);
    let at = i128::from(address);
    let word = i128::from(header) + 8;
    assert_eq!(
        valid,
        at + 16 <= i128::from(u64::MAX)
            && word <= i128::from(u64::MAX)
            && at + 10 + i128::from(push) == word
            && at + 16 + i128::from(jump) == i128::from(got)
    );
    kani::cover!(valid && push < 0 && jump > 0, "backward push and forward resolver");
}
/// Called after the load map and dynamic section metadata checks.
pub fn read(image: &Elf<'_>, view: &mut dynamic::Tables<'_>, helper: Option<u64>) -> Result<Slots, ReadError> {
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
        || header.data[8..24].iter().any(|&b| b != 0)
        || header.addr < relro.vaddr
        || header.addr + 24 > limit
    {
        return Err("wrong TLS GOT or protection".into());
    }
    if let Some(plt) = helper {
        return module_slots(view, header, got, limit, plt);
    }
    if header.data[24..].iter().any(|&b| b != 0) {
        return Err("nonzero initial TLS descriptor".into());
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
    singles(reloc, kind, start, stride)
}

fn singles(reloc: Section<'_>, kind: u32, start: u64, stride: u64) -> Result<Slots, ReadError> {
    let descriptor = kind == elf::R_X86_64_TLSDESC;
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
    Ok(Slots { localized: false, descriptor, helper: None, writes: entries.len(), entries })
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
    pub fn calls_helper(&self) -> bool {
        self.helper.is_some()
    }

    pub fn bind(
        self,
        objects: &[Elf<'_>],
        base: Option<u64>,
        address: impl Fn(usize, usize) -> Option<u64>,
        export: impl Fn(&[u8]) -> Option<usize>,
    ) -> Result<Plan, ReadError> {
        self.bind_with_imports(objects, base, address, export, |_, _| None)
    }

    fn bind_with_imports(
        self,
        objects: &[Elf<'_>],
        base: Option<u64>,
        address: impl Fn(usize, usize) -> Option<u64>,
        export: impl Fn(&[u8]) -> Option<usize>,
        imported: impl Fn(usize, usize) -> Option<usize>,
    ) -> Result<Plan, ReadError> {
        let mut plan = Plan { writes: self.writes, helper: self.calls_helper(), ..Plan::default() };
        let mut used = BTreeSet::new();
        let mut definitions = BTreeMap::new();
        if self.localized {
            for (i, obj) in objects.iter().enumerate() {
                for &d in &obj.symbols {
                    if d.kind == elf::STT_TLS && d.bind != 0 && d.section != 0 {
                        definitions.entry(d.name).and_modify(|v| *v = None).or_insert(Some((i, d)));
                    }
                }
            }
        }
        for (file, obj) in objects.iter().enumerate() {
            let mut rows = obj.relas.clone();
            if self.localized {
                rows.retain(|r| address(file, r.section).is_some());
            }
            rows.sort_by_key(|r| (r.section, r.offset));
            let mut previous_end = None;
            let mut local_base = BTreeSet::new();
            let mut iter = rows.iter();
            while let Some(r) = iter.next() {
                if previous_end.is_some_and(|(section, end)| r.section == section && r.offset < end) {
                    return Err(Unsupported("overlapping descriptor call".into()));
                }
                let s = obj.symbols[r.symbol];
                let indirect = if self.descriptor { elf::R_X86_64_GOTPC32_TLSDESC } else { elf::R_X86_64_GOTTPOFF };
                let gd = r.kind == elf::R_X86_64_TLSGD;
                let ld = r.kind == elf::R_X86_64_TLSLD;
                if !(if self.calls_helper() { gd || ld } else { r.kind == indirect })
                    && r.kind != elf::R_X86_64_DTPOFF32
                {
                    continue;
                }
                let code = obj.sections[r.section];
                if code.flags & 6 != 6 || s.kind != elf::STT_TLS {
                    return Err(Unsupported("expected shared TLS code".into()));
                }
                let key = if self.localized {
                    let (f, def) = if s.bind == elf::STB_LOCAL {
                        (file, s)
                    } else {
                        let &(i, d) = definitions
                            .get(s.name)
                            .and_then(Option::as_ref)
                            .filter(|(_, d)| d.bind == elf::STB_GLOBAL)
                            .ok_or_else(|| Unsupported("expected one strong localized TLS definition".into()))?;
                        (i, d)
                    };
                    if r.kind == elf::R_X86_64_DTPOFF32 && r.addend as u64 >= def.size {
                        return Err(Unsupported("offset outside localized TLS object".into()));
                    }
                    (0, local_offset(&objects[f], def, |idx| address(f, idx), base.ok_or("missing TLS module")?)?)
                } else if marker(&s) && self.descriptor && base.is_some() {
                    (0, 0)
                } else if s.section == 0 {
                    // A shared consumer can be entirely free of its own
                    // TLS template. Its symbol row must identify a verified
                    // import from the selected provider in the frozen scope.
                    (imported(file, r.symbol).ok_or_else(|| Unsupported("unresolved shared TLS import".into()))?, 0)
                } else {
                    let offset =
                        local_offset(obj, s, |idx| address(file, idx), base.ok_or("TLS slots without a module")?)?;
                    if s.bind != elf::STB_LOCAL && s.vis == elf::STV_DEFAULT {
                        let row = export(s.name).ok_or_else(|| Unsupported("nonlocal shared TLS symbol".into()))?;
                        plan.preemptible.insert(row);
                        (row, 0)
                    } else {
                        (0, offset)
                    }
                };
                let (kind, target) = if r.kind == elf::R_X86_64_DTPOFF32 {
                    if !local_base.contains(&r.section) || key.0 != 0 || marker(&s) || !self.localized && r.addend != 0
                    {
                        return Err(Unsupported("nonlocal DTPOFF32 reference".into()));
                    }
                    (elf::R_X86_64_32S, key.1)
                } else {
                    if r.addend != -4 {
                        return Err(Unsupported("unexpected TLS GOT addend".into()));
                    }
                    let key = if let Some(plt) = self.helper {
                        if !self.localized && gd != (key.0 != 0) {
                            return Err(Unsupported("wrong TLS module reference kind".into()));
                        }
                        let call = iter.next().ok_or("missing __tls_get_addr call")?;
                        let bytes = if gd { 4 } else { 3 };
                        let distance = if gd { 8 } else { 5 };
                        let before = usize::try_from(r.offset)
                            .ok()
                            .and_then(|at| at.checked_sub(bytes))
                            .ok_or("invalid TLS call site")?;
                        let input = code
                            .data
                            .get(before..)
                            .and_then(|t| t.get(..bytes + distance + 4))
                            .ok_or("short TLS call sequence")?;
                        if !helper(&obj.symbols[call.symbol])
                            || (call.kind, call.section, call.offset, call.addend)
                                != (elf::R_X86_64_PLT32, r.section, r.offset + distance as u64, -4)
                            || gd
                                && (input[..4] != [0x66, 0x48, 0x8d, 0x3d] || input[8..12] != [0x66, 0x66, 0x48, 0xe8])
                            || ld && (input[..3] != [0x48, 0x8d, 0x3d] || input[7] != 0xe8)
                        {
                            return Err(Unsupported("noncanonical TLS helper call".into()));
                        }
                        previous_end = Some((call.section, call.offset + 4));
                        plan.checked.insert((file, call.section, call.offset), (elf::R_X86_64_PC32, plt));
                        if ld {
                            local_base.insert(r.section);
                            (0, 0)
                        } else {
                            key
                        }
                    } else {
                        key
                    };
                    if self.descriptor {
                        if marker(&s) {
                            local_base.insert(r.section);
                        }
                        let call = iter.next().ok_or("missing TLSDESC_CALL")?;
                        let before = usize::try_from(r.offset)
                            .ok()
                            .and_then(|at| at.checked_sub(3))
                            .ok_or("invalid TLSDESC site")?;
                        // The compiler can schedule instructions here. No
                        // other relocation may intervene. Every byte between
                        // the LEA field and the call is checked unchanged.
                        let opcode = usize::try_from(call.offset)
                            .ok()
                            .and_then(|at| code.data.get(at..))
                            .and_then(|s| s.get(..2));
                        if (call.kind, call.symbol, call.section, call.addend)
                            != (elf::R_X86_64_TLSDESC_CALL, r.symbol, r.section, 0)
                            || r.offset.checked_add(4).is_none_or(|end| call.offset < end)
                            || !code.data.get(before..).is_some_and(|s| s.starts_with(&[0x48, 0x8d, 5]))
                            || opcode != Some(&[0xff, 0x10][..])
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

// A GD argument contains a module number and an offset, relocated
// independently but necessarily from the same symbol. An LD argument
// uses this DSO's module number and an initially zero, unrelocated offset.
fn module_slots(
    view: &mut dynamic::Tables<'_>,
    header: Section<'_>,
    got: Section<'_>,
    limit: u64,
    plt: u64,
) -> Result<Slots, ReadError> {
    let rela = view.section(b".rela.dyn").ok_or("missing TLS module records")?;
    let jumps = view.section(b".rela.plt").ok_or("missing TLS helper relocation")?;
    if header.addr + 24 != limit || got.size == 0 || !got.size.is_multiple_of(16) {
        return Err("wrong TLS module table dimensions".into());
    }
    view.tags.require(elf::DT_PLTGOT, header.addr)?;
    view.tags.require(elf::DT_JMPREL, jumps.addr)?;
    view.tags.require(elf::DT_PLTRELSZ, 24)?;
    view.tags.require(elf::DT_PLTREL, u64::from(elf::DT_RELA))?;
    view.tags.require(elf::DT_RELA, rela.addr)?;
    view.tags.require(elf::DT_RELASZ, rela.size)?;
    view.tags.require(elf::DT_RELAENT, 24)?;
    pairs(got, rela, plt, None)
}

fn pairs(got: Section<'_>, rela: Section<'_>, plt: u64, early: Option<&[u8; 24]>) -> Result<Slots, ReadError> {
    let mut records = BTreeMap::new();
    for row in rela.data.as_chunks::<24>().0.iter().chain(early) {
        let info = long(&row[8..]);
        if long(&row[16..]) != 0 || records.insert(long(row), (info as u32, (info >> 32) as usize)).is_some() {
            return Err("invalid or duplicate TLS module relocation".into());
        }
    }
    let mut entries = BTreeMap::new();
    for slot in (got.addr..got.addr + got.size).step_by(16) {
        let Some((elf::R_X86_64_DTPMOD64, row)) = records.remove(&slot) else {
            return Err("missing TLS module number".into());
        };
        let offset = records.remove(&(slot + 8));
        if offset != (row != 0).then_some((elf::R_X86_64_DTPOFF64, row)) || entries.insert((row, 0), slot).is_some() {
            return Err("mismatched TLS module and offset".into());
        }
    }
    if !records.is_empty() {
        return Err("unexplained TLS module relocation".into());
    }
    Ok(Slots {
        localized: false,
        descriptor: false,
        helper: Some(plt),
        writes: rela.data.len() / 24 + 1 + usize::from(early.is_some()),
        entries,
    })
}
