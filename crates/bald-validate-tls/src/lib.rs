//! AMD64 TLS templates and executable variant-II offsets.
//!
//! The ordinary byte checker handles initialized contributions (including
//! relocated pointers). Here we derive the TLS template and account for
//! padding, the separate zero-filled extent, and thread-pointer offsets.
#![forbid(unsafe_code)]

pub mod shared;

use bald_validate_elf::ReadError::{Malformed, Unsupported};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use bald_validate_placement::Location;
use std::collections::{BTreeMap, BTreeSet};

type Input = (usize, usize);
const TLS: u64 = 0x400;
const PT_TLS: u32 = 7;

pub fn is_tls(s: &Section<'_>) -> bool {
    s.flags & TLS != 0
}

pub fn generated(name: &[u8]) -> bool {
    matches!(name, b".tdata" | b".tbss")
}

pub fn is_tpoff(kind: u32) -> bool {
    matches!(kind, 18 | 23) // R_X86_64_TPOFF64, R_X86_64_TPOFF32
}

#[derive(Clone, Copy, Debug)]
pub struct Module {
    /// Output STT_TLS values are relative to the template, unlike ordinary virtual addresses.
    pub base: u64,
    end: u64,
    thread_pointer: Option<u64>,
}

impl Module {
    /// S - TP, for use by the normal signed field checker, which handles A.
    /// The caller checks that the binding is a defined TLS symbol, not an
    /// ordinary variable coincidentally at the same virtual address as .tbss.
    pub fn tpoff(&self, address: u64, r: &Rela) -> Result<u64, ReadError> {
        if !is_tpoff(r.kind) || !(self.base..self.end).contains(&address) {
            return Err(Unsupported("expected a local-exec reference within the TLS module".into()));
        }
        let tp = self.thread_pointer.ok_or_else(|| Unsupported("fixed offset in a dynamic TLS module".into()))?;
        Self::checked(i128::from(address) - i128::from(tp), r)
    }

    /// TLSLD replaces the helper with TP minus a driver-dependent
    /// bias. DTPOFF32 must then add S - TP + bias, using the same module.
    pub fn local_dynamic(&self, address: u64, module_relative: bool, r: &Rela) -> Result<u64, ReadError> {
        if !(self.base..self.end).contains(&address) {
            return Err(Unsupported("TLSLD reference outside the module".into()));
        }
        let tp = self.thread_pointer.ok_or_else(|| Unsupported("nonstatic TLSLD module".into()))?;
        let origin = if module_relative { self.base } else { tp };
        let (offset, addend) = match r.kind {
            17 => return Ok(address.wrapping_sub(origin)),
            20 => (i128::from(tp - origin), 0),
            21 => (i128::from(address) - i128::from(origin), r.addend),
            _ => return Err(Unsupported("expected TLSLD or DTPOFF".into())),
        };
        Self::checked(offset, &Rela { kind: 23, addend, ..*r })
    }

    /// The GNU static relocation uses S = 0 for an unresolved weak TLS
    /// symbol. LLD instead substitutes zero for the displacement itself.
    /// Both conventions still apply the field addend and signed range.
    pub fn weak_tpoff(module: Option<&Self>, lld: bool, r: &Rela) -> Result<u64, ReadError> {
        if !is_tpoff(r.kind) {
            return Err(Unsupported("expected a weak TLS offset".into()));
        }
        let tp = match module {
            None => 0,
            Some(m) => m.thread_pointer.ok_or_else(|| Unsupported("weak offset in a dynamic TLS module".into()))?,
        };
        Self::checked(if lld { 0 } else { -i128::from(tp) }, r)
    }

    fn checked(offset: i128, r: &Rela) -> Result<u64, ReadError> {
        let value = offset + i128::from(r.addend);
        if i64::try_from(value).is_err() || r.kind == 23 && i32::try_from(value).is_err() {
            return Err(Malformed(format!("TPOFF field overflow at {:#x}", r.offset)));
        }
        Ok(offset as u64)
    }
}

#[derive(Default)]
struct Part {
    len: u64,
    align: u64,
    contributions: Vec<(Input, u64, u64)>,
}

impl Part {
    fn append(&mut self, id: Input, s: &Section<'_>) -> Result<(), ReadError> {
        // COMDAT membership has already been validated and discarded copies removed.
        if s.flags & !u64::from(object::elf::SHF_GROUP) != TLS | 3
            || s.size == 0
            || !s.align.is_power_of_two()
            || s.entsize != 0
            || s.link != 0
            || s.info != 0
        {
            return Err(Unsupported(format!("input TLS metadata at {id:?}")));
        }
        self.align = self.align.max(s.align);
        let offset = self.len.checked_next_multiple_of(s.align).ok_or("TLS alignment overflow")?;
        self.len = offset.checked_add(s.size).ok_or("TLS extent overflow")?;
        self.contributions.push((id, offset, self.len));
        Ok(())
    }

    fn place(
        &self,
        output: Option<(usize, &Section<'_>)>,
        base: u64,
        file_offset: u64,
        max_align: u64,
        locations: &mut BTreeMap<Input, Location>,
    ) -> Result<(), ReadError> {
        let Some((index, s)) = output else {
            return if self.len == 0 { Ok(()) } else { Err("missing TLS section".into()) };
        };
        // GNU ld can raise the first section's alignment to that of the whole module.
        if self.len == 0
            || s.size != self.len
            || s.addr != base
            || s.offset != file_offset
            || (s.align != self.align && s.align != max_align)
        {
            return Err(Malformed(format!("wrong TLS layout for section {index}")));
        }
        let mut cursor = 0;
        for &(id, start, end) in &self.contributions {
            if s.kind == 1 && s.data[cursor as usize..start as usize].iter().any(|&b| b != 0) {
                return Err("unexplained bytes in TLS padding".into());
            }
            if locations.insert(id, Location { output: index, address: base + start }).is_some() {
                return Err("duplicate TLS placement".into());
            }
            cursor = end;
        }
        Ok(())
    }
}

/// Derive the section offsets in input order. The zero-filled tail may
/// overlap ordinary output sections since .tbss occupies no PT_LOAD space.
pub fn locate(
    objects: &[Elf<'_>],
    out: &Elf<'_>,
    dead: &BTreeSet<Input>,
    locations: &mut BTreeMap<Input, Location>,
) -> Result<Option<Module>, ReadError> {
    let mut initialized = Part::default();
    let mut zero = Part::default();
    for (file, obj) in objects.iter().enumerate() {
        for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| is_tls(s)) {
            let id = (file, index);
            if dead.contains(&id) {
                continue;
            }
            let part = match s.kind {
                1 if s.name == b".tdata" || s.name.starts_with(b".tdata.") => &mut initialized,
                8 if s.name == b".tbss" || s.name.starts_with(b".tbss.") => &mut zero,
                _ => return Err(Unsupported(format!("input TLS section {id:?}"))),
            };
            part.append(id, s)?;
        }
    }

    let mut tdata = None;
    let mut tbss = None;
    for (index, s) in out.sections.iter().enumerate().filter(|(_, s)| is_tls(s) || generated(s.name)) {
        if s.flags != TLS | 3 || s.entsize != 0 || s.link != 0 || s.info != 0 {
            return Err("invalid output TLS section".into());
        }
        match (s.name, s.kind) {
            (b".tdata", 1) if tdata.is_none() && s.data.len() as u64 == s.size => tdata = Some((index, s)),
            (b".tbss", 8) if tbss.is_none() && s.data.is_empty() => tbss = Some((index, s)),
            _ => return Err("unexpected or repeated TLS section".into()),
        }
    }

    // As with ordinary BSS, a linker can align each file's block to
    // its strongest live member. Rebuild all offsets consistently.
    if tbss.is_some_and(|(_, s)| s.size != zero.len) {
        let prior = std::mem::take(&mut zero);
        for group in prior.contributions.chunk_by(|a, b| a.0.0 == b.0.0) {
            let rows = group.iter().map(|&(id, ..)| (id, &objects[id.0].sections[id.1]));
            let align = rows.clone().map(|(_, s)| s.align).max().unwrap_or(1);
            zero.len = zero.len.checked_next_multiple_of(align).ok_or("TLS alignment overflow")?;
            for (id, s) in rows {
                zero.append(id, s)?;
            }
        }
    }
    let mut segments = out.segments.iter().filter(|s| s.kind == PT_TLS);
    let segment = segments.next();
    if initialized.len == 0 && zero.len == 0 {
        if segment.is_some() || tdata.is_some() || tbss.is_some() {
            return Err("unexpected output TLS module".into());
        }
        return Ok(None);
    }
    let p = segment.ok_or("missing PT_TLS")?;
    let align = initialized.align.max(zero.align);
    let bss_start = initialized.len.checked_next_multiple_of(zero.align.max(1)).ok_or("TLS alignment overflow")?;
    let size = bss_start.checked_add(zero.len).ok_or("TLS module size overflow")?;
    if segments.next().is_some()
        || p.flags != 4
        || p.align != align
        || !p.vaddr.is_multiple_of(align)
        || !p.offset.is_multiple_of(align)
        || p.filesz != initialized.len
        || p.memsz != size
    {
        return Err("invalid PT_TLS".into());
    }
    let end = p.vaddr.checked_add(size).ok_or("TLS address overflow")?;
    // A DSO's offset relative to TP is assigned by the runtime. Only
    // the main executable (including a PIE) may use this fixed negative offset.
    let thread_pointer = if out.kind == 2 || out.kind == 3 && out.entry != 0 {
        Some(end.checked_next_multiple_of(align).ok_or("TLS thread pointer overflow")?)
    } else {
        None
    };
    initialized.place(tdata, p.vaddr, p.offset, align, locations)?;
    let offset = p.offset.checked_add(initialized.len).ok_or("TLS file offset overflow")?;
    zero.place(tbss, p.vaddr + bss_start, offset, zero.align, locations)?;
    Ok(Some(Module { base: p.vaddr, end, thread_pointer }))
}

#[cfg(test)]
mod tests {
    use super::{Module, ReadError, Rela};

    #[test]
    fn signed_offsets_include_the_addend_in_the_overflow_check() {
        let module = Module { base: 0x1000, end: 0x1003, thread_pointer: Some(0x1010) };
        let offset = |kind, addend| module.tpoff(0x1000, &Rela { section: 1, symbol: 1, kind, addend, offset: 4 });
        for (kind, min) in [(23, i64::from(i32::MIN)), (18, i64::MIN)] {
            assert_eq!(offset(kind, min + 16).unwrap() as i64, -16);
            assert!(matches!(offset(kind, min + 15), Err(ReadError::Malformed(_))));
        }
        assert!(matches!(offset(23, i64::from(i32::MAX) + 17), Err(ReadError::Malformed(_))));
        assert!(matches!(offset(22, 0), Err(ReadError::Unsupported(_)))); // GOTTPOFF needs its own proof
    }
}
