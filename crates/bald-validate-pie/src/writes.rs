//! Reconcile all x86-64 loader destinations after each profile has proved
//! the owner and value of every row. Distinct start addresses alone do
//! not imply disjoint writes (unaligned pointers, TLS descriptors, COPY).
use crate::{expand, word};
use bald_validate_elf::{Elf, ReadError, Segment, dynamic::Tables};
use object::elf;
use std::ops::Range;

fn interval(start: u64, size: u64) -> Result<Range<u64>, ReadError> {
    if size == 0 {
        return Err("empty loader write".into());
    }
    Ok(start..start.checked_add(size).ok_or("loader range overflow")?)
}

fn size(kind: u32, symbol: usize, symbols: &[[u8; 24]]) -> Result<u64, ReadError> {
    match kind {
        elf::R_X86_64_COPY => Ok(word(&symbols.get(symbol).ok_or("invalid COPY symbol")?[16..])),
        elf::R_X86_64_TLSDESC => Ok(16),
        elf::R_X86_64_SIZE32 => Ok(4),
        elf::R_X86_64_SIZE64
        | elf::R_X86_64_64
        | elf::R_X86_64_GLOB_DAT
        | elf::R_X86_64_JUMP_SLOT
        | elf::R_X86_64_RELATIVE
        | elf::R_X86_64_IRELATIVE
        | elf::R_X86_64_DTPMOD64
        | elf::R_X86_64_DTPOFF64
        | elf::R_X86_64_TPOFF64 => Ok(8),
        _ => Err(ReadError::Unsupported(format!("unclassified loader write type {kind}"))),
    }
}

// The mapping pass has established disjoint PT_LOADs. Requiring containment
// in one writable mapping excludes holes, straddles and text relocations.
struct Writes {
    writable: Vec<Range<u64>>,
    protected: Option<Range<u64>>,
    ranges: Vec<Range<u64>>,
}

impl Writes {
    fn new(segments: &[Segment]) -> Result<Self, ReadError> {
        let mut writes = Self { writable: vec![], protected: None, ranges: vec![] };
        for p in segments {
            if p.kind == elf::PT_LOAD && p.flags == elf::PF_W | elf::PF_R && p.memsz != 0 {
                writes.writable.push(interval(p.vaddr, p.memsz)?);
            } else if p.kind == elf::PT_GNU_RELRO {
                // glibc protects whole pages, rounding both endpoints down.
                let bytes = interval(p.vaddr, p.memsz)?;
                let page = |va: u64| va & !4095;
                writes.protected = Some(page(bytes.start)..page(bytes.end));
            }
        }
        Ok(writes)
    }

    fn insert(&mut self, at: u64, width: u64, jump_now: Option<bool>) -> Result<(), ReadError> {
        let bytes = interval(at, width)?;
        if !self.writable.iter().any(|load| load.start <= at && bytes.end <= load.end) {
            return Err(format!("loader write {bytes:#x?} outside writable PT_LOAD").into());
        }
        if let Some(now) = jump_now {
            let protected = self.protected.as_ref().is_some_and(|ro| {
                if now { ro.start <= at && bytes.end <= ro.end } else { at < ro.end && ro.start < bytes.end }
            });
            if protected != now {
                return Err(format!("JUMP_SLOT at {at:#x} disagrees with RELRO protection").into());
            }
        }
        self.ranges.push(bytes);
        Ok(())
    }

    fn rela(&mut self, rows: &[[u8; 24]], symbols: &[[u8; 24]], now: bool) -> Result<(), ReadError> {
        for row in rows {
            if *row == [0; 24] {
                // Reserved R_NONE from eliminating a TLS helper.
                continue;
            }
            let info = word(&row[8..]);
            let kind = info as u32;
            let width = size(kind, (info >> 32) as usize, symbols)?;
            self.insert(word(row), width, (kind == elf::R_X86_64_JUMP_SLOT).then_some(now))?;
        }
        Ok(())
    }

    fn finish(mut self) -> Result<(), ReadError> {
        self.ranges.sort_unstable_by_key(|r| r.start);
        for pair in self.ranges.windows(2) {
            if pair[0].end > pair[1].start {
                return Err(
                    format!("overlapping loader writes at {:#x} and {:#x}", pair[0].start, pair[1].start).into()
                );
            }
        }
        Ok(())
    }
}

/// Call after validating the mapping, table bounds, input-derived sites
/// and addends. In particular, RELR expansion has already been bounded
/// by the input set. The count excludes implicit resolver setup.
pub fn check(image: &Elf<'_>, view: &Tables<'_>, now: bool) -> Result<usize, ReadError> {
    let mut writes = Writes::new(&image.segments)?;
    for name in [b".rela.dyn", b".rela.plt"] {
        if let Some(table) = view.section(name) {
            writes.rela(table.data.as_chunks::<24>().0, view.symbols.data.as_chunks::<24>().0, now)?;
        }
    }
    if let Some(table) = view.section(b".relr.dyn") {
        expand(table.data, |at| writes.insert(at, 8, None))?;
    }
    let count = writes.ranges.len();
    if !now && view.section(b".rela.plt").is_some() {
        let header = view.section(b".got.plt").ok_or("missing lazy resolver prefix")?;
        // link_map and runtime resolver are installed before RELRO.
        writes.insert(header.addr.checked_add(8).ok_or("GOT header overflow")?, 16, None)?;
    }
    writes.finish()?;
    Ok(count)
}

/// Bind the exact width, relocation type and addend of each requested
/// dynamic data write. Only pointer cells require natural alignment.
pub fn import(
    cells: &mut std::collections::BTreeMap<u64, (usize, i64, u32)>,
    source: &bald_validate_elf::Section<'_>,
    symbol: &bald_validate_elf::Symbol<'_>,
    base: u64,
    r: &bald_validate_elf::Rela,
    row: usize,
) -> Result<(), ReadError> {
    let name =
        source.name.strip_prefix(b".data.rel.local.DW.ref.").or_else(|| source.name.strip_prefix(b".data.DW.ref."));
    if name.is_some_and(|n| n != symbol.name || source.data != [0; 8] || r.addend != 0 || r.kind != elf::R_X86_64_64) {
        return Err("invalid imported DW.ref cell".into());
    }
    let place = base.checked_add(r.offset).ok_or("imported pointer address overflow")?;
    let width = match r.kind {
        elf::R_X86_64_SIZE32 => 4,
        elf::R_X86_64_SIZE64 => 8,
        elf::R_X86_64_64 if place.is_multiple_of(8) => 8,
        _ => return Err("invalid imported pointer".into()),
    };
    if r.offset.checked_add(width).is_none_or(|end| end > source.size)
        || cells.insert(place, (row, r.addend, r.kind)).is_some()
    {
        return Err("invalid or duplicate imported pointer".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mappings() -> Writes {
        let load = Segment {
            kind: elf::PT_LOAD,
            flags: 6,
            offset: 0,
            vaddr: 0x1200,
            filesz: 0x800,
            memsz: 0x1000,
            align: 4096,
        };
        Writes::new(&[
            load,
            Segment { kind: elf::PT_GNU_RELRO, flags: 4, memsz: 0xe00, ..load },
            Segment { flags: 5, vaddr: 0x3000, ..load },
        ])
        .unwrap()
    }

    fn row(at: u64, kind: u32) -> [u8; 24] {
        let mut row = [0; 24];
        row[..8].copy_from_slice(&at.to_le_bytes());
        row[8..12].copy_from_slice(&kind.to_le_bytes());
        row[12] = 1;
        row
    }

    #[test]
    fn descriptor_copy_and_bitmap_claim_every_destination_byte() {
        let mut symbols = [[0; 24]; 2];
        symbols[1][16] = 19;
        let check = |copy, descriptor, got, jump| -> Result<(), ReadError> {
            let mut writes = mappings();
            let rela = [row(copy, elf::R_X86_64_COPY), row(got, elf::R_X86_64_GLOB_DAT), [0; 24]];
            let plt = [row(descriptor, elf::R_X86_64_TLSDESC), row(jump, elf::R_X86_64_JUMP_SLOT)];
            writes.rela(&rela, &symbols, false)?;
            writes.rela(&plt, &symbols, false)?;
            let relr = [0x2020_u64.to_le_bytes(), 3_u64.to_le_bytes()].concat();
            expand(&relr, |at| writes.insert(at, 8, None))?;
            writes.finish()
        };
        assert!(check(0x2030, 0x2010, 0x2008, 0x2000).is_ok());
        for (copy, desc, got, jump) in [
            (0x2030, 0x2010, 0x2008, 0x2042), // last COPY byte
            (0x2030, 0x2010, 0x2018, 0x2000), // high descriptor word
            (0x2030, 0x2010, 0x2008, 0x2008), // exact alias
            (0x202f, 0x2010, 0x2008, 0x2000), // bitmap site
            (0x2030, 0x2012, 0x2008, 0x2000), // explicit RELR site
        ] {
            assert!(check(copy, desc, got, jump).unwrap_err().to_string().contains("overlapping"));
        }
    }

    #[test]
    fn jump_slots_match_write_timing_and_load_limits() {
        for (at, now, legal) in [
            (0x1ff8, true, true),
            (0x1ff8, false, false),
            (0x1ffc, true, false),
            (0x1ffc, false, false),
            (0x2000, true, false),
            (0x2000, false, true),
            (0x21f8, false, true),
            (0x21f9, false, false),
            (0x3000, false, false),
            (u64::MAX, false, false),
        ] {
            assert_eq!(mappings().insert(at, 8, Some(now)).is_ok(), legal, "at {at:#x} now={now}");
        }
    }
}
