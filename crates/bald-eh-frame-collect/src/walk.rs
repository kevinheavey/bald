//! The walk over the records of one input section.

use super::{CachedCie, CieIndex, Found, Rec, RecKind, RecordIndex, cie_error, retain_live_cies};
use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_eh_frame_pc_begin::{empty_range, range_extent};
use bald_eh_frame_read::augmentation::{AugmentationScan, fde_encoding};
use bald_eh_frame_read::{Entry, Records};
use bald_eh_frame_runs::{cies, live, relocs};
use bald_elf_abi::Rela;
use bald_error::implementation::{integer_context as integer, missing, missing_message};
use rustc_hash::FxHashMap;

/// What the walk asks about a section. Its relocations go by their row.
pub trait Input: live::Targets + relocs::Offsets {
    /// What two CIEs share if one can stand for the other.
    type Key;
    fn data(&self) -> &[u8];
    fn rela(&self, row: usize) -> Rela;
    fn undefined(&self, symbol: u32) -> bool;
    /// Whether this local symbol belongs to a section without bytes.
    fn empty(&self, symbol: u32) -> bool;
    /// Fetch what the records after `row` will read.
    fn prefetch(&self, row: usize);
    /// The key of the CIE from `start` to `end`, which holds the relocations from `first` to `last`.
    fn key(&self, start: usize, end: usize, first: usize, last: usize) -> Result<Self::Key>;
}

/// An FDE that stays, with its relocations from `first` to `last`.
pub struct Fde {
    pub pc_start: usize,
    pub pc_enc: u8,
    pub converted: bool,
    pub pc_rela: Option<Rela>,
    pub first: usize,
    pub last: usize,
    pub extent: Option<u64>,
}
pub trait Observer {
    fn fde(&mut self, fde: Fde);
}
impl Observer for () {
    #[inline(always)]
    fn fde(&mut self, _: Fde) {}
}

#[derive(Clone, Copy)]
pub struct Format {
    pub elf32: bool,
    pub big_endian: bool,
    pub first_global: usize,
}

pub struct Walked<K> {
    pub records: Vec<Rec>,
    pub keys: Vec<K>,
    /// The relocations inside the records.
    pub rows: usize,
}

struct LocalCies<'a> {
    records: &'a [Rec],
    at: &'a FxHashMap<u32, RecordIndex>,
}
impl cies::Table<CachedCie> for LocalCies<'_> {
    #[inline]
    fn find(&self, offset: u32) -> Option<CachedCie> {
        let &record = self.at.get(&offset)?;
        let cie = &self.records[record.0 as usize];
        Some(CachedCie { key: cie.payload, encoding: cie.pc_enc, relative: cie.kind == RecKind::RelativeCie })
    }
}

#[inline(always)]
fn cie_at(
    near: &cies::Near<CachedCie>,
    records: &[Rec],
    at: &FxHashMap<u32, RecordIndex>,
    offset: u32,
) -> Option<CachedCie> {
    near.find(&LocalCies { records, at }, offset)
}

struct Span {
    start: usize,
    end: usize,
    id: u64,
}

/// The next record. The section also ends at a terminator as in crtend: we emit our own, and ld ignores what follows one too.
#[inline(always)]
fn step(entries: &mut Records<'_>) -> Result<Option<Span>> {
    let Some(entry) = entries.next() else {
        return Ok(None);
    };
    let Entry::Record(record) = entry? else {
        return Ok(None);
    };
    if record.format() != bald_eh_frame_read::Format::Dwarf32 {
        return Err(bald_error::unsupported("64-bit DWARF .eh_frame records are not supported"));
    }
    Ok(Some(Span { start: record.offset(), end: record.end(), id: record.id() }))
}

#[cold]
fn bad_pointer(pos: usize) -> anyhow::Error {
    missing_message(format!("FDE at {pos}: bad CIE pointer"))
}

#[cold]
fn no_cie(pos: usize, offset: u64) -> anyhow::Error {
    missing_message(format!("FDE at {pos}: CIE not found at offset {offset}"))
}

/// Whether some relocation from `first` to `last` applies at `start` or later, but before `end`.
#[inline]
fn relocated<I: Input>(input: &I, first: usize, last: usize, start: u64, end: u64) -> bool {
    let mut row = first;
    while row < last {
        let rela = input.rela(row);
        if rela.rtype() != 0 && rela.r_offset >= start && rela.r_offset < end {
            return true;
        }
        row += 1;
    }
    false
}

/// Whether a relocation computes the size of this FDE's code, and the zero there stands for it: RISC-V has ADD/SUB pairs.
#[inline]
fn placeholder<I: Input>(input: &I, pos: usize, pc_enc: u8, elf32: bool, first: usize, last: usize) -> bool {
    let width = match pc_enc & 15 {
        0 | 8 if elf32 => 4,
        2 | 10 => 2,
        3 | 11 => 4,
        _ => 8,
    };
    let range = pos + 8 + width;
    relocated(input, first, last, range as u64, (range + width) as u64)
}

/// The first relocation from `first` to `last` that applies at `offset`.
#[inline]
fn at_offset<I: Input>(input: &I, first: usize, last: usize, offset: usize) -> Option<Rela> {
    let mut row = first;
    while row < last {
        let rela = input.rela(row);
        if rela.r_offset as usize == offset {
            return Some(rela);
        }
        row += 1;
    }
    None
}

/// The encoding of the code addresses in the FDEs of this CIE, and whether they are converted to it.
#[inline(always)]
fn pointers(
    bytes: &[u8],
    format: Format,
    policy: bald_eh_frame_policy::Policy,
    found: &mut Found,
) -> Result<(u8, bool)> {
    let absptr = if format.elf32 { 4 } else { 8 };
    let scan = if policy.lld { AugmentationScan::UntilFirstR } else { AugmentationScan::All };
    let raw = match fde_encoding(bytes, absptr, scan) {
        Ok(encoding) => encoding,
        // Without a header ld.lld accepts unknown augmentations (g++ 2.95's "eh").
        // Leave the range unknown and keep checking record boundaries and relocations.
        Err(_) if policy.lld && (!policy.header || policy.implied) => {
            // No table can index the records of such a CIE.
            found.opaque |= policy.header;
            bald_eh_frame_pc_begin::DW_EH_PE_OMIT
        }
        Err(e) => return Err(cie_error(e)),
    };
    let native =
        matches!(raw & 15, 0 | 8) || if format.elf32 { matches!(raw & 15, 3 | 11) } else { matches!(raw & 15, 4 | 12) };
    let relative = policy.pic && !policy.lld && raw & 0x70 == 0 && native;
    found.relative |= relative;
    let pc_enc = if !relative {
        raw
    } else if raw & 0x7f == 0 {
        (raw & 0x80) | if format.elf32 { 0x1b } else { 0x1c }
    } else {
        raw | 0x10
    };
    Ok((pc_enc, relative))
}

/// The size of an FDE's code, if an empty FDE goes. GNU ld drops those, and so does LLD with a header, whose row may name
/// one (gold PR 19735).
#[inline(always)]
fn extent(data: &[u8], pos: usize, pc_enc: u8, format: Format, policy: bald_eh_frame_policy::Policy) -> Option<u64> {
    if policy.lld && !policy.header {
        return None;
    }
    range_extent(data, pos, pc_enc, format.elf32, format.big_endian)
}

/// Whether an FDE goes because it describes no code.
#[inline(always)]
fn empty<I: Input>(
    input: &I,
    extent: Option<u64>,
    pos: usize,
    pc_enc: u8,
    elf32: bool,
    first: usize,
    last: usize,
) -> bool {
    extent == Some(0) && !placeholder(input, pos, pc_enc, elf32, first, last)
}

/// Whether the link keeps the function that this relocation of an FDE names.
#[inline(always)]
fn stays<I: Input>(
    input: &I,
    live: &mut live::Last,
    rela: Rela,
    format: Format,
    policy: bald_eh_frame_policy::Policy,
) -> bool {
    if rela.rtype() == 0 && input.undefined(rela.sym()) {
        return false;
    }
    live.keeps(input, rela.sym(), format.first_global, policy.lld)
}

/// Whether the function has no bytes, as far as this record and the usual local section symbol tell: that flags the link for
/// `aliased_fdes`. With a header, LLD already reserves its estimated table.
#[inline(always)]
fn without_code<I: Input>(input: &I, data: &[u8], pos: usize, pc_enc: u8, rela: Rela, format: Format) -> bool {
    empty_range(data, pos, pc_enc, format.elf32)
        || (rela.sym() as usize) < format.first_global && input.empty(rela.sym())
}

/// Drop what is left without a use after some FDE went.
fn prune<K>(records: &mut Vec<Rec>, keys: &mut Vec<K>, policy: bald_eh_frame_policy::Policy) {
    if records.iter().all(Rec::is_cie) {
        records.clear();
        keys.clear();
    } else if !policy.lld && keys.len() > 1 {
        retain_live_cies(records, keys);
    }
}

/// The records that stay. `None` if the relocations are not in order of offset.
pub fn records<I: Input, O: Observer>(
    input: &I,
    observer: &mut O,
    format: Format,
    policy: bald_eh_frame_policy::Policy,
    found: &mut Found,
) -> Result<Option<Walked<I::Key>>> {
    let data = input.data();
    found.cfi |= !policy.lld && data.len() > 8;
    // The end of the records walked so far. In offset order, every
    // relocation below it has been consumed.
    let mut walked_end = 0usize;
    // Records average ~32 bytes; one allocation covers most sections.
    let mut out: Vec<Rec> = Vec::with_capacity(data.len() / 32 + 1);
    let mut keys: Vec<I::Key> = Vec::new();
    // Validate every CIE once, including those no live FDE references.
    // A record index reuses both the encoding and CIE ordinal already stored
    // in `out`. The (u32, u32) hash entry is no larger than (u32, u8).
    let mut local_cies: FxHashMap<u32, RecordIndex> = FxHashMap::default();
    let mut near = cies::Near { first: None, last: None };
    // Both streams are ordered by section offset. Consume the relocation
    // stream once instead of binary-searching the whole table for every CIE
    // and FDE; a large Rust object can have thousands of each.
    let mut next_rela = 0;
    let mut live_target = live::Last::default();
    let mut dropped_fde = false;
    let mut entries = bald_eh_frame_read::records(data, if format.big_endian { Endian::Big } else { Endian::Little });
    while let Some(Span { start: pos, end, id }) = step(&mut entries)? {
        let in_off = u32::try_from(pos).map_err(|e| integer(e, ".eh_frame record offset does not fit u32"))?;
        let record_len =
            u32::try_from(end - pos).map_err(|e| integer(e, ".eh_frame record length does not fit u32"))?;
        let cie_ptr = u32::try_from(id).map_err(|e| integer(e, ".eh_frame record id exceeds u32"))?;
        // Checked records are contiguous, and the previous iteration consumed
        // every relocation below its end (which is this record's start).
        let record_rela_start = next_rela;
        next_rela = relocs::inside(input, next_rela, pos, end);
        walked_end = end;
        // An FDE's pc_begin target symbol, and then its section's placement,
        // are scattered reads: fetch them for the records ahead.
        input.prefetch(next_rela);
        if cie_ptr == 0 {
            let (pc_enc, relative) = pointers(&data[pos..end], format, policy, found)?;
            // CIE: dedup by content + resolved relocation targets.
            let key = input.key(pos, end, record_rela_start, next_rela)?;
            let key_index = CieIndex(u32::try_from(keys.len()).map_err(|e| integer(e, "too many CIE records"))?);
            keys.push(key);
            let record_index = u32::try_from(out.len()).map_err(|e| integer(e, "too many .eh_frame records"))?;
            out.push(Rec {
                in_off,
                len: record_len,
                payload: key_index,
                pc_enc,
                kind: if relative { RecKind::RelativeCie } else { RecKind::Cie },
            });
            local_cies.insert(in_off, RecordIndex(record_index));
            near.add(in_off, CachedCie { key: key_index, encoding: pc_enc, relative });
        } else {
            // FDE: find its CIE (cie_ptr counts back from the field at pos+4).
            let Some(cie_off) = cies::owner(in_off, cie_ptr) else {
                return Err(bad_pointer(pos));
            };
            let cie_off_u32 = u32::try_from(cie_off).map_err(|e| integer(e, ".eh_frame CIE offset exceeds u32"))?;
            let Some(CachedCie { key: cie_index, encoding: pc_enc, relative: converted }) =
                cie_at(&near, &out, &local_cies, cie_off_u32)
            else {
                return Err(no_cie(pos, cie_off));
            };
            let extent = extent(data, pos, pc_enc, format, policy);
            if empty(input, extent, pos, pc_enc, format.elf32, record_rela_start, next_rela) {
                dropped_fde = true;
                continue;
            }
            // Drop FDEs whose function landed in a discarded section.
            let pc_start = pos.checked_add(8).ok_or_else(|| missing("FDE pc_begin offset overflows usize"))?;
            let pc_rela = at_offset(input, record_rela_start, next_rela, pc_start);
            if let Some(r) = pc_rela {
                if !stays(input, &mut live_target, r, format, policy) {
                    dropped_fde = true;
                    continue;
                }
                found.empty_target = found.empty_target
                    || policy.lld && !policy.header && without_code(input, data, pos, pc_enc, r, format);
            } else if policy.lld {
                continue;
            }
            observer.fde(Fde {
                pc_start,
                pc_enc,
                converted,
                pc_rela,
                first: record_rela_start,
                last: next_rela,
                extent,
            });
            out.push(Rec { in_off, len: record_len, payload: cie_index, pc_enc, kind: RecKind::Fde });
        }
    }
    // Anything left must lie past the records (after a terminator), in
    // order; else the table was out of order.
    if !relocs::ordered_after(input, next_rela, walked_end) {
        return Ok(None);
    }
    found.cfi |= !out.is_empty();
    if dropped_fde {
        prune(&mut out, &mut keys, policy);
    }
    Ok(Some(Walked { records: out, keys, rows: next_rela }))
}
