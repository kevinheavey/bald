pub mod ranges;
pub mod users;

use bald_eh_frame_read::{
    Entry, Format, Record,
    augmentation::{Cie, replacement_cie},
    entry_at,
};
use bald_elf_replace_elf::{Rela, u16_at, u32_at, u64_at};
use bald_failure::Failure;
use rustc_hash::FxHashMap;

const PCREL: u8 = 0x10;
const OMIT: u8 = 0xff;

/// An FDE's fields, as offsets in its section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fde {
    pub start: usize,
    pub end: usize,
    pub cie: usize,
    pub begin: usize,
    pub range: usize,
    pub encoding: u8,
    pub lsda: Option<(usize, u8)>,
}

/// Every CIE and FDE of a section, up to its terminator.
pub struct Frames<'a> {
    data: &'a [u8],
    cies: FxHashMap<usize, (usize, Cie)>,
    fdes: Vec<Fde>,
    /// Where the records end: a terminator, or the section's end.
    end: usize,
}

impl Frames<'_> {
    pub fn fdes(&self) -> &[Fde] {
        &self.fdes
    }
    pub fn end(&self) -> usize {
        self.end
    }
    /// Finish all reads before editing the underlying records in place.
    pub fn into_fdes(self) -> Vec<Fde> {
        self.fdes
    }
}

fn uleb(data: &[u8], at: &mut usize) -> Option<u64> {
    bald_binary_read::leb128::read_uleb128(data, at).ok()
}

/// The size of a value of `encoding`, for fixed-width encodings.
fn width(encoding: u8) -> Option<usize> {
    match encoding & 0x0f {
        0x00 | 0x04 | 0x0c => Some(8),
        0x02 | 0x0a => Some(2),
        0x03 | 0x0b => Some(4),
        _ => None,
    }
}

fn skip_encoded(data: &[u8], at: &mut usize, encoding: u8) -> Result<(), Failure> {
    match encoding & 0x0f {
        0x01 | 0x09 => {
            uleb(data, at).ok_or(Failure::Malformed)?;
            Ok(())
        }
        _ => {
            *at = at.checked_add(width(encoding).ok_or(Failure::Malformed)?).ok_or(Failure::DoesNotFit)?;
            (data.get(..*at).is_some()).then_some(()).ok_or(Failure::Malformed)
        }
    }
}

/// The raw signed value of a fixed-width field.
fn read(data: &[u8], at: usize, encoding: u8) -> Option<i64> {
    Some(match encoding & 0x0f {
        0x02 => i64::from(u16_at(data, at)?),
        0x0a => i64::from(u16_at(data, at)? as i16),
        0x03 => i64::from(u32_at(data, at)?),
        0x0b => i64::from(u32_at(data, at)? as i32),
        0x00 | 0x04 | 0x0c => u64_at(data, at)? as i64,
        _ => return None,
    })
}

/// Decode a single length-checked record at its original section offset.
fn parse_fde(data: &[u8], at: usize, end: usize, cie_at: usize, cie: Cie) -> Result<Fde, &'static str> {
    let begin = at + 8;
    let w = width(cie.fde).ok_or("an FDE address encoding is not fixed-width")?;
    if end - begin < 2 * w {
        return Err("an FDE is shorter than its address and range fields");
    }
    let range = begin + w;
    let mut after = range + w;
    let mut lsda = None;
    if cie.augmented {
        let length = usize::try_from(uleb(&data[..end], &mut after).ok_or("eh_frame truncated")?)
            .map_err(|_| "an FDE augmentation length exceeds usize")?;
        if length > end - after {
            return Err("an FDE augmentation exceeds its record");
        }
        let aug_end = after + length;
        if let Some(encoding) = cie.lsda.filter(|&e| e != OMIT && length > 0) {
            let mut stop = after;
            skip_encoded(&data[..aug_end], &mut stop, encoding).map_err(|_| "an FDE LSDA exceeds its augmentation")?;
            lsda = Some((after, encoding));
        }
    }
    Ok(Fde { start: at, end, cie: cie_at, begin, range, encoding: cie.fde, lsda })
}

/// The records of `data`, an `.eh_frame` section.
pub fn parse(data: &[u8]) -> Result<Frames<'_>, String> {
    let mut cies = FxHashMap::default();
    let mut last_cie = None;
    // A debug image has half a million records: growing the list copied it
    // over and over.
    let mut fdes = Vec::with_capacity(data.len() / 16);
    let mut at = 0;
    while at + 4 <= data.len() {
        let entry = entry_at(data, at).ok_or("eh_frame truncated")?.map_err(|error| error.to_string())?;
        let Entry::Record(record) = entry else { break };
        if record.format() != Format::Dwarf32 {
            return Err("64-bit eh_frame records are not re-placed".into());
        }
        let end = record.end();
        if record.is_cie() {
            // `replacement_cie` takes any version. A full link refuses those that it does not
            // know, and as ld.lld version 4 as well, which assemblers do not write here.
            if !matches!(record.bytes().get(8), Some(1 | 3)) {
                return Err("a CIE version needs a full link".into());
            }
            let cie = replacement_cie(record.bytes()).map_err(|_| "an unsupported CIE")?;
            cies.insert(at, (end, cie));
            last_cie = Some((at, cie));
        } else {
            let cie_at = record.id_offset().checked_sub(record.id() as usize).ok_or("an FDE names no CIE")?;
            let cie = match last_cie {
                Some((offset, cie)) if offset == cie_at => cie,
                _ => {
                    let cie = cies.get(&cie_at).ok_or("an FDE precedes its CIE")?.1;
                    last_cie = Some((cie_at, cie));
                    cie
                }
            };
            fdes.push(parse_fde(data, at, end, cie_at, cie)?);
        }
        at = end;
    }
    Ok(Frames { data, cies, fdes, end: at })
}

/// Where the records of `data`, an `.eh_frame` section, end: at their
/// terminator, or with the section. Their lengths alone are read.
pub fn end(data: &[u8]) -> Option<usize> {
    let mut at = 0;
    while at + 4 <= data.len() {
        match u32_at(data, at)? as usize {
            0 => return Some(at),
            length if length < 4 || length == 0xffff_ffff || length > data.len() - at - 4 => return None,
            length => at += 4 + length,
        }
    }
    (at == data.len()).then_some(at)
}

/// The FDE at `at` of `data`, an `.eh_frame` section, read with its CIE
/// alone: a patch of a large image looks at a handful of its records.
pub fn fde_at(data: &[u8], at: usize) -> Option<Fde> {
    let fde = record_at(data, at)?;
    let cie_at = fde.id_offset().checked_sub(fde.id() as usize)?;
    let cie = record_at(data, cie_at)?;
    if !fde.is_fde() || !cie.is_cie() || cie.end() > at {
        return None;
    }
    parse_fde(data, at, fde.end(), cie_at, replacement_cie(cie.bytes()).ok()?).ok()
}

fn record_at(data: &[u8], at: usize) -> Option<Record<'_>> {
    match entry_at(data, at)?.ok()? {
        Entry::Record(record) => (record.format() == Format::Dwarf32).then_some(record),
        Entry::Terminator { .. } => None,
    }
}

/// The parsed section loaded at `to` instead of `from`: every
/// PC-relative field adjusted so that it names what it did.
pub fn moved(frames: &Frames<'_>, from: u64, to: u64) -> Option<Vec<u8>> {
    move_records(
        frames.data,
        frames.cies.iter().filter_map(|(&start, (_, cie))| cie.personality.map(|(offset, enc)| (start + offset, enc))),
        &frames.fdes,
        from,
        to,
    )
}

fn move_records(
    data: &[u8],
    personalities: impl Iterator<Item = (usize, u8)>,
    fdes: &[Fde],
    from: u64,
    to: u64,
) -> Option<Vec<u8>> {
    let mut out = data.to_vec();
    let delta = from.wrapping_sub(to) as i64;
    for (at, encoding) in personalities {
        move_field(&mut out, at, encoding, false, delta).ok()?;
    }
    for fde in fdes {
        move_field(&mut out, fde.begin, fde.encoding, false, delta).ok()?;
        if let Some((at, encoding)) = fde.lsda {
            move_field(&mut out, at, encoding, true, delta).ok()?;
        }
    }
    Some(out)
}

/// Keep what the pointer at `at` names when its section moves by `-delta`.
fn move_field(out: &mut [u8], at: usize, encoding: u8, lsda: bool, delta: i64) -> Result<(), Failure> {
    if encoding & 0x70 != PCREL {
        return Ok(());
    }
    let value = rebased(read(out, at, encoding).ok_or(Failure::Malformed)?, lsda, delta).ok_or(Failure::Malformed)?;
    store(out, at, encoding, value)
}

/// Write a fixed-width field that [`read`] gives back as `value`.
fn store(data: &mut [u8], at: usize, encoding: u8, value: i64) -> Result<(), Failure> {
    let field = data.get_mut(at..).ok_or(Failure::Malformed)?;
    match encoding & 0x0f {
        0x02 => {
            *field.first_chunk_mut::<2>().ok_or(Failure::Malformed)? =
                u16::try_from(value).map_err(|_| Failure::DoesNotFit)?.to_le_bytes()
        }
        0x0a => {
            *field.first_chunk_mut::<2>().ok_or(Failure::Malformed)? =
                i16::try_from(value).map_err(|_| Failure::DoesNotFit)?.to_le_bytes()
        }
        0x03 => {
            *field.first_chunk_mut::<4>().ok_or(Failure::Malformed)? =
                u32::try_from(value).map_err(|_| Failure::DoesNotFit)?.to_le_bytes()
        }
        0x0b => {
            *field.first_chunk_mut::<4>().ok_or(Failure::Malformed)? =
                i32::try_from(value).map_err(|_| Failure::DoesNotFit)?.to_le_bytes()
        }
        0x00 | 0x04 | 0x0c => *field.first_chunk_mut::<8>().ok_or(Failure::Malformed)? = value.to_le_bytes(),
        _ => return Err(Failure::Malformed),
    }
    Ok(())
}

/// A zero LSDA means the function has no exception table. For other
/// pointers unwinders differ on whether zero takes a base.
fn rebased(value: i64, lsda: bool, delta: i64) -> Option<i64> {
    let next = value.wrapping_add(delta);
    if value == 0 { (lsda || delta == 0).then_some(0) } else { (next != 0).then_some(next) }
}

/// Empty an FDE's address range, so no unwinder takes it for its function.
pub fn empty(data: &mut [u8], fde: &Fde) -> Result<(), Failure> {
    store(data, fde.range, fde.encoding, 0)
}

/// An FDE's initial location, the section loaded at `address`.
pub fn initial_location(data: &[u8], fde: &Fde, address: u64) -> Option<u64> {
    let value = read(data, fde.begin, fde.encoding)?;
    match fde.encoding & 0xf0 {
        PCREL => Some(address.checked_add(fde.begin as u64)?.wrapping_add_signed(value)),
        0 => Some(value as u64),
        _ => None,
    }
}

pub fn range_of(data: &[u8], fde: &Fde) -> Option<u64> {
    Some(read(data, fde.range, fde.encoding & 0x0f)? as u64)
}

/// A changed object's records, cut down to the live functions'.
pub struct Selected {
    pub bytes: Vec<u8>,
    /// The relocations of the kept records, at their new offsets.
    pub relocations: Vec<Rela>,
    /// The sections the kept FDEs describe and their LSDAs.
    pub functions: Vec<usize>,
    pub lsdas: Vec<usize>,
}

/// The records of an object's `.eh_frame` (`data`, relocated by
/// `relocations`) whose functions `section_of` says are live.
pub fn select(
    data: &[u8],
    relocations: &[Rela],
    section_of: &dyn Fn(&Rela) -> Option<usize>,
    live: &dyn Fn(usize) -> bool,
    pic: bool,
) -> Result<Selected, String> {
    use std::collections::hash_map::Entry;
    let frames = parse(data)?;
    // A relocation of type zero (`R_X86_64_NONE`) relocates nothing. A
    // field may have several, which apply in the table's order: RISC-V
    // gives a range as one label added and another subtracted.
    let mut sorted: Vec<Rela> = relocations.iter().filter(|r| r.kind != 0).copied().collect();
    sorted.sort_by_key(|r| r.offset);
    // LLD refuses a relocation that no record holds.
    if sorted.last().is_some_and(|last| last.offset >= frames.end as u64) {
        return Err("a relocation of .eh_frame is past its records".into());
    }
    let mut placed_cies = FxHashMap::default();
    let place_cie = |cie, next| match placed_cies.entry(cie) {
        Entry::Occupied(entry) => CiePlacement::Placed(*entry.get()),
        Entry::Vacant(entry) => {
            entry.insert(next);
            CiePlacement::CopyThrough(frames.cies[&cie].0)
        }
    };
    select_fdes(data, &frames.fdes, &sorted, section_of, live, pic, place_cie)
}

enum CiePlacement {
    Placed(usize),
    CopyThrough(usize),
}

/// A DWARF32 FDE stores the distance from its ID field back to its CIE.
/// Copying CIEs on first use can increase that distance in the output.
fn cie_pointer(fde: usize, cie: usize) -> Option<u32> {
    u32::try_from(fde.checked_sub(cie)?).ok()?.checked_add(4)
}

/// The relocations from `start` up to `end`, of a table in offset order.
fn within(sorted: &[Rela], start: usize, end: usize) -> &[Rela] {
    let from = sorted.partition_point(|r| r.offset < start as u64);
    let rest = &sorted[from..];
    &rest[..rest.partition_point(|r| r.offset < end as u64)]
}

fn first_at(sorted: &[Rela], at: usize) -> Option<Rela> {
    within(sorted, at, at + 1).first().copied()
}

/// The section of an FDE's exception table.
fn lsda_of(sorted: &[Rela], fde: &Fde, section_of: &impl Fn(&Rela) -> Option<usize>) -> Option<usize> {
    let (at, _) = fde.lsda?;
    section_of(&first_at(sorted, at)?)
}

impl Selected {
    /// Copy a record with its relocations. Returns its place.
    fn copy(&mut self, data: &[u8], sorted: &[Rela], start: usize, end: usize) -> usize {
        let at = self.bytes.len();
        self.bytes.extend_from_slice(&data[start..end]);
        for &rela in within(sorted, start, end) {
            self.relocations.push(Rela { offset: rela.offset - start as u64 + at as u64, ..rela });
        }
        at
    }

    /// Copy an FDE whose CIE is at `cie`, if it can reach it there.
    fn copy_fde(&mut self, data: &[u8], sorted: &[Rela], fde: &Fde, cie: usize) -> Result<(), Failure> {
        let at = self.copy(data, sorted, fde.start, fde.end);
        let pointer = cie_pointer(at, cie).ok_or(Failure::Malformed)?;
        self.bytes[at + 4..at + 8].copy_from_slice(&pointer.to_le_bytes());
        Ok(())
    }
}

fn select_fdes(
    data: &[u8],
    fdes: &[Fde],
    sorted: &[Rela],
    section_of: impl Fn(&Rela) -> Option<usize>,
    live: impl Fn(usize) -> bool,
    pic: bool,
    mut place_cie: impl FnMut(usize, usize) -> CiePlacement,
) -> Result<Selected, String> {
    let mut selected =
        Selected { bytes: Vec::new(), relocations: Vec::new(), functions: Vec::new(), lsdas: Vec::new() };
    for fde in fdes {
        let absolute = fde.encoding & 0x70 == 0;
        if pic & absolute {
            return Err("absolute FDE conversion requires a full PIC layout".into());
        }
        // A full link keeps an FDE whose initial location is a constant;
        // nothing ties it to a function a patch places.
        let Some(rela) = first_at(sorted, fde.begin) else {
            return Err("an FDE's initial location is not relocated".into());
        };
        // An FDE of a discarded function has no section.
        let Some(function) = section_of(&rela) else { continue };
        if !live(function) {
            continue;
        }
        let cie_at = match place_cie(fde.cie, selected.bytes.len()) {
            CiePlacement::Placed(at) => at,
            CiePlacement::CopyThrough(end) => selected.copy(data, sorted, fde.cie, end),
        };
        if selected.copy_fde(data, sorted, fde, cie_at).is_err() {
            return Err("a selected FDE cannot reach its CIE".into());
        }
        selected.functions.push(function);
        if let Some(lsda) = lsda_of(sorted, fde, &section_of) {
            selected.lsdas.push(lsda);
        }
    }
    Ok(selected)
}

/// Append the nonempty FDEs to a header being rebuilt or updated. Both
/// callers discard the table if a record cannot be decoded.
pub fn append_header_entries(
    frames: &Frames<'_>,
    frame_address: u64,
    table: &mut Vec<(u64, u64)>,
) -> Result<(), Failure> {
    let data = frames.data;
    for fde in &frames.fdes {
        if range_of(data, fde).ok_or(Failure::Malformed)? != 0 {
            let pc = initial_location(data, fde, frame_address).ok_or(Failure::Malformed)?;
            table.push((pc, frame_address.checked_add(fde.start as u64).ok_or(Failure::DoesNotFit)?));
        }
    }
    Ok(())
}

/// `.eh_frame_hdr` for `frames`, its section loaded at `frame_address`, the
/// header itself at `address`: every FDE with a non-empty range, sorted.
pub fn header(par: &bald_par::Par, frames: &Frames<'_>, frame_address: u64, address: u64) -> Option<Vec<u8>> {
    let mut table = Vec::new();
    append_header_entries(frames, frame_address, &mut table).ok()?;
    par.sort_unstable(table.as_mut_slice());
    encode_header(&table, frame_address, address)
}

fn encode_header(table: &[(u64, u64)], frame_address: u64, address: u64) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(12 + table.len() * 8);
    out.extend_from_slice(&[1, 0x1b, 0x03, 0x3b]);
    let pointer = frame_address.wrapping_sub(address.checked_add(4)?) as i64;
    out.extend_from_slice(&i32::try_from(pointer).ok()?.to_le_bytes());
    out.extend_from_slice(&u32::try_from(table.len()).ok()?.to_le_bytes());
    for &(location, fde) in table {
        let location = i32::try_from(location.wrapping_sub(address) as i64).ok()?;
        let fde = i32::try_from(fde.wrapping_sub(address) as i64).ok()?;
        out.extend_from_slice(&location.to_le_bytes());
        out.extend_from_slice(&fde.to_le_bytes());
    }
    Some(out)
}
