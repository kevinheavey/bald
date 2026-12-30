use bald_binary_read::endian::Endian;
use bald_macho_input::MachoObject;
use bald_macho_types::{ARM64_RELOC_SUBTRACTOR, CPU_TYPE_X86_64, RelocationInfo, X86_64_RELOC_SUBTRACTOR};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// `*_RELOC_UNSIGNED`, 0 on both arm64 and x86-64.
const UNSIGNED: u32 = 0;
/// DWARF `DW_EH_PE_pcrel`, in the application bits of a pointer encoding.
const PCREL: u8 = 0x10;

// r_symbolnum occupies only the low 24 bits, directly below r_pcrel.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Ordinal(u32);

impl Ordinal {
    fn section(index: usize) -> Option<Self> {
        (index < 0x00ff_ffff).then(|| Self(index as u32 + 1))
    }
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum Field {
    Unsigned32,
    Signed32,
    Signed64,
}

impl Field {
    fn decode(encoding: u8) -> Option<Self> {
        match encoding & 0x0f {
            0x00 | 0x04 | 0x0c => Some(Self::Signed64),
            0x03 => Some(Self::Unsigned32),
            0x0b => Some(Self::Signed32),
            _ => None,
        }
    }

    fn width(self) -> usize {
        match self {
            Self::Signed64 => 8,
            Self::Unsigned32 | Self::Signed32 => 4,
        }
    }

    fn relocation(self, address: i32, kind: u32, section: Ordinal) -> RelocationInfo {
        let length = self.width().trailing_zeros();
        RelocationInfo { r_address: address, r_info: (kind << 28) | (length << 25) | section.0 }
    }

    #[inline(always)]
    fn pair(self, address: i32, subtractor: u32, own: Ordinal, target: Ordinal) -> [RelocationInfo; 2] {
        [self.relocation(address, subtractor, own), self.relocation(address, UNSIGNED, target)]
    }
}

// Resolve the target by address, preserving its original post-split ordinal.
#[inline(always)]
fn containing(ranges: &[(u64, u64, Ordinal)], target: u64) -> Option<Ordinal> {
    let at = ranges.partition_point(|&(start, _, _)| start <= target);
    let &(_, end, ordinal) = ranges.get(at.checked_sub(1)?)?;
    (target < end).then_some(ordinal)
}

#[inline(always)]
fn subtractor(cputype: i32) -> u32 {
    u32::from(if cputype == CPU_TYPE_X86_64 { X86_64_RELOC_SUBTRACTOR } else { ARM64_RELOC_SUBTRACTOR })
}

struct TooManySections;

impl From<TooManySections> for anyhow::Error {
    #[inline]
    fn from(_: TooManySections) -> Self {
        anyhow::anyhow!("too many Mach-O sections for a 24-bit frame relocation")
    }
}

fn check_ordinals(count: usize) -> Result<(), TooManySections> {
    if count > 0x00ff_ffff {
        return Err(TooManySections);
    }
    Ok(())
}

/// Give each FDE pointer the assembler stored as a resolved pc-relative
/// value, with no relocation, an explicit SUBTRACTOR/UNSIGNED pair.
///
/// LLVM does this for x86-64: an FDE's `pc_begin` and LSDA pointer name
/// code and tables in the same object, so the assembler writes their
/// in-object distance and emits nothing for the linker to see. Copied as
/// they are, they point wherever the in-object distance lands once the
/// sections move, and `__unwind_info` finds no FDE for the function. ld64
/// and lld recover the target from that distance; here it becomes a
/// section-based pair, `target - field`, which relocation, pruning and
/// liveness all already understand: the field holds `target_in - field_in`,
/// exactly what a section-based pair's field holds.
///
/// Runs after atom splitting, so the target is named by the atom that
/// holds it. A frame-bearing object with more than 24 bits of section
/// ordinals is rejected. Discard partially processed objects on error.
pub fn try_explicit_frame_pointers(par: &bald_par::Par, objects: &mut [MachoObject]) -> anyhow::Result<()> {
    explicit_frame_pointers(par, objects).map(drop)
}

/// [`try_explicit_frame_pointers`]; returns whether every frame can be
/// read and those it completed describe code in their own objects, for a caller that has not asked
/// [`validate_frame_targets`].
pub fn explicit_frame_pointers(par: &bald_par::Par, objects: &mut [MachoObject]) -> anyhow::Result<bool> {
    let inside = AtomicBool::new(true);
    par.iter_mut(objects).try_for_each(|object| {
        let Some(index) = (object.sections.iter()).position(|s| s.is_section(bald_macho_types::SectionKind::EhFrame))
        else {
            return Ok(());
        };
        check_ordinals(object.sections.len())?;
        let mut implicit = implicit_pairs(object, index);
        if implicit.relocated_cie && resolve_cie_pointers(object, index) {
            implicit = implicit_pairs(object, index);
        }
        if implicit.outside.is_some() || implicit.malformed.is_some() {
            inside.store(false, Relaxed);
        }
        object.sections[index].relocs.extend(implicit.pairs);
        if implicit.gaps && implicit.malformed.is_none() {
            crate::leave_out_gaps(object, index);
        }
        anyhow::Ok(())
    })?;
    Ok(inside.into_inner())
}

/// Store the distance each relocated CIE pointer of section `index` stands
/// for, as an assembler does, and drop its relocations.
///
/// `ld64 -r` writes every pointer of an FDE as a SUBTRACTOR/UNSIGNED pair,
/// the one back to its CIE too, whose field then holds only an addend. Both
/// ends lie in this section, so the distance is known here. Pruning and
/// liveness read the field, and take an FDE's first relocation as its
/// function's. Whether any was resolved; one that is not such a pair stays.
#[cold]
fn resolve_cie_pointers(object: &mut MachoObject, index: usize) -> bool {
    let subtractor = subtractor(object.cputype);
    let section = &object.sections[index];
    let mut bytes = object.section_bytes(section).to_vec();
    let fields: FxHashSet<usize> = bald_eh_frame_read::records(&bytes, Endian::Little)
        .map_while(Result::ok)
        .filter_map(|entry| match entry {
            bald_eh_frame_read::Entry::Record(record) => Some(record.id_offset()),
            bald_eh_frame_read::Entry::Terminator { .. } => None,
        })
        .collect();
    // An extern end adds its symbol's address to the field; a section-based
    // one's is in it already.
    let end = |reloc: &RelocationInfo| -> Option<u64> {
        if !reloc.is_extern() {
            return (reloc.symbolnum() as usize == index + 1).then_some(0);
        }
        let symbol = object.symbols.get(reloc.symbolnum() as usize)?;
        let here = symbol.is_defined_sect()
            && object.sym_sect.get(reloc.symbolnum() as usize).is_some_and(|section| section.index() == index);
        here.then_some(symbol.n_value)
    };
    let mut kept = Vec::with_capacity(section.relocs.len());
    let mut rest = section.relocs.as_slice();
    while let Some((&first, after)) = rest.split_first() {
        if u32::from(first.r_type()) == subtractor
            && let Some((&second, after)) = after.split_first()
            && let Ok(at) = usize::try_from(first.r_address)
            && fields.contains(&at)
            && (second.r_address, u32::from(second.r_type())) == (first.r_address, UNSIGNED)
            && (first.field_width(), second.field_width()) == (4, 4)
            && let (Some(cie), Some(fde)) = (end(&first), end(&second))
            && let Some(addend) = bald_binary_read::read_i32_le(&bytes, at)
            && let distance = fde.wrapping_sub(cie).wrapping_add_signed(addend.into())
            && (1..=at as u64).contains(&distance)
            && let Ok(distance) = u32::try_from(distance)
        {
            bytes[at..at + 4].copy_from_slice(&distance.to_le_bytes());
            rest = after;
            continue;
        }
        kept.push(first);
        rest = after;
    }
    if kept.len() == section.relocs.len() {
        return false;
    }
    let section = &mut object.sections[index];
    section.relocs = kept;
    section.extras_mut().rewritten = Some(bytes);
    true
}

/// Reject an `__eh_frame` whose records cannot be read to their end, as
/// ld64.lld does: the output concatenates these sections, so one bad length
/// hides the frames of every object after it. Also reject an FDE whose relocation-free `pc_begin` lands
/// outside every section of its object. It describes no code in the link,
/// so no `__unwind_info` entry could name it; ld64.lld asserts on it.
pub fn validate_frame_targets(object: &MachoObject) -> anyhow::Result<()> {
    let Some(index) = (object.sections.iter()).position(|s| s.is_section(bald_macho_types::SectionKind::EhFrame))
    else {
        return Ok(());
    };
    check_ordinals(object.sections.len())?;
    let implicit = implicit_pairs(object, index);
    if let Some(malformed) = implicit.malformed {
        anyhow::bail!("{}: malformed __eh_frame: {malformed}", object.name);
    }
    if let Some((offset, target)) = implicit.outside {
        anyhow::bail!(
            "{}: __eh_frame FDE at offset {offset:#x} has pc_begin {target:#x}, which is outside every section",
            object.name
        );
    }
    Ok(())
}

#[derive(Default)]
struct Implicit {
    /// The pairs `try_explicit_frame_pointers` adds.
    pairs: Vec<RelocationInfo>,
    /// The first FDE (its offset and `pc_begin`) whose function lies in no
    /// section.
    outside: Option<(usize, u64)>,
    /// Some FDE's CIE pointer has relocations: see [`resolve_cie_pointers`].
    relocated_cie: bool,
    /// Why the records past some point cannot be read.
    malformed: Option<Malformed>,
    /// A zero length stands before some record: see [`crate::leave_out_gaps`].
    gaps: bool,
}

enum Malformed {
    Framing(bald_eh_frame_read::Error),
    /// A DWARF64 record, at this offset, which Mach-O unwinders do not read.
    Dwarf64(usize),
    /// A CIE's offset and version, neither 1 nor 3.
    CieVersion(usize, u8),
}

impl std::fmt::Display for Malformed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Framing(error) => error.fmt(f),
            Self::Dwarf64(offset) => write!(f, "record at offset {offset} uses the 64-bit DWARF format"),
            Self::CieVersion(offset, version) => {
                write!(f, "CIE at offset {offset} has version {version}, not 1 or 3")
            }
        }
    }
}

/// The fields that have a relocation. Records are read in order, so the
/// next field asked for is mostly just past the last.
struct Fields {
    addresses: Vec<i32>,
    /// How many are before the last field asked for.
    before: std::cell::Cell<usize>,
}

impl Fields {
    fn new(relocs: &[RelocationInfo]) -> Self {
        // Assemblers write them by descending address.
        let mut addresses: Vec<i32> = relocs.iter().rev().map(|r| r.r_address).collect();
        if !addresses.is_sorted() {
            addresses.sort_unstable();
        }
        Self { addresses, before: 0.into() }
    }

    fn contains(&self, address: i32) -> bool {
        let mut at = self.before.get();
        if at.checked_sub(1).is_some_and(|last| self.addresses[last] >= address) {
            at = self.addresses.partition_point(|&field| field < address);
        }
        at += self.addresses[at..].iter().take_while(|&&field| field < address).count();
        self.before.set(at);
        self.addresses.get(at) == Some(&address)
    }
}

/// What the FDEs of section `index` leave implicit.
fn implicit_pairs(object: &MachoObject, index: usize) -> Implicit {
    let section = &object.sections[index];
    let bytes = object.section_bytes(section);
    let subtractor = subtractor(object.cputype);
    let relocated = Fields::new(&section.relocs);
    // Where an in-object address lies: (start, end, section ordinal).
    let mut ranges: Vec<(u64, u64, Ordinal)> = (object.sections.iter().enumerate())
        .filter(|&(i, s)| i != index && s.size > 0)
        .filter_map(|(i, s)| Some((s.addr, s.addr.checked_add(s.size)?, Ordinal::section(i)?)))
        .collect();
    ranges.sort_unstable();
    let Some(own) = Ordinal::section(index) else {
        return Implicit::default();
    };
    let mut relocated_cie = false;
    // Whether a zero length stands before another record.
    let (mut zero, mut gaps) = (false, false);
    let mut pairs = Vec::new();
    // Returns the target when it lies in no section.
    let mut add = |at: usize, encoding: u8, limit: usize| -> Option<u64> {
        let field = Field::decode(encoding)?;
        let width = field.width();
        if at.checked_add(width).is_none_or(|end| end > limit) {
            return None;
        }
        if encoding & 0x70 != PCREL {
            return None;
        }
        let Ok(address) = i32::try_from(at) else {
            return None;
        };
        if relocated.contains(address) {
            return None;
        }
        let value = match field {
            Field::Signed64 => bald_binary_read::read_i64_le(bytes, at),
            Field::Unsigned32 => bald_binary_read::read_u32_le(bytes, at).map(i64::from),
            Field::Signed32 => bald_binary_read::read_i32_le(bytes, at).map(i64::from),
        };
        let value = value.filter(|&value| value != 0)?;
        let target = (section.addr.checked_add(at as u64)).map(|field| field.wrapping_add_signed(value))?;
        let Some(ordinal) = containing(&ranges, target) else {
            return Some(target);
        };
        let [first, second] = field.pair(address, subtractor, own, ordinal);
        pairs.push(first);
        pairs.push(second);
        None
    };
    let mut outside = None;
    let mut malformed = None;
    // Each CIE's encodings, by its offset, in section order.
    let mut cies: Vec<(usize, bald_macho_unwind::CieEncodings)> = Vec::new();
    for entry in bald_eh_frame_read::records(bytes, Endian::Little) {
        let record = match entry {
            Ok(bald_eh_frame_read::Entry::Terminator { .. }) => {
                zero = true;
                continue;
            }
            Ok(bald_eh_frame_read::Entry::Record(record)) if record.format() == bald_eh_frame_read::Format::Dwarf32 => {
                record
            }
            Ok(bald_eh_frame_read::Entry::Record(record)) => {
                malformed = Some(Malformed::Dwarf64(record.offset()));
                break;
            }
            Err(error) => {
                malformed = Some(Malformed::Framing(error));
                break;
            }
        };
        gaps |= zero;
        relocated_cie |= relocated.contains(record.id_offset() as i32);
        if record.is_cie() {
            if let Some(&version) = record.body().first().filter(|version| !matches!(version, 1 | 3)) {
                malformed.get_or_insert(Malformed::CieVersion(record.offset(), version));
            }
            if let Some(encodings) = bald_macho_unwind::cie_encodings(record.body()) {
                cies.push((record.offset(), encodings));
            }
            continue;
        }
        let Some(cie_at) =
            usize::try_from(record.id()).ok().and_then(|distance| record.id_offset().checked_sub(distance))
        else {
            continue;
        };
        let Ok(found) = cies.binary_search_by_key(&cie_at, |&(offset, _)| offset) else {
            continue;
        };
        let encodings = &cies[found].1;
        let Some(fde) = encodings.fde else {
            continue;
        };
        let Some(width) = bald_macho_unwind::encoded_size(fde) else {
            continue;
        };
        let pc_begin = record.id_offset() + 4;
        let Some(augmentation) = pc_begin.checked_add(2 * width).filter(|&end| end <= record.end()) else {
            continue;
        };
        if let Some(target) = add(pc_begin, fde, record.end()) {
            outside.get_or_insert((record.offset(), target));
        }
        // The augmentation data follows `pc_begin` and `pc_range`; the LSDA
        // pointer opens it.
        let Some(lsda) = encodings.lsda else {
            continue;
        };
        let mut at = augmentation;
        if let Ok(length) = bald_binary_read::leb128::read_uleb128(&bytes[..record.end()], &mut at)
            && let Ok(length) = usize::try_from(length)
            && let Some(end) = at.checked_add(length).filter(|&end| end <= record.end())
        {
            add(at, lsda, end);
        }
    }
    Implicit { pairs, outside, relocated_cie, malformed, gaps }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthetic_fields_keep_section_bits_out_of_flags() {
        let last = Ordinal::section(0x00ff_fffe).unwrap();
        assert!(Ordinal::section(0x00ff_ffff).is_none());
        assert!(Ordinal::section(usize::MAX).is_none());
        for (encoding, bytes) in [(0x13, 4), (0x1b, 4), (0x10, 8), (0x14, 8), (0x1c, 8)] {
            let field = Field::decode(encoding).unwrap();
            for kind in [X86_64_RELOC_SUBTRACTOR, ARM64_RELOC_SUBTRACTOR] {
                let first = field.relocation(41, u32::from(kind), last);
                let second = field.relocation(41, UNSIGNED, Ordinal::section(0).unwrap());
                assert_eq!((first.r_type(), first.symbolnum(), first.field_width()), (kind, 0x00ff_ffff, bytes));
                assert_eq!((second.r_type(), second.symbolnum(), second.field_width()), (0, 1, bytes));
                assert!(!first.pcrel() && !first.is_extern());
            }
        }
        assert!(Field::decode(0x11).is_none());
        assert!(super::check_ordinals(0x00ff_ffff).is_ok());
        assert!(super::check_ordinals(0x0100_0000).is_err());
    }
}
