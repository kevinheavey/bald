use bald_binary_read::endian::Endian;
use bald_macho_input::MachoObject;
use bald_macho_types::{ARM64_RELOC_SUBTRACTOR, CPU_TYPE_X86_64, RelocationInfo, X86_64_RELOC_SUBTRACTOR};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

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
    par.iter_mut(objects).try_for_each(|object| {
        let Some(index) = (object.sections.iter()).position(|s| s.is_section(bald_macho_types::SectionKind::EhFrame))
        else {
            return Ok(());
        };
        check_ordinals(object.sections.len())?;
        let (added, _) = implicit_pairs(object, index);
        object.sections[index].relocs.extend(added);
        Ok(())
    })
}

/// Reject an `__eh_frame` FDE whose relocation-free `pc_begin` lands
/// outside every section of its object. It describes no code in the link,
/// so no `__unwind_info` entry could name it; ld64.lld asserts on it.
pub fn validate_frame_targets(object: &MachoObject) -> anyhow::Result<()> {
    let Some(index) = (object.sections.iter()).position(|s| s.is_section(bald_macho_types::SectionKind::EhFrame))
    else {
        return Ok(());
    };
    check_ordinals(object.sections.len())?;
    if let (_, Some((offset, target))) = implicit_pairs(object, index) {
        anyhow::bail!(
            "{}: __eh_frame FDE at offset {offset:#x} has pc_begin {target:#x}, which is outside every section",
            object.name
        );
    }
    Ok(())
}

/// The pairs `try_explicit_frame_pointers` adds to section `index`, and the
/// first FDE (its offset and `pc_begin`) whose function lies in no section.
fn implicit_pairs(object: &MachoObject, index: usize) -> (Vec<RelocationInfo>, Option<(usize, u64)>) {
    let section = &object.sections[index];
    let bytes = object.section_bytes(section);
    let subtractor = subtractor(object.cputype);
    let relocated: FxHashSet<i32> = section.relocs.iter().map(|r| r.r_address).collect();
    // Where an in-object address lies: (start, end, section ordinal).
    let mut ranges: Vec<(u64, u64, Ordinal)> = (object.sections.iter().enumerate())
        .filter(|&(i, s)| i != index && s.size > 0)
        .filter_map(|(i, s)| Some((s.addr, s.addr.checked_add(s.size)?, Ordinal::section(i)?)))
        .collect();
    ranges.sort_unstable();
    let Some(own) = Ordinal::section(index) else {
        return (Vec::new(), None);
    };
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
        if relocated.contains(&address) {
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
    // Each CIE's encodings, by its offset, in section order.
    let mut cies: Vec<(usize, bald_macho_unwind::CieEncodings)> = Vec::new();
    for entry in bald_eh_frame_read::records(bytes, Endian::Little) {
        let record = match entry {
            Ok(bald_eh_frame_read::Entry::Terminator { .. }) => continue,
            Ok(bald_eh_frame_read::Entry::Record(record)) if record.format() == bald_eh_frame_read::Format::Dwarf32 => {
                record
            }
            _ => break,
        };
        if record.is_cie() {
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
    (pairs, outside)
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

#[cfg(kani)]
mod proofs;
