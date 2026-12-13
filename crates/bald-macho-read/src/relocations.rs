//! Mach-O relocation shape validation shared by input parsers.
//! Attribute rules follow LLVM lld/MachO/Arch/{ARM64,X86_64,ARM}.cpp.
use anyhow::Result;
use bald_error::implementation::message;
use bald_macho_types::{
    ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_PAIR, ARM_RELOC_SECTDIFF,
    ARM64_RELOC_ADDEND, ARM64_RELOC_SUBTRACTOR, ARM64_RELOC_UNSIGNED, CPU_TYPE_ARM, CPU_TYPE_X86_64, RelocationInfo,
    X86_64_RELOC_SUBTRACTOR,
};

/// Which architecture's relocation grammar applies.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Arm64,
    X86_64,
    /// 32-bit ARM (armv7 family), after scattered entries are normalized.
    Arm,
}

fn kind_of(cputype: i32) -> Kind {
    match cputype {
        CPU_TYPE_X86_64 => Kind::X86_64,
        CPU_TYPE_ARM => Kind::Arm,
        _ => Kind::Arm64,
    }
}

// The top byte encodes type, extern, width and PC-relative bits. A complete
// shape table keeps valid-input checking to one byte lookup; names and error
// formatting stay out of the per-relocation path.
#[derive(Clone, Copy)]
struct Attributes {
    /// 0 or 1 as required, 2 for either, -1 for an unknown type.
    pcrel: i8,
    /// 0 for either, 1 must be extern, 2 must not be.
    external: i8,
    widths: u8,
    name: &'static str,
}
const fn attr(pcrel: i8, external: i8, widths: u8, name: &'static str) -> Attributes {
    Attributes { pcrel, external, widths, name }
}
const UNKNOWN: Attributes = attr(-1, 0, 15, "unknown");
// Width masks have one bit per encoded length (1, 2, 4, 8 bytes).
const ARM_ATTRIBUTES: [Attributes; 16] = [
    attr(0, 0, 15, "UNSIGNED"),
    attr(0, 0, 12, "SUBTRACTOR"),
    attr(1, 1, 4, "BRANCH26"),
    attr(1, 1, 4, "PAGE21"),
    attr(0, 1, 4, "PAGEOFF12"),
    attr(1, 1, 4, "GOT_LOAD_PAGE21"),
    attr(0, 1, 4, "GOT_LOAD_PAGEOFF12"),
    attr(1, 1, 4, "POINTER_TO_GOT"),
    attr(1, 1, 4, "TLVP_LOAD_PAGE21"),
    attr(0, 1, 4, "TLVP_LOAD_PAGEOFF12"),
    attr(0, 0, 15, "ADDEND"),
    attr(0, 0, 8, "AUTHENTICATED_POINTER"),
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
];
const X86_ATTRIBUTES: [Attributes; 16] = [
    attr(0, 0, 15, "UNSIGNED"),
    attr(1, 0, 4, "SIGNED"),
    attr(1, 0, 4, "BRANCH"),
    attr(1, 1, 4, "GOT_LOAD"),
    attr(1, 1, 4, "GOT"),
    attr(0, 0, 15, "SUBTRACTOR"),
    attr(1, 0, 4, "SIGNED_1"),
    attr(1, 0, 4, "SIGNED_2"),
    attr(1, 0, 4, "SIGNED_4"),
    attr(1, 1, 4, "TLV"),
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
];
const ARM32_ATTRIBUTES: [Attributes; 16] = [
    attr(2, 0, 7, "VANILLA"),
    attr(2, 0, 15, "PAIR"),
    attr(2, 0, 4, "SECTDIFF"),
    attr(2, 2, 4, "LOCAL_SECTDIFF"),
    attr(2, 0, 4, "PB_LA_PTR"),
    attr(1, 0, 4, "BR24"),
    attr(1, 0, 4, "THUMB_RELOC_BR22"),
    attr(1, 0, 4, "THUMB_32BIT_BRANCH"),
    attr(2, 0, 15, "HALF"),
    attr(2, 0, 15, "HALF_SECTDIFF"),
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
    UNKNOWN,
];
const fn shapes(kind: Kind) -> [u8; 256] {
    let attributes = match kind {
        Kind::Arm64 => &ARM_ATTRIBUTES,
        Kind::X86_64 => &X86_ATTRIBUTES,
        Kind::Arm => &ARM32_ATTRIBUTES,
    };
    let mut table = [0; 256];
    let mut bits = 0;
    while bits < 256 {
        let kind_id = bits >> 4;
        let length = (bits >> 1) & 3;
        let attr = attributes[kind_id];
        table[bits] = if attr.pcrel < 0
            || (attr.pcrel < 2 && (bits & 1) as i8 != attr.pcrel)
            || (attr.external == 1 && bits & 8 == 0)
            || (attr.external == 2 && bits & 8 != 0)
            || attr.widths & (1 << length) == 0
        {
            255
        } else if (matches!(kind, Kind::Arm64) && kind_id == ARM64_RELOC_ADDEND as usize)
            || (matches!(kind, Kind::Arm) && kind_id == ARM_RELOC_PAIR as usize)
        {
            0
        } else if matches!(kind, Kind::Arm)
            && (kind_id == ARM_RELOC_HALF as usize || kind_id == ARM_RELOC_HALF_SECTDIFF as usize)
        {
            // The length bits select the instruction set and the movw/movt half.
            4
        } else {
            1 << length
        };
        bits += 1;
    }
    table
}
const ARM_SHAPES: [u8; 256] = shapes(Kind::Arm64);
const X86_SHAPES: [u8; 256] = shapes(Kind::X86_64);
const ARM32_SHAPES: [u8; 256] = shapes(Kind::Arm);

#[inline]
pub fn relocation_write_width(cputype: i32, relocation: RelocationInfo) -> Result<u64> {
    let kind = kind_of(cputype);
    let table = match kind {
        Kind::Arm64 => &ARM_SHAPES,
        Kind::X86_64 => &X86_SHAPES,
        Kind::Arm => &ARM32_SHAPES,
    };
    let width = table[(relocation.r_info >> 24) as usize];
    if width == 255 { invalid_shape(kind, relocation) } else { Ok(u64::from(width)) }
}

#[cold]
#[inline(never)]
fn invalid_shape(kind: Kind, relocation: RelocationInfo) -> Result<u64> {
    let rtype = relocation.r_type();
    let attributes = match kind {
        Kind::Arm64 => &ARM_ATTRIBUTES,
        Kind::X86_64 => &X86_ATTRIBUTES,
        Kind::Arm => &ARM32_ATTRIBUTES,
    };
    let attr = attributes[rtype as usize];
    let name = attr.name;
    if attr.pcrel < 0 {
        return Err(message(format!("unknown relocation type {rtype}")));
    }
    if attr.pcrel < 2 && relocation.pcrel() != (attr.pcrel != 0) {
        return Err(message(format!(
            "{name} relocation must {}be PC-relative",
            if attr.pcrel != 0 { "" } else { "not " }
        )));
    }
    if attr.external == 1 && !relocation.is_extern() {
        return Err(message(format!("{name} relocation must be extern")));
    }
    if attr.external == 2 && relocation.is_extern() {
        return Err(message(format!("{name} relocation must not be extern")));
    }
    let declared = relocation.field_width();
    if kind == Kind::Arm64 && rtype == ARM64_RELOC_SUBTRACTOR {
        return Err(bald_error::unsupported(format!("ARM64 SUBTRACTOR width {declared} is unsupported")));
    }
    let required = 1 << attr.widths.trailing_zeros();
    Err(message(format!("relocation type {rtype} declares a {declared}-byte field but requires {required} bytes")))
}

#[inline]
pub fn validate_relocation_pair(name: &str, cputype: i32, relocs: &[RelocationInfo], index: usize) -> Result<()> {
    let relocation = relocs[index];
    let kind_id = relocation.r_type();
    let kind = kind_of(cputype);
    let addend = kind == Kind::Arm64 && kind_id == ARM64_RELOC_ADDEND;
    let subtractor = match kind {
        Kind::Arm64 => kind_id == ARM64_RELOC_SUBTRACTOR,
        Kind::X86_64 => kind_id == X86_64_RELOC_SUBTRACTOR,
        Kind::Arm => false,
    };
    // 32-bit ARM pairs lead with SECTDIFF/HALF and follow with PAIR.
    let arm_lead = kind == Kind::Arm
        && matches!(kind_id, ARM_RELOC_SECTDIFF | ARM_RELOC_LOCAL_SECTDIFF | ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF);
    if !addend && !subtractor && !arm_lead {
        return Ok(());
    }
    let Some(next) = relocs.get(index + 1) else {
        return invalid_pair::<true>(name, index);
    };
    let valid_type = if arm_lead {
        next.r_type() == ARM_RELOC_PAIR
    } else if addend {
        next.r_type() != ARM64_RELOC_ADDEND
    } else {
        next.r_type() == ARM64_RELOC_UNSIGNED
    };
    if !valid_type
        || next.r_address != relocation.r_address
        || subtractor && !arm_lead && next.length() != relocation.length()
    {
        return invalid_pair::<false>(name, index);
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn invalid_pair<const MISSING: bool>(name: &str, index: usize) -> Result<()> {
    if MISSING {
        return Err(message(format!("{name}: paired relocation at index {index} has no following relocation")));
    }
    Err(message(format!("{name}: invalid paired relocation at index {index}")))
}

/// 32-bit ARM pair-lead relocation types: SECTDIFF, LOCAL_SECTDIFF, HALF
/// and HALF_SECTDIFF each pair with the PAIR entry that follows them.
pub const fn is_arm_pair_lead(rtype: u8) -> bool {
    matches!(rtype, 2 | 3 | 8 | 9) // SECTDIFF, LOCAL_SECTDIFF, HALF, HALF_SECTDIFF
}

pub fn normalize_arm(relocs: &mut [bald_macho_types::RelocationInfo], name: &str) -> anyhow::Result<Vec<i32>> {
    use bald_macho_types::ARM_RELOC_PAIR;
    // 32-bit ARM scattered words pack type/length/pcrel and a
    // 24-bit address in the first word and the pair value in
    // the second; normalize them into ordinary entries and
    // park the second word in `reloc_values`. A PAIR then
    // takes its lead's site as its own address (its filed
    // address is either garbage or the subtrahend, which the
    // non-scattered form keeps in `reloc_values` instead).
    let mut reloc_values: Vec<i32> = Vec::new();
    if !relocs.is_empty() {
        let mut scattered = vec![false; relocs.len()];
        reloc_values = vec![0; relocs.len()];
        for (index, r) in relocs.iter_mut().enumerate() {
            if r.r_address < 0 {
                let word1 = r.r_address as u32;
                let rtype = ((word1 >> 24) & 0xf) as u8;
                if rtype >= 10 || rtype == 4 {
                    anyhow::bail!("{name}: unsupported scattered relocation type {rtype} at index {index}");
                }
                reloc_values[index] = r.r_info as i32;
                scattered[index] = true;
                r.r_info = (u32::from(rtype) << 28) | (((word1 >> 28) & 0x3) << 25) | (((word1 >> 30) & 0x1) << 24);
                r.r_address = (word1 & 0x00ff_ffff) as i32;
                // Every scattered entry carries the marker, so
                // it stays distinct from an ordinary R_ABS
                // relocation (symbol field 0) whose addend is
                // the field content rather than reloc_values.
                r.r_info |= bald_macho_types::ARM_NORMALIZED_SCATTERED;
                if rtype == ARM_RELOC_PAIR {
                    // A HALF pair uses these bits for the other immediate half.
                    r.r_info |= word1 & 0xffff;
                }
            }
        }
        for index in 1..relocs.len() {
            if relocs[index].r_type() == ARM_RELOC_PAIR && is_arm_pair_lead(relocs[index - 1].r_type()) {
                if !scattered[index] {
                    reloc_values[index] = relocs[index].r_address;
                    // The ordinary PAIR symbol field is reserved; LLVM writes 0xffffff.
                    relocs[index].r_info &= 0xff00_0000;
                }
                relocs[index].r_address = relocs[index - 1].r_address;
            }
        }
    }
    if reloc_values.iter().all(|&v| v == 0) {
        return Ok(Vec::new());
    }
    Ok(reloc_values)
}
