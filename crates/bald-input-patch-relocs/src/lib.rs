//! Relocation transplants and fixed instruction-window restoration for resizes.
#![forbid(unsafe_code)]
use bald_binary_read::{read_u32_le as rd_u32, read_u64_le as rd_u64};
use bald_elf_types::{
    Arch, R_AARCH64_ABS16, R_AARCH64_ABS32, R_AARCH64_ABS64, R_AARCH64_CALL26, R_AARCH64_JUMP26, R_AARCH64_NONE,
    R_AARCH64_PREL16, R_AARCH64_PREL32, R_AARCH64_PREL64, R_RISCV_32, R_RISCV_32_PCREL, R_RISCV_64, R_RISCV_NONE,
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};
pub mod width;
use width::{FixedWidth, ScalarWidth};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RelocTransplant {
    pub old_offset: u32,
    pub new_offset: u32,
    pub reloc: PatchReloc,
}

const _: [(); std::mem::size_of::<(u32, u32, PatchReloc)>()] = [(); std::mem::size_of::<RelocTransplant>()];

/// Scalar relocation meaning, or unchanged bytes at a fixed coordinate.
/// Fixed windows need identical records and original relocation-window bytes.
#[derive(Clone, Copy)]
pub enum PatchReloc {
    Abs(ScalarWidth),
    Pc(ScalarWidth),
    /// Restore unchanged bytes at their original coordinate.
    Fixed(FixedWidth),
    /// A fixed-coordinate B/BL, independently checked against the new opcode.
    Branch26(bool),
}

impl PatchReloc {
    pub const fn width(self) -> u8 {
        match self {
            PatchReloc::Branch26(_) => 4,
            PatchReloc::Abs(width) | PatchReloc::Pc(width) => width as u8,
            PatchReloc::Fixed(width) => width as u8,
        }
    }
}

pub struct Section {
    pub arch: Arch,
    pub index: u32,
    pub blob_offset: usize,
    pub old_size: u64,
    pub size: u64,
    pub capacity: u64,
    pub unchanged_windows: bool,
    pub alloc: bool,
}
pub struct Plan {
    pub transplants: Vec<RelocTransplant>,
    pub route_changes: Vec<bald_elf_incr_route::Change>,
}
pub fn prepare(section: Section, old_rela: &[u8], new_rela: &[u8]) -> Option<Plan> {
    prepare_inner(section, old_rela, new_rela, None)
}
/// Admit unchanged AArch64 branch records even when a conservative relaxation
/// window was clipped by the previous body size. Unknown instruction contexts
/// still require the complete original window proof.
pub fn prepare_with_body(section: Section, old_rela: &[u8], new_rela: &[u8], body: &[u8]) -> Option<Plan> {
    prepare_inner(section, old_rela, new_rela, Some(body))
}
fn prepare_inner(section: Section, old_rela: &[u8], new_rela: &[u8], body: Option<&[u8]>) -> Option<Plan> {
    scalar_plan(&section, old_rela, new_rela, body)?.or_else(|| fixed_windows(&section, old_rela, new_rela))
}

/// What a record needs when its section moves.
enum Need {
    Nothing,
    Field(PatchReloc),
    /// An AArch64 B/BL, which must match the new body.
    Branch,
    /// Unchanged instruction windows.
    Window,
}

#[inline(always)]
fn need(arch: Arch, rtype: u32) -> Need {
    // riscv64 admits no R_RISCV_RELAX or R_RISCV_ALIGN here: moved,
    // they could relax where the old content did not.
    let kind = match arch {
        Arch::X86_64 => match rtype {
            R_X86_64_NONE => return Need::Nothing,
            R_X86_64_64 => PatchReloc::Abs(ScalarWidth::B8),
            R_X86_64_32 | R_X86_64_32S => PatchReloc::Abs(ScalarWidth::B4),
            R_X86_64_PC32 | R_X86_64_PLT32 => PatchReloc::Pc(ScalarWidth::B4),
            R_X86_64_PC64 => PatchReloc::Pc(ScalarWidth::B8),
            _ => return Need::Window,
        },
        Arch::Riscv64 => match rtype {
            R_RISCV_NONE => return Need::Nothing,
            R_RISCV_64 => PatchReloc::Abs(ScalarWidth::B8),
            R_RISCV_32 => PatchReloc::Abs(ScalarWidth::B4),
            R_RISCV_32_PCREL => PatchReloc::Pc(ScalarWidth::B4),
            _ => return Need::Window,
        },
        Arch::Aarch64 => match rtype {
            R_AARCH64_NONE => return Need::Nothing,
            R_AARCH64_ABS64 => PatchReloc::Abs(ScalarWidth::B8),
            R_AARCH64_ABS32 => PatchReloc::Abs(ScalarWidth::B4),
            R_AARCH64_ABS16 => PatchReloc::Abs(ScalarWidth::B2),
            R_AARCH64_PREL64 => PatchReloc::Pc(ScalarWidth::B8),
            R_AARCH64_PREL32 => PatchReloc::Pc(ScalarWidth::B4),
            R_AARCH64_PREL16 => PatchReloc::Pc(ScalarWidth::B2),
            R_AARCH64_CALL26 | R_AARCH64_JUMP26 => return Need::Branch,
            _ => return Need::Window,
        },
        Arch::Aarch64Be if matches!(rtype, R_AARCH64_CALL26 | R_AARCH64_JUMP26) => return Need::Branch,
        Arch::X86
        | Arch::Riscv32
        | Arch::Sh4
        | Arch::Arm
        | Arch::S390x
        | Arch::LoongArch64
        | Arch::LoongArch32
        | Arch::Ppc64
        | Arch::Ppc64V1
        | Arch::Sparc64
        | Arch::M68k
        | Arch::Aarch64Be
        | Arch::ArmBe
        | Arch::Riscv64Be
        | Arch::Riscv32Be
        | Arch::Sh4Be
        | Arch::Ppc32
        | Arch::Ppc64Be
        | Arch::Amdgpu
        | Arch::X32 => return Need::Window,
    };
    Need::Field(kind)
}

/// Move one field if it is inside both sections and has 32-bit offsets.
#[inline(always)]
fn moved(section: &Section, old: &[u8; 24], new: &[u8; 24], reloc: PatchReloc) -> Option<RelocTransplant> {
    let old_off = rd_u64(old, 0)?;
    let new_off = rd_u64(new, 0)?;
    let width = u64::from(reloc.width());
    if old_off.checked_add(width)? > section.capacity || new_off.checked_add(width)? > section.size {
        return None;
    }
    Some(RelocTransplant { old_offset: u32::try_from(old_off).ok()?, new_offset: u32::try_from(new_off).ok()?, reloc })
}

/// Pair the records and move their fields. `Some(None)` leaves the section to
/// `fixed_windows` because of a record that is no scalar field.
#[inline(always)]
fn scalar_plan(section: &Section, old_rela: &[u8], new_rela: &[u8], body: Option<&[u8]>) -> Option<Option<Plan>> {
    if old_rela.len() != new_rela.len() || !old_rela.len().is_multiple_of(24) {
        return None;
    }
    let mut route_changes = Vec::new();
    let mut transplants = Vec::with_capacity(old_rela.len() / 24);
    for (ordinal, (o, n)) in old_rela.as_chunks::<24>().0.iter().zip(new_rela.as_chunks::<24>().0).enumerate() {
        // r_info and r_addend must match pairwise; r_offset may move.
        if o[8..24] != n[8..24] {
            if !bald_elf_incr_route::equivalent(section.arch, o, n) {
                return None;
            }
            route_changes.push(bald_elf_incr_route::Change {
                blob_offset: section.blob_offset,
                section: section.index,
                ordinal: u32::try_from(ordinal).ok()?,
            });
        }
        let field = match need(section.arch, rd_u32(o, 8)?) {
            Need::Nothing => continue,
            Need::Field(field) => Some(field),
            Need::Branch => branch(section, o, n, body),
            Need::Window => None,
        };
        let Some(field) = field else {
            return section.arch.is_aarch64().then_some(None);
        };
        transplants.push(moved(section, o, n, field)?);
    }
    if !separate(&transplants) {
        return None;
    }
    Some(Some(Plan { transplants, route_changes }))
}

/// No two fields overlap, at their old or at their new offsets.
#[inline(always)]
fn separate(fields: &[RelocTransplant]) -> bool {
    bald_input_cache_fingerprint::fields::independent(
        fields.iter().map(|t| (u64::from(t.old_offset), u64::from(t.reloc.width()))),
    ) && bald_input_cache_fingerprint::fields::independent(
        fields.iter().map(|t| (u64::from(t.new_offset), u64::from(t.reloc.width()))),
    )
}
fn branch(section: &Section, old: &[u8; 24], new: &[u8; 24], body: Option<&[u8]>) -> Option<PatchReloc> {
    if !section.alloc || old != new {
        return None;
    }
    let offset = usize::try_from(rd_u64(new, 0)?).ok()?;
    let end = offset.checked_add(4)?;
    if end as u64 > section.old_size || end as u64 > section.size {
        return None;
    }
    let call = rd_u32(new, 8)? == R_AARCH64_CALL26;
    let opcode = if call { 0x9400_0000 } else { 0x1400_0000 };
    let instruction = rd_u32(body?.get(offset..end)?, 0)?;
    (instruction & 0xfc00_0000 == opcode).then_some(PatchReloc::Branch26(call))
}
fn fixed_windows(section: &Section, old_rela: &[u8], new_rela: &[u8]) -> Option<Plan> {
    if !section.arch.is_aarch64() || !section.unchanged_windows || old_rela != new_rela {
        return None;
    }
    let windows = bald_input_patch_spans::merged_windows(bald_input_fingerprint::relocation_windows(
        section.arch,
        new_rela,
        usize::try_from(section.size).ok()?,
        section.alloc,
    )?);
    let mut transplants = Vec::new();
    for window in windows {
        if window.end as u64 > section.old_size || window.end as u64 > section.capacity {
            return None;
        }
        let mut at = window.start;
        while at < window.end {
            let left = window.end - at;
            let width = if left >= 8 {
                FixedWidth::B8
            } else if left >= 4 {
                FixedWidth::B4
            } else if left >= 2 {
                FixedWidth::B2
            } else {
                FixedWidth::B1
            };
            transplants.push(RelocTransplant {
                old_offset: u32::try_from(at).ok()?,
                new_offset: u32::try_from(at).ok()?,
                reloc: PatchReloc::Fixed(width),
            });
            at += width as usize;
        }
    }
    Some(Plan { transplants, route_changes: Vec::new() })
}
