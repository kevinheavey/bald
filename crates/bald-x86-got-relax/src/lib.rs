//! Shared x86 GOT instruction classification, reach and rewriting.
#![forbid(unsafe_code)]
use bald_elf_types::{R_X86_64_CODE_4_GOTPCRELX, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_REX_GOTPCRELX};

/// Replace the memory operand in an APX NDD addq with the signed TP offset.
/// Both source orders give the same sum. Only CODE_6_GOTTPOFF specifies
/// these six instruction bytes before the displacement.
#[inline]
pub fn evex_gottpoff_add(sec: &[u8], offset: u64, addend: i64) -> Option<[u8; 6]> {
    let off = usize::try_from(offset).ok()?;
    let &[0x62, p0, p1, p2, 0x01 | 0x03, mode, _, _, _, _] = sec.get(off.checked_sub(6)?..off.checked_add(4)?)? else {
        return None;
    };
    // EVEX map 4, W=1, no mandatory prefix, NDD, optional NF,
    // RIP-relative ModRM with no base/index extension.
    if addend != -4 || p0 & 0x6f != 0x64 || p1 & 0x87 != 0x84 || p2 & 0xf3 != 0x10 || mode & 0xc7 != 5 {
        return None;
    }
    // Move the register source from reg to r/m. R3 and B3 are inverted,
    // R4 is inverted but B4 is not. Preserve the destination and NF.
    let base = 0xd4 | ((p0 & 0x80) >> 2) | ((!p0 & 0x10) >> 1);
    Some([0x62, base, p1, p2, 0x81, 0xc0 | ((mode >> 3) & 7)])
}

/// Instruction-relaxation decision for GOT-relative relocations.
/// Must be a pure function of the input bytes so the scan pass (deciding GOT
/// slot allocation) and the apply pass agree.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GotUse {
    /// `mov sym@GOTPCREL(%rip), %reg` → `lea sym(%rip), %reg`
    RelaxMovToLea,
    RelaxMov32ToLea,
    RelaxAluToImmediate,
    RelaxAlu32ToImmediate,
    /// `call *sym@GOTPCREL(%rip)` → `addr32 call sym`
    RelaxCallToDirect,
    RelaxJumpToDirect,
    /// Keep a real GOT slot.
    Slot,
}

/// Only an assembler-approved GOTPCRELX relocation grants access to
/// prefix bytes. The legacy GOTPCREL form cannot produce this value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Relaxation(Prefix);
#[derive(Clone, Copy, PartialEq, Eq)]
enum Prefix {
    None,
    Rex,
    Rex2,
}
impl Relaxation {
    #[inline]
    pub fn for_relocation(rtype: u32) -> Option<Self> {
        match rtype {
            R_X86_64_GOTPCRELX => Some(Self(Prefix::None)),
            R_X86_64_REX_GOTPCRELX => Some(Self(Prefix::Rex)),
            R_X86_64_CODE_4_GOTPCRELX => Some(Self(Prefix::Rex2)),
            _ => None,
        }
    }
}

/// How a relaxable GOT load ends up once addresses are known, as GNU ld and
/// lld choose it: PC-relative while the target is within ±2 GiB, else (no
/// PIC) an absolute `mov $imm32`, else the GOT slot after all. A non-PIC
/// `mov` of an absolute symbol takes the immediate first, as in GNU ld.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GotReach {
    /// `lea sym(%rip), %reg` or `addr32 call sym`.
    PcRelative,
    /// `mov $sym, %reg` (sign-extended 32-bit immediate).
    Immediate(Relaxation),
    /// Out of reach: load the address from the GOT slot.
    Slot,
}

const _: () = assert!(size_of::<GotReach>() == 1);

/// Decide [`GotReach`] for a relaxable site of kind `kind` (not
/// [`GotUse::Slot`]) at `place`, its target at `symbol`, the field's addend
/// `addend`. Each distance must stay `margin` inside the 32-bit range: the
/// layout's check passes a margin, so slots it adds absorb the drift of the
/// layout they cause, and the apply pass none.
///
/// A legacy `R_X86_64_GOTPCREL` (`rtype`) never takes the immediate: without
/// the assembler's GOTPCRELX promise the byte before the opcode may end the
/// previous instruction rather than be a REX prefix, and the immediate
/// rewrite would change it. GNU ld likewise relaxes it only to `lea`.
#[inline]
pub fn gotpcrel_reach<const MARGIN: i64>(
    kind: GotUse,
    rtype: u32,
    pic: bool,
    absolute: bool,
    (symbol, addend, place): (i64, i64, i64),
) -> GotReach {
    let fits = |value: i64| -(1i64 << 31) + MARGIN <= value && value < (1i64 << 31) - MARGIN;
    let pc = fits(symbol.wrapping_add(addend).wrapping_sub(place));
    let (pc_allowed, fits_immediate) = match kind {
        GotUse::RelaxAlu32ToImmediate => (false, u32::try_from(symbol).is_ok()),
        GotUse::RelaxAluToImmediate => (false, fits(symbol)),
        GotUse::RelaxMovToLea => (pc, fits(symbol)),
        GotUse::RelaxMov32ToLea => (pc, u32::try_from(symbol).is_ok()),
        GotUse::RelaxCallToDirect | GotUse::RelaxJumpToDirect | GotUse::Slot => (pc, false),
    };
    if !pic
        && fits_immediate
        && (absolute || !pc_allowed)
        && let Some(relaxation) = Relaxation::for_relocation(rtype)
    {
        GotReach::Immediate(relaxation)
    } else if pc_allowed {
        GotReach::PcRelative
    } else {
        GotReach::Slot
    }
}

/// Final relaxation decision, after layout has settled the addresses.
pub enum GotWrite {
    PcRelative,
    Immediate(Immediate),
    Slot,
}

/// The instruction family, prefix and value approved by the same reach check.
/// Only a decision from [`GotWrite::decide`] permits an immediate rewrite.
///
/// ```compile_fail,E0603
/// use bald_x86_got_relax::{GotUse, rewrite_immediate};
/// rewrite_immediate(&mut [0; 8], 4, GotUse::Slot, 0);
/// ```
pub struct Immediate {
    kind: GotUse,
    relaxation: Relaxation,
    value: u32,
}

impl Immediate {
    /// Rewrite the classified instruction and return its immediate field.
    #[inline]
    #[must_use]
    pub fn rewrite(self, dst: &mut [u8], off: usize) -> u32 {
        rewrite_immediate(dst, off, self.kind, self.relaxation);
        self.value
    }
}

impl GotWrite {
    /// Decide the final write for a classified MOV or ALU site. Only forms
    /// with an immediate encoding can produce an Immediate.
    #[inline]
    pub fn decide(kind: GotUse, rtype: u32, pic: bool, absolute: bool, address: (i64, i64, i64)) -> Self {
        if kind == GotUse::Slot {
            return Self::Slot;
        }
        match gotpcrel_reach::<0>(kind, rtype, pic, absolute, address) {
            GotReach::PcRelative => Self::PcRelative,
            GotReach::Immediate(relaxation) => Self::Immediate(Immediate { kind, relaxation, value: address.0 as u32 }),
            GotReach::Slot => Self::Slot,
        }
    }
}

/// Rewrite a relaxable `mov sym@GOTPCREL(%rip), %reg` (legacy REX or APX
/// REX2, whose field is at `off`) to `mov $imm32, %reg`.
fn rewrite_mov_to_immediate(dst: &mut [u8], off: usize, apx: bool) {
    let (prefix, modrm) = (dst[off - 3], dst[off - 1]);
    dst[off - 3] = if apx {
        rex2_reg_to_rm(prefix)
    } else {
        // REX.R moves to REX.B: the register is ModRM.rm in the new form.
        (prefix & 0x48) | ((prefix >> 2) & 1)
    };
    dst[off - 2] = 0xc7;
    dst[off - 1] = 0xc0 | ((modrm >> 3) & 7);
}

/// Classify without the GNU-only non-REX arithmetic relaxation.
#[inline]
pub fn classify_gotpcrel(rtype: u32, sec: &[u8], r_offset: u64, addend: i64, executable: bool) -> GotUse {
    classify_gotpcrel_for(rtype, sec, r_offset, addend, executable, true)
}

/// Apply the dialect rule while decoding the same checked instruction prefix.
#[inline]
pub fn classify_gotpcrel_for(
    rtype: u32,
    sec: &[u8],
    r_offset: u64,
    addend: i64,
    executable: bool,
    lld: bool,
) -> GotUse {
    // The standard -4 addend refers to the end of a complete four-byte field.
    if addend != -4 {
        return GotUse::Slot;
    }
    let Ok(off) = usize::try_from(r_offset) else {
        return GotUse::Slot;
    };
    let Some((prefix, field)) = sec.split_at_checked(off) else {
        return GotUse::Slot;
    };
    if field.len() < 4 {
        return GotUse::Slot;
    }
    if rtype != R_X86_64_GOTPCRELX {
        return classify_prefixed_or_legacy(rtype, prefix, executable);
    }

    // Each plain GOTPCRELX form addresses [rip+disp32]. Calls and jumps can
    // follow any byte. A preceding REX byte rules out unprefixed MOV and ALU.
    let [before @ .., opcode, modrm] = prefix else {
        return GotUse::Slot;
    };
    if modrm & 0xc7 != 5 {
        return GotUse::Slot;
    }
    match (*opcode, *modrm) {
        (op, _) if !lld && alu(op) && !matches!(before.last(), Some(0x40..=0x4f)) => GotUse::RelaxAlu32ToImmediate,
        (0x8b, _) if !matches!(before.last(), Some(0x40..=0x4f | 0x66)) => GotUse::RelaxMov32ToLea,
        (0xff, 0x15) => GotUse::RelaxCallToDirect,
        (0xff, 0x25) => GotUse::RelaxJumpToDirect,
        _ => GotUse::Slot,
    }
}

fn classify_prefixed_or_legacy(rtype: u32, prefix: &[u8], executable: bool) -> GotUse {
    // Match suffixes of one checked prefix. This proves every instruction
    // byte is in bounds without repeating bounds checks for individual bytes.
    match (rtype, prefix) {
        (R_X86_64_REX_GOTPCRELX, [.., rex @ 0x40..=0x4f, 0x8b, modrm]) if modrm & 0xc7 == 0x05 => {
            if rex & 8 != 0 {
                GotUse::RelaxMovToLea
            } else {
                GotUse::RelaxMov32ToLea
            }
        }
        // APX REX2 carries W in its payload and needs the complete prefix.
        (R_X86_64_CODE_4_GOTPCRELX, [.., 0xd5, payload, 0x8b, modrm]) if modrm & 0xc7 == 0x05 => {
            if payload & 8 != 0 {
                GotUse::RelaxMovToLea
            } else {
                GotUse::RelaxMov32ToLea
            }
        }
        (R_X86_64_REX_GOTPCRELX, [.., rex @ 0x40..=0x4f, opcode, modrm]) if alu(*opcode) && modrm & 0xc7 == 0x05 => {
            if rex & 8 != 0 {
                GotUse::RelaxAluToImmediate
            } else {
                GotUse::RelaxAlu32ToImmediate
            }
        }
        (R_X86_64_CODE_4_GOTPCRELX, [.., 0xd5, payload, opcode, modrm]) if alu(*opcode) && modrm & 0xc7 == 0x05 => {
            if payload & 8 != 0 {
                GotUse::RelaxAluToImmediate
            } else {
                GotUse::RelaxAlu32ToImmediate
            }
        }
        // A 16-bit `movw` (operand-size prefix) has no 32-bit immediate form.
        (R_X86_64_GOTPCREL, [.., 0x66, 0x8b, _] | [.., 0x66, 0x40..=0x4f, 0x8b, _]) => GotUse::Slot,
        // Legacy GOTPCREL has no assembler relaxation promise. Only accept
        // the same complete instruction forms in executable sections; callers
        // separately prove local binding and a concrete symbol address.
        (R_X86_64_GOTPCREL, [.., 0xff, 0x15]) if executable => GotUse::RelaxCallToDirect,
        (R_X86_64_GOTPCREL, [.., 0x48..=0x4f, 0x8b, modrm]) if executable && modrm & 0xc7 == 0x05 => {
            GotUse::RelaxMovToLea
        }
        (R_X86_64_GOTPCREL, [before @ .., 0x8b, modrm])
            if executable && modrm & 0xc7 == 5 && before.last().is_none_or(|b| !(0x40..=0x4f).contains(b)) =>
        {
            GotUse::RelaxMov32ToLea
        }
        (R_X86_64_GOTPCREL, [.., 0x40..=0x47, 0x8b, modrm]) if executable && modrm & 0xc7 == 5 => {
            GotUse::RelaxMov32ToLea
        }
        _ => GotUse::Slot,
    }
}

/// Move a REX2 payload's ModRM.reg extension bits (R4, R3) to the ModRM.rm
/// ones (B4, B3), keeping W: what `lea m, %reg` → `mov $imm, %reg` needs.
pub fn rex2_reg_to_rm(payload: u8) -> u8 {
    (payload & 0x08) | ((payload >> 2) & 0x10) | ((payload >> 2) & 0x01)
}

fn alu(opcode: u8) -> bool {
    // TEST and the eight register-from-memory ALU opcodes, 03 through
    // 3b in steps of eight. Bits 3..5 select the arithmetic operation.
    opcode & 0xc7 == 0x03 || opcode == 0x85
}

/// Rewrite only a form already validated by `classify_gotpcrel`.
// Let callers with a known form drop the other encodings.
#[inline(always)]
fn rewrite_immediate(dst: &mut [u8], off: usize, kind: GotUse, relaxation: Relaxation) {
    let apx = relaxation.0 == Prefix::Rex2;
    let rex = relaxation.0 != Prefix::None;
    if kind == GotUse::RelaxMovToLea {
        rewrite_mov_to_immediate(dst, off, apx);
        return;
    }
    let reg = (dst[off - 1] >> 3) & 7;
    if kind == GotUse::RelaxMov32ToLea {
        if apx {
            dst[off - 3] = rex2_reg_to_rm(dst[off - 3]);
        } else if rex && let Some(prefix @ 0x40..=0x47) = off.checked_sub(3).map(|at| dst[at]) {
            dst[off - 3] = 0x40 | ((prefix >> 2) & 1);
        }
        dst[off - 2] = 0xc7;
        dst[off - 1] = 0xc0 | reg;
        return;
    }
    let opcode = dst[off - 2];
    if rex
        && let Some(prefix) = off.checked_sub(3).map(|at| dst[at])
        && (apx || (0x40..=0x4f).contains(&prefix))
    {
        dst[off - 3] = if apx { rex2_reg_to_rm(prefix) } else { (prefix & 0x48) | ((prefix >> 2) & 1) };
    }
    dst[off - 2] = if opcode == 0x85 { 0xf7 } else { 0x81 };
    let group = if opcode == 0x85 { 0 } else { (opcode >> 3) & 7 };
    dst[off - 1] = 0xc0 | (group << 3) | reg;
}

#[cfg(kani)]
mod proofs;
