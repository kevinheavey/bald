use crate::{ApplyInput, got_addr_offset};
use anyhow::Result;
use bald_elf_types::SHF_EXECINSTR;
use bald_input_types::{InputSymbolId, SymbolId};
use bald_output_apply_util::{check_i32, write32_at_off, write64_at_off};
use bald_reloc_scan::{absolute_global, gotpcrel_relaxable};
use bald_x86_got_relax::{GotUse, GotWrite, Relaxation, classify_gotpcrel_for};
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    GotPc32,
    GotPc64,
    GotOffset64,
    Got32,
    Got64,
    PltOffset64,
    GotPcRelative,
    GotPcRelative64,
}
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn apply<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>, kind: Kind) -> Result<bool> {
    let ApplyInput { job, obj, resolution, layout, off, rtype, sym_idx, symbol: s, addend: a, place: p, .. } = input;
    let target = InputSymbolId::new(job.section.file(), SymbolId::from_usize_unchecked(sym_idx));
    match kind {
        Kind::GotPc32 => {
            let v = sap(layout.got_base as i64, a, p);
            if check_i32(v).is_err() {
                input.range_error::<INSPECT>("out of range for R_X86_64_GOTPC32")?;
            }
            write32_at_off(dst, off, v as u32);
        }
        Kind::GotPc64 => write64_at_off(dst, off, sap(layout.got_base as i64, a, p) as u64),
        Kind::GotOffset64 => write64_at_off(dst, off, sap(s, a, layout.got_base as i64) as u64),
        Kind::Got32 => {
            let v = (layout
                .got_addr
                .wrapping_add(got_addr_offset(obj, resolution, layout, target)?)
                .wrapping_sub(layout.got_base) as i64)
                .wrapping_add(a);
            if check_i32(v).is_err() {
                input.range_error::<INSPECT>("out of range for R_X86_64_GOT32")?;
            }
            write32_at_off(dst, off, v as u32);
        }
        Kind::Got64 => {
            let slot = got_addr_offset(obj, resolution, layout, target)?;
            let v = layout.got_addr.wrapping_add(slot).wrapping_sub(layout.got_base).wrapping_add(a as u64);
            write64_at_off(dst, off, v);
        }
        Kind::GotPcRelative64 => {
            let slot = layout.got_addr.wrapping_add(got_addr_offset(obj, resolution, layout, target)?);
            write64_at_off(dst, off, sap(slot as i64, a, p) as u64);
        }
        Kind::PltOffset64 => {
            let sv = if s != 0 { input.preemptible_plt_target(s) } else { input.plt_target(s) };
            write64_at_off(dst, off, sap(sv, a, layout.got_base as i64) as u64);
        }
        Kind::GotPcRelative => {
            let may_relax = layout.x86_relax;
            let global = if may_relax { input.global_flags() } else { None };
            let pic = layout.pie || layout.shared;
            let use_kind = got_use(input, global, pic);
            let immediate = immediate(input, global, pic, use_kind);
            let nop = (layout.x86_call_nop.byte, layout.x86_call_nop.suffix);
            let relaxed = relax(dst, off, (rtype, use_kind), (pic, immediate), nop, (s, a, p));
            if !relaxed {
                let got_entry = layout.got_addr.wrapping_add(got_addr_offset(obj, resolution, layout, target)?);
                let v = sap(got_entry as i64, a, p);
                if check_i32(v).is_err() {
                    input.range_error::<INSPECT>("GOT out of range")?;
                }
                write32_at_off(dst, off, v as u32);
            }
        }
    }
    Ok(false)
}
/// Write a direct form of the instruction around a GOTPCREL field, or return
/// false for one that keeps its GOT slot. `immediate` prefers the value itself
/// to its distance in a MOV, and says that an operand of arithmetic is absolute.
#[cfg_attr(not(debug_assertions), inline(always))]
fn relax(
    dst: &mut [u8],
    off: usize,
    (rtype, use_kind): (u32, GotUse),
    (pic, immediate): (bool, bool),
    (nop, nop_after): (u8, bool),
    (s, a, p): (i64, i64, i64),
) -> bool {
    match use_kind {
        GotUse::RelaxMovToLea | GotUse::RelaxMov32ToLea => {
            dst[off - 2] = 0x8d;
            let v = sap(s, a, p);
            if needs_mov_fallback(v, rtype, immediate) {
                return rewrite_out_of_reach(dst, off, rtype, use_kind, (pic, immediate), (s, a, p));
            }
            write32_at_off(dst, off, v as u32);
            true
        }
        GotUse::RelaxAluToImmediate | GotUse::RelaxAlu32ToImmediate => {
            let GotWrite::Immediate(plan) = GotWrite::decide(use_kind, rtype, pic, immediate, (s, a, p)) else {
                return false;
            };
            let value = plan.rewrite(dst, off);
            write32_at_off(dst, off, value);
            true
        }
        GotUse::RelaxCallToDirect => {
            let (call, disp, pad, v) =
                if nop_after { (0, 1, 5, sap(s, a, p).wrapping_add(1)) } else { (1, 2, 0, sap(s, a, p)) };
            if check_i32(v).is_err() {
                return false;
            }
            // Keep the direct call and its padding inside the six-byte indirect call.
            let inst = &mut dst[off - 2..off + 4];
            inst[pad] = nop;
            inst[call] = 0xe8;
            write32_at_off(inst, disp, v as u32);
            true
        }
        GotUse::RelaxJumpToDirect => {
            let value = sap(s, a, p).wrapping_add(1);
            if check_i32(value).is_err() {
                return false;
            }
            let inst = &mut dst[off - 2..off + 4];
            inst[0] = 0xe9;
            write32_at_off(inst, 1, value as u32);
            inst[5] = 0x90;
            true
        }
        GotUse::Slot => false,
    }
}
/// How the instruction around a GOTPCREL field can do without its GOT slot.
#[inline(always)]
fn got_use(input: ApplyInput<'_, '_>, global: Option<u8>, pic: bool) -> GotUse {
    let ApplyInput { obj, layout, .. } = input;
    let symbol = &obj.symbols[input.sym_idx];
    if !layout.x86_relax || !gotpcrel_relaxable(global, symbol, pic, !layout.iplt.keys.is_empty()) {
        return GotUse::Slot;
    }
    let executable = obj.sections[input.job.section.section().index()].sh_flags & SHF_EXECINSTR != 0;
    classify_gotpcrel_for(input.rtype, input.src, input.rela.r_offset, input.addend, executable, layout.lld)
}
/// Whether a MOV should load the value itself, or an operand of arithmetic is absolute.
#[inline(always)]
fn immediate(input: ApplyInput<'_, '_>, global: Option<u8>, pic: bool, use_kind: GotUse) -> bool {
    match use_kind {
        // An in-range legacy MOV always stays a LEA, even when GNU policy
        // would prefer an immediate for GOTPCRELX.
        GotUse::RelaxMovToLea | GotUse::RelaxMov32ToLea => {
            if pic {
                return false;
            }
            if !input.layout.lld {
                return true;
            }
            absolute(input, global)
        }
        GotUse::RelaxAluToImmediate | GotUse::RelaxAlu32ToImmediate => absolute(input, global),
        GotUse::RelaxCallToDirect | GotUse::RelaxJumpToDirect | GotUse::Slot => false,
    }
}
/// Whether the symbol has a value that does not move with the image.
#[inline(always)]
fn absolute(input: ApplyInput<'_, '_>, global: Option<u8>) -> bool {
    match global {
        Some(flags) => absolute_global(flags),
        None => input.obj.symbols[input.sym_idx].is_abs(),
    }
}
#[inline]
fn needs_mov_fallback(displacement: i64, rtype: u32, prefer_immediate: bool) -> bool {
    check_i32(displacement).is_err() || prefer_immediate && Relaxation::for_relocation(rtype).is_some()
}

#[cold]
#[inline(never)]
fn rewrite_out_of_reach(
    dst: &mut [u8],
    off: usize,
    rtype: u32,
    kind: GotUse,
    (pic, absolute): (bool, bool),
    (s, a, p): (i64, i64, i64),
) -> bool {
    match GotWrite::decide(kind, rtype, pic, absolute, (s, a, p)) {
        GotWrite::Immediate(plan) => {
            let value = plan.rewrite(dst, off);
            write32_at_off(dst, off, value);
            true
        }
        GotWrite::PcRelative => {
            write32_at_off(dst, off, sap(s, a, p) as u32);
            true
        }
        GotWrite::Slot => {
            dst[off - 2] = 0x8b;
            false
        }
    }
}
/// `S + A - P`, wrapping like release builds and the reference linkers.
#[inline(always)]
fn sap(s: i64, a: i64, p: i64) -> i64 {
    s.wrapping_add(a).wrapping_sub(p)
}
