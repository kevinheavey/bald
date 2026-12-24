use crate::ApplyInput;
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_types::{InputSymbolId, SymbolId};
use bald_output_apply_util::{check_i32, pc32_value, write32_at_off, write64_at_off};
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Absolute64,
    PcRelative64,
    Absolute32,
    Signed32,
    PcRelative32,
    Absolute16,
    PcRelative16,
    Absolute8,
    PcRelative8,
    Size32,
    Size64,
}
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn apply<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>, kind: Kind) -> Result<bool> {
    let ApplyInput { job, obj, resolution, layout, off, sym_idx, symbol: s, addend: a, place: p, .. } = input;
    match kind {
        Kind::Absolute64 => {
            let value = if layout.applied_symbolic_word(obj, resolution, job, sym_idx) {
                // BFD leaves the word zero even with a nonzero RELA addend.
                // Syslinux's EFI loader adds S to the word already there.
                if layout.lld { input.rela.r_addend } else { 0 }
            } else {
                s.wrapping_add(a)
            };
            write64_at_off(dst, off, value as u64);
        }
        Kind::PcRelative64 => {
            let target = if layout.lld { s } else { input.preemptible_ifunc_target(s) };
            write64_at_off(dst, off, target.wrapping_add(a).wrapping_sub(p) as u64);
        }
        Kind::Absolute32 => {
            let v = if layout.symbolic_rela_word32(obj, resolution, job, sym_idx) { 0 } else { s.wrapping_add(a) };
            if v as u64 > u32::MAX as u64 {
                input.range_error::<INSPECT>("out of range for R_X86_64_32")?;
            }
            write32_at_off(dst, off, v as u32);
        }
        Kind::Signed32 => {
            let v = s.wrapping_add(a);
            if check_i32(v).is_err() {
                input.range_error::<INSPECT>("out of range for R_X86_64_32S")?;
            }
            write32_at_off(dst, off, v as u32);
        }
        Kind::PcRelative32 => {
            if loader_fills(input) {
                write32_at_off(dst, off, 0);
                return Ok(false);
            }
            let sv = branch_target(input);
            if let Some(field) = threaded_jump(input, sv) {
                write32_at_off(dst, off, field);
                return Ok(false);
            }
            let v = match pc32_value(sv, a, p) {
                Ok(value) => value,
                Err(_) => {
                    input.range_error::<INSPECT>("out of range (target too far)")?;
                    sv.wrapping_add(a).wrapping_sub(p) as u32
                }
            };
            write32_at_off(dst, off, v);
        }
        Kind::Absolute16 => {
            let v = s.wrapping_add(a);
            if !(if layout.lld { -0x8000 } else { -0x1_0000 }..0x1_0000).contains(&v) {
                input.range_error::<INSPECT>("out of range for R_X86_64_16")?;
            }
            Le::put_at(dst, off, v as u16);
        }
        Kind::PcRelative16 => {
            let v = s.wrapping_add(a).wrapping_sub(p);
            let (low, high) = if layout.lld { (-0x8000, 0x8000) } else { (-0x1_0000, 0x1_0000) };
            if !(low..high).contains(&v) {
                input.range_error::<INSPECT>("out of range for R_X86_64_PC16")?;
            }
            Le::put_at(dst, off, v as i16);
        }
        Kind::Absolute8 => {
            let v = s.wrapping_add(a);
            if !(if layout.lld { -0x80 } else { -0x100 }..0x100).contains(&v) {
                input.range_error::<INSPECT>("out of range for R_X86_64_8")?;
            }
            dst[off] = v as u8;
        }
        Kind::PcRelative8 => {
            let v = s.wrapping_add(a).wrapping_sub(p);
            if v < i8::MIN as i64 || v > i8::MAX as i64 {
                input.range_error::<INSPECT>("out of range for R_X86_64_PC8")?;
            }
            dst[off] = v as i8 as u8;
        }
        Kind::Size32 => {
            let v = size(input).map_or(0, |size| (size as i64).wrapping_add(a));
            if bald_output_apply_util::check_word32(v, layout.lld).is_err() {
                input.range_error::<INSPECT>("out of range for R_X86_64_SIZE32")?;
            }
            write32_at_off(dst, off, v as u32);
        }
        Kind::Size64 => write64_at_off(dst, off, size(input).map_or(0, |size| size.wrapping_add_signed(a))),
    }
    Ok(false)
}
/// Whether the dynamic record for a symbolic PC32 field supplies its value,
/// rather than a direct reference or the ifunc's own PLT entry.
#[inline(always)]
fn loader_fills(input: ApplyInput<'_, '_>) -> bool {
    let ApplyInput { job, obj, resolution, layout, sym_idx, .. } = input;
    if !layout.shared
        || layout.lld
        || input.rtype != bald_elf_types::R_X86_64_PC32
        || !layout.symbolic_rela_word(obj, resolution, job, sym_idx)
    {
        return false;
    }
    let global = resolution.file_globals[job.section.file().index()][sym_idx - obj.first_global];
    if layout.global_flags[global.index()] & bald_reloc_scan::GF_RELAXABLE != 0 {
        return false;
    }
    let Some(origin) = resolution.globals[global.index()].def.section() else {
        return true;
    };
    let kind = layout.files[origin.file.index()].symbols[origin.sym.index()].sym_type();
    if kind != bald_elf_types::STT_GNU_IFUNC {
        return true;
    }
    let Some(dynamic) = input.shared_dyn else {
        return true;
    };
    dynamic.plt_addr(layout.outsecs, global).is_none()
}
/// Where a PC32 or PLT32 field leads: the symbol, or its PLT entry.
#[inline(always)]
fn branch_target(input: ApplyInput<'_, '_>) -> i64 {
    let ApplyInput { job, obj, resolution, layout, sym_idx, symbol, .. } = input;
    if symbol != 0 || input.rtype != bald_elf_types::R_X86_64_PLT32 {
        return input.preemptible_plt_target(symbol);
    }
    let plt = bald_output_apply_routing::plt_address(obj, resolution, layout, job, sym_idx);
    input.preemptible_plt_target(plt.unwrap_or(symbol))
}
/// The field of a branch that can skip a jump at its target.
#[inline(always)]
fn threaded_jump(input: ApplyInput<'_, '_>, target: i64) -> Option<u32> {
    if input.rtype != bald_elf_types::R_X86_64_PLT32 {
        return None;
    }
    // The relocation addend includes the field's -4 bias, even for a named
    // symbol. Only the complete destination can be threaded: f+5 need not
    // execute the jump at f.
    let target = target.wrapping_add(input.addend).wrapping_add(4);
    let destination = input.branch_routes?.get(target as u64)?;
    if !bald_output_apply_util::x86_branch_field(input.src, input.rela.r_offset as usize) {
        return None;
    }
    pc32_value(destination as i64, -4, input.place).ok()
}
#[inline(always)]
fn size(input: ApplyInput<'_, '_>) -> Option<u64> {
    let section = input.job.section.section();
    let symbol = InputSymbolId::new(input.job.section.file(), SymbolId::from_usize_unchecked(input.sym_idx));
    (input.layout).size_in_place(input.obj, input.resolution, section, symbol)
}
