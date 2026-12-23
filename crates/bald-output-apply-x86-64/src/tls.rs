use crate::ApplyInput;
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_got_key::GotEntry;
use bald_input_types::{InputSymbolId, SymbolId};
use bald_output_apply_util::{check_i32, write32_at_off, write64_at_off};
use bald_output_apply_x86_64_errors::reloc_err;
use bald_reloc::got_target;
use bald_reloc_scan::{GdForm, LdForm, tlsdesc_relaxable, tlsgd_form, tlsld_form};
#[inline(always)]
fn shared_initial_exec(input: ApplyInput<'_, '_>) -> bool {
    if !input.layout.shared || input.layout.lld {
        return false;
    }
    let target = got_target(
        input.obj,
        input.resolution,
        InputSymbolId::new(input.job.section.file(), SymbolId::from_u32(input.rela.sym())),
    );
    target.is_ok_and(|target| input.layout.got.get(&GotEntry::TpOff(target)).is_some())
}
#[derive(Clone, Copy)]
pub(crate) enum OffsetKind {
    Tp32,
    Tp64,
    Dtp32,
    Dtp64,
}
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Offset(OffsetKind),
    GotTpOffset,
    GeneralDynamic,
    LocalDynamic,
    Descriptor,
    DescriptorCall,
}
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn apply<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>, kind: Kind) -> Result<bool> {
    match kind {
        Kind::Offset(kind) => {
            apply_offset::<INSPECT>(dst, input, kind)?;
            Ok(false)
        }
        Kind::GotTpOffset => {
            apply_got_tp_offset::<INSPECT>(dst, input)?;
            Ok(false)
        }
        Kind::GeneralDynamic => apply_general_dynamic::<INSPECT>(dst, input),
        Kind::LocalDynamic => apply_local_dynamic::<INSPECT>(dst, input),
        Kind::Descriptor => {
            apply_descriptor::<INSPECT>(dst, input)?;
            Ok(false)
        }
        Kind::DescriptorCall => {
            apply_descriptor_call(dst, input);
            Ok(false)
        }
    }
}
enum TlsSlot {
    Index,
    Descriptor,
    TpOff,
    RelaxedTpOff,
}
#[inline(always)]
fn tls_entry(input: ApplyInput<'_, '_>, slot: TlsSlot) -> Result<i64> {
    let target = got_target(
        input.obj,
        input.resolution,
        InputSymbolId::new(input.job.section.file(), SymbolId::from_u32(input.rela.sym())),
    )?;
    let relaxed = tls_bias(input.layout.lld, input.addend);
    let (entry, bias) = match slot {
        TlsSlot::Index => (GotEntry::TlsIndex(target), 0),
        TlsSlot::Descriptor => (GotEntry::TlsDesc(target), 0),
        TlsSlot::TpOff => (GotEntry::TpOff(target), 0),
        // Only transitions to initial-exec fold the PC-relative bias into the address.
        TlsSlot::RelaxedTpOff => (GotEntry::TpOff(target), relaxed),
    };
    let offset = input.layout.got.offset_of(entry)?.wrapping_add_signed(bias);
    Ok(input.layout.got_addr.wrapping_add(offset) as i64)
}
#[inline(always)]
fn tls_bias(lld: bool, addend: i64) -> i64 {
    if lld { addend.wrapping_add(4) } else { 0 }
}
#[inline(always)]
fn local_offset(input: ApplyInput<'_, '_>) -> i64 {
    tls_symbol(input).wrapping_sub(input.thread_pointer).wrapping_add(tls_bias(input.layout.lld, input.addend))
}
#[inline(always)]
fn tls_symbol(input: ApplyInput<'_, '_>) -> i64 {
    input.layout.tls_symbol(
        input.obj,
        input.resolution,
        InputSymbolId::new(input.job.section.file(), SymbolId::from_u32(input.rela.sym())),
        input.symbol,
    )
}
#[inline(always)]
fn put_i32<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>, value: i64, what: &str) -> Result<()> {
    if check_i32(value).is_err() {
        input.range_error::<INSPECT>(what)?;
    }
    write32_at_off(dst, input.off, value as u32);
    Ok(())
}
#[inline(always)]
fn imported(input: ApplyInput<'_, '_>) -> bool {
    input.global_flags().is_some_and(|flags| flags & bald_reloc_scan::GF_INTERPOSABLE != 0)
}
#[inline(always)]
fn tp_offset(input: ApplyInput<'_, '_>) -> i64 {
    tls_symbol(input).wrapping_add(input.addend).wrapping_sub(input.thread_pointer)
}
#[inline(always)]
fn dtp_offset(input: ApplyInput<'_, '_>) -> i64 {
    input.symbol.wrapping_add(input.addend).wrapping_sub(dtp_base(input))
}
/// Whether relaxed local-dynamic code counts from the thread pointer, as in
/// GNU ld. For lld it counts from the block, whose size one `sub` takes off
/// the thread pointer: a signed immediate, which a block of 2 GiB does not fit.
#[inline(always)]
fn counts_from_thread_pointer(input: ApplyInput<'_, '_>) -> bool {
    !input.layout.lld || input.thread_pointer.wrapping_sub(input.dynamic_thread_pointer) > i64::from(i32::MAX)
}
/// The address that a DTPOFF field counts from.
#[inline(always)]
fn dtp_base(input: ApplyInput<'_, '_>) -> i64 {
    // GNU executable code consumes DTPOFF32/64 after LD -> LE relaxation.
    if !input.layout.shared
        && counts_from_thread_pointer(input)
        && input.obj.sections[input.job.section.section().index()].sh_flags & bald_elf_types::SHF_EXECINSTR != 0
    {
        return input.thread_pointer;
    }
    bald_output_apply_routing::tls::weak_dtp_base(
        input.obj,
        input.resolution,
        input.job.section.file(),
        input.sym_idx,
        input.dynamic_thread_pointer,
    )
}
#[cfg_attr(not(debug_assertions), inline(always))]
fn apply_offset<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>, kind: OffsetKind) -> Result<()> {
    match kind {
        OffsetKind::Tp32 => put_i32::<INSPECT>(dst, input, tp_offset(input), "TP offset out of range"),
        OffsetKind::Dtp32 => put_i32::<INSPECT>(dst, input, dtp_offset(input), "DTP offset out of range"),
        OffsetKind::Tp64 => {
            write64_at_off(dst, input.off, tp_offset(input) as u64);
            Ok(())
        }
        OffsetKind::Dtp64 => {
            write64_at_off(dst, input.off, dtp_offset(input) as u64);
            Ok(())
        }
    }
}
/// Make the instruction ahead of a GOTTPOFF field take the offset itself, if
/// it has such a form.
#[inline(always)]
fn rewrite_got_tp_offset(dst: &mut [u8], input: ApplyInput<'_, '_>) -> bool {
    let ApplyInput { src, rela, off, rtype, .. } = input;
    if rtype == bald_elf_types::R_X86_64_CODE_6_GOTTPOFF {
        let Some(prefix) = bald_x86_got_relax::evex_gottpoff_add(src, rela.r_offset, input.addend) else {
            return false;
        };
        dst[off - 6..off].copy_from_slice(&prefix);
        return true;
    }
    if !matches!(rtype, bald_elf_types::R_X86_64_GOTTPOFF | bald_elf_types::R_X86_64_CODE_4_GOTTPOFF) {
        return false;
    }
    let Some(rewrite) = bald_reloc_scan::gottpoff_relaxable(rtype, src, rela.r_offset) else {
        return false;
    };
    let apx = rtype == bald_elf_types::R_X86_64_CODE_4_GOTTPOFF;
    bald_reloc_scan::rewrite_gottpoff(dst, off, src, rela.r_offset as usize, rewrite, apx);
    true
}
#[cfg_attr(not(debug_assertions), inline(always))]
fn apply_got_tp_offset<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>) -> Result<()> {
    let ApplyInput { rtype, addend, place, .. } = input;
    if !input.layout.shared && !imported(input) && rewrite_got_tp_offset(dst, input) {
        return put_i32::<INSPECT>(dst, input, local_offset(input), "TP offset out of range");
    }
    if addend != -4 {
        return Err(reloc_err(
            input.obj,
            rtype,
            input.sym_idx,
            "initial-exec TLS GOT relocation requires the PC-relative -4 addend",
        ));
    }
    let slot = tls_entry(input, TlsSlot::TpOff)?;
    put_i32::<INSPECT>(dst, input, slot.wrapping_add(addend).wrapping_sub(place), "GOT out of range")
}
#[cfg_attr(not(debug_assertions), inline(always))]
fn apply_general_dynamic<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>) -> Result<bool> {
    let ApplyInput { obj, layout, src, rela, off, rtype, sym_idx, addend, place, .. } = input;
    let initial_exec = shared_initial_exec(input);
    if layout.shared && !initial_exec {
        let slot = tls_entry(input, TlsSlot::Index)?;
        put_i32::<INSPECT>(dst, input, slot.wrapping_add(addend).wrapping_sub(place), "GOT out of range")?;
        return Ok(false);
    }
    let Some(form) = tlsgd_form(src, rela.r_offset, obj.elf32) else {
        return Err(reloc_err(obj, rtype, sym_idx, "is not in a TLS code sequence that can be relaxed"));
    };
    let through_slot = imported(input) || initial_exec;
    write_general_dynamic(dst, off, obj.elf32, (form, through_slot));
    let field = match form {
        GdForm::Small => 8,
        GdForm::Large => 9,
    };
    let value = relaxed_offset(input, through_slot, field + 4)?;
    if check_i32(value).is_err() {
        let small = matches!(form, GdForm::Small);
        input.range_error::<INSPECT>(if small && through_slot {
            "GOT TP offset out of range"
        } else {
            "TP offset out of range"
        })?;
    }
    Le::put_at::<u32>(dst, off + field as usize, value as u32);
    Ok(true)
}
/// The TP offset itself, or how far its slot is from `next` bytes after the field.
#[inline(always)]
fn relaxed_offset(input: ApplyInput<'_, '_>, through_slot: bool, next: i64) -> Result<i64> {
    if !through_slot {
        return Ok(local_offset(input));
    }
    let slot = tls_entry(input, TlsSlot::RelaxedTpOff)?;
    Ok(slot.wrapping_sub(input.place).wrapping_sub(next))
}
/// The code that replaces a general-dynamic access, up to its four-byte field.
#[inline(always)]
fn write_general_dynamic(dst: &mut [u8], off: usize, x32: bool, (form, through_slot): (GdForm, bool)) {
    match form {
        // Through a slot `add off(%rip), %rax`, else `lea off(%rax), %rax`, as
        // GNU ld and lld write it.
        GdForm::Small => {
            let (op, modrm) = if through_slot { (0x03, 0x05) } else { (0x8d, 0x80) };
            if x32 {
                dst[off - 3..off + 8].copy_from_slice(&[0x64, 0x8b, 0x04, 0x25, 0, 0, 0, 0, 0x48, op, modrm]);
            } else {
                dst[off - 4..off + 8].copy_from_slice(&[0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0, 0x48, op, modrm]);
            }
        }
        // Large model: MOV FS, ADD/LEA TP offset, then a six-byte NOP.
        GdForm::Large => {
            const MOV_FS: [u8; 9] = [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0];
            const NOPW: [u8; 6] = [0x66, 0x0f, 0x1f, 0x44, 0, 0];
            dst[off - 3..off + 6].copy_from_slice(&MOV_FS);
            let access = if through_slot { [0x48, 0x03, 0x05] } else { [0x48, 0x8d, 0x80] };
            dst[off + 6..off + 9].copy_from_slice(&access);
            dst[off + 13..off + 19].copy_from_slice(&NOPW);
        }
    }
}
#[cfg_attr(not(debug_assertions), inline(always))]
fn apply_local_dynamic<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>) -> Result<bool> {
    let ApplyInput {
        obj,
        layout,
        src,
        rela,
        off,
        rtype,
        sym_idx,
        addend,
        place,
        thread_pointer,
        dynamic_thread_pointer,
        ..
    } = input;
    if layout.shared {
        let entry = layout.got_addr + layout.got.offset_of(GotEntry::TlsLdIndex)?;
        put_i32::<INSPECT>(dst, input, (entry as i64).wrapping_add(addend).wrapping_sub(place), "GOT out of range")?;
        return Ok(false);
    }
    // Module-relative DTPOFF32 code fields still need the block-start bias.
    let direct = counts_from_thread_pointer(input);
    let tls_size = if direct { 0 } else { (thread_pointer - dynamic_thread_pointer) as u32 };
    match tlsld_form(src, rela.r_offset) {
        // GNU ld writes the TP load alone, padded with data16 prefixes.
        Some(form @ (LdForm::Direct | LdForm::Indirect)) if direct => {
            const LE: [u8; 13] = [0x66, 0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0];
            let start = usize::from(matches!(form, LdForm::Direct));
            const X32: [u8; 13] = [0x66, 0x0f, 0x1f, 0x40, 0, 0x64, 0x8b, 0x04, 0x25, 0, 0, 0, 0];
            let bytes = if obj.elf32 { &X32 } else { &LE };
            dst[off - 3..off + 10 - start].copy_from_slice(&bytes[start..]);
        }
        Some(LdForm::Direct) => {
            const LE: [u8; 8] = [0x31, 0xc0, 0x64, 0x48, 0x8b, 0x00, 0x48, 0x2d];
            dst[off - 3..off + 5].copy_from_slice(&LE);
            Le::put_at::<u32>(dst, off + 5, tls_size);
        }
        Some(LdForm::Indirect) => {
            const LE: [u8; 9] = [0x48, 0x31, 0xc0, 0x64, 0x48, 0x8b, 0x00, 0x48, 0x2d];
            dst[off - 3..off + 6].copy_from_slice(&LE);
            Le::put_at::<u32>(dst, off + 6, tls_size);
        }
        Some(LdForm::Large) => {
            const LE: [u8; 11] = [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0, 0x48, 0x2d];
            const NOPL: [u8; 7] = [0x0f, 0x1f, 0x80, 0, 0, 0, 0];
            dst[off - 3..off + 8].copy_from_slice(&LE);
            Le::put_at::<u32>(dst, off + 8, tls_size);
            dst[off + 12..off + 19].copy_from_slice(&NOPL);
        }
        None => {
            return Err(reloc_err(obj, rtype, sym_idx, "is not in a TLS code sequence that can be relaxed"));
        }
    }
    Ok(true)
}
#[cfg_attr(not(debug_assertions), inline(always))]
fn apply_descriptor<const INSPECT: bool>(dst: &mut [u8], input: ApplyInput<'_, '_>) -> Result<()> {
    let ApplyInput { obj, layout, src, rela, off, rtype, sym_idx, addend, place, .. } = input;
    let initial_exec = shared_initial_exec(input);
    if layout.shared && !initial_exec {
        let slot = tls_entry(input, TlsSlot::Descriptor)?;
        return put_i32::<INSPECT>(dst, input, slot.wrapping_add(addend).wrapping_sub(place), "GOT out of range");
    }
    let apx = rtype == bald_elf_types::R_X86_64_CODE_4_GOTPC32_TLSDESC;
    if !tlsdesc_relaxable(src, rela.r_offset, apx, obj.elf32) {
        return Err(reloc_err(obj, rtype, sym_idx, "is not in a TLS code sequence that can be relaxed"));
    }
    if imported(input) || initial_exec {
        dst[off - 2] = 0x8b;
        let slot = tls_entry(input, TlsSlot::RelaxedTpOff)?;
        put_i32::<INSPECT>(dst, input, slot.wrapping_sub(4).wrapping_sub(place), "GOT TP offset out of range")?;
    } else {
        // DESC → LE: rebuild the prefix because the register moves to ModRM.rm.
        if apx {
            dst[off - 3] = bald_x86_got_relax::rex2_reg_to_rm(src[rela.r_offset as usize - 3]);
            dst[off - 1] = 0xc0 | ((src[rela.r_offset as usize - 1] >> 3) & 7);
        } else {
            let register = bald_reloc_scan::tlsdesc_register(src, rela.r_offset);
            dst[off - 3] = (src[rela.r_offset as usize - 3] & 0x48) | ((register >> 3) & 1);
            dst[off - 1] = 0xc0 | (register & 7);
        }
        dst[off - 2] = 0xc7;
        put_i32::<INSPECT>(dst, input, local_offset(input), "TP offset out of range")?;
    }
    Ok(())
}
#[inline(always)]
fn apply_descriptor_call(dst: &mut [u8], input: ApplyInput<'_, '_>) {
    if !input.layout.shared || shared_initial_exec(input) {
        // The scanner verified the entire call, including an optional addr32.
        if input.obj.elf32 && input.src[input.rela.r_offset as usize] == 0x67 {
            dst[input.off..input.off + 3].copy_from_slice(&[0x0f, 0x1f, 0]);
        } else {
            dst[input.off..input.off + 2].copy_from_slice(&[0x66, 0x90]);
        }
    }
}
