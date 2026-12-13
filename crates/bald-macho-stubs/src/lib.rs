//! Machine code for Mach-O import and selector stubs.
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_core::Arch;
pub fn write_stub(out: &mut [u8], arch: Arch, field: usize, stub_addr: u64, slot_addr: u64) {
    match arch {
        Arch::Arm64 => {
            // adrp x16, slot@page; ldr x16,[x16,slot@pageoff]; br x16.
            let page_s = slot_addr & !0xfff;
            let page_p = stub_addr & !0xfff;
            let disp = page_s as i64 - page_p as i64;
            Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0010, disp >> 12));
            let off12 = ((slot_addr & 0xfff) >> 3) as u32;
            Le::put_at::<u32>(out, field + 4, 0xf940_0210 | (off12 << 10));
            Le::put_at::<u32>(out, field + 8, 0xd61f_0200);
        }
        Arch::X86_64 => {
            // jmpq *disp(%rip): ff 25 <rel32 to the GOT slot from end of insn>.
            out[field] = 0xff;
            out[field + 1] = 0x25;
            let rel = slot_addr as i64 - (stub_addr as i64 + 6);
            Le::put_at::<u32>(out, field + 2, rel as u32);
        }
        Arch::Arm => {
            bald_macho_arm::thumb_tail_entry(&mut out[field..field + bald_macho_arm::IMPORT_STUB_SIZE]);
            // ld64's picsymbolstub: load the slot delta, add pc, jump through it.
            Le::put_at::<u32>(out, field, 0xe59f_c004); // ldr r12, [pc, #4]
            Le::put_at::<u32>(out, field + 4, 0xe08f_c00c); // add r12, pc, r12
            Le::put_at::<u32>(out, field + 8, 0xe59c_f000); // ldr pc, [r12]
            Le::put_at::<u32>(out, field + 12, slot_addr.wrapping_sub(stub_addr + 12) as u32);
        }
    }
}

/// Apple Clang names these undefined call targets `_objc_msgSend$selector`.
/// The linker-defined stub loads the selector reference into x1, then jumps
/// through `_objc_msgSend`'s GOT slot.
pub fn write_objc_stub(out: &mut [u8], field: usize, stub_addr: u64, selector_ref_addr: u64, msg_send_slot_addr: u64) {
    let write_adrp = |out: &mut [u8], field: usize, reg: u32, target: u64, pc: u64| {
        let disp = (target & !0xfff) as i64 - (pc & !0xfff) as i64;
        Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0000 | reg, disp >> 12));
    };
    write_adrp(out, field, 1, selector_ref_addr, stub_addr);
    Le::put_at::<u32>(
        out,
        field + 4,
        bald_aarch64_encoding::patch_field(0xf940_0021, 10, 12, ((selector_ref_addr & 0xfff) >> 3) as u32),
    );
    write_adrp(out, field + 8, 16, msg_send_slot_addr, stub_addr + 8);
    Le::put_at::<u32>(
        out,
        field + 12,
        bald_aarch64_encoding::patch_field(0xf940_0210, 10, 12, ((msg_send_slot_addr & 0xfff) >> 3) as u32),
    );
    Le::put_at::<u32>(out, field + 16, 0xd61f_0200);
    Le::put_at::<u32>(out, field + 20, 0xd420_0020);
    Le::put_at::<u32>(out, field + 24, 0xd420_0020);
    Le::put_at::<u32>(out, field + 28, 0xd420_0020);
}

/// The compact arm64 selector stub: load x1, then tail-branch to msgSend.
pub fn write_objc_stub_small(out: &mut [u8], field: usize, pc: u64, selref: u64, dispatcher: u64) -> Result<()> {
    let page = (selref & !0xfff).wrapping_sub(pc & !0xfff) as i64 >> 12;
    anyhow::ensure!((-0x10_0000..0x10_0000).contains(&page), "Objective-C selector reference out of ADRP range");
    let branch = dispatcher.wrapping_sub(pc + 8) as i64;
    anyhow::ensure!(
        branch % 4 == 0 && (-0x800_0000..0x800_0000).contains(&branch),
        "Objective-C dispatcher out of branch range"
    );
    Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0001, page));
    Le::put_at::<u32>(
        out,
        field + 4,
        bald_aarch64_encoding::patch_field(0xf940_0021, 10, 12, ((selref & 0xfff) >> 3) as u32),
    );
    Le::put_at::<u32>(out, field + 8, 0x1400_0000 | ((branch >> 2) as u32 & 0x3ff_ffff));
    Ok(())
}
