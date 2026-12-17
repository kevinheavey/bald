//! Machine code for Mach-O import and selector stubs.
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_core::Arch;
use std::num::Wrapping;

/// The displacement is signed; the addresses and PC bias wrap modulo 2^64.
struct Pc(Wrapping<u64>);
impl Pc {
    fn at(addr: u64, bias: u64) -> Self {
        Self(Wrapping(addr) + Wrapping(bias))
    }
    fn displacement(self, target: u64) -> i64 {
        (Wrapping(target) - self.0).0 as i64
    }
    fn pages(self, target: u64) -> i64 {
        let mask = Wrapping(!0xfff);
        ((Wrapping(target) & mask) - (self.0 & mask)).0 as i64 >> 12
    }
}
/// An import stub at `stub_addr` jumping through the slot at `slot_addr`;
/// an error when the slot lies out of the instruction's reach.
pub fn write_stub(out: &mut [u8], arch: Arch, field: usize, stub_addr: u64, slot_addr: u64) -> Result<()> {
    encode_stub(out, arch, field, stub_addr, slot_addr)
        .ok_or_else(|| anyhow::anyhow!("Mach-O stub at {stub_addr:#x} cannot reach its GOT slot at {slot_addr:#x}"))
}

// Keep the reachability decision and the emitted bytes together so Kani
// can check every address pair without formatting a diagnostic.
fn encode_stub(out: &mut [u8], arch: Arch, field: usize, stub_addr: u64, slot_addr: u64) -> Option<()> {
    match arch {
        Arch::Arm64 => {
            // adrp x16, slot@page; ldr x16,[x16,slot@pageoff]; br x16.
            let pages = Pc::at(stub_addr, 0).pages(slot_addr);
            if !(-(1 << 20)..1 << 20).contains(&pages) {
                return None;
            }
            Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0010, pages));
            let off12 = ((slot_addr & 0xfff) >> 3) as u32;
            Le::put_at::<u32>(out, field + 4, 0xf940_0210 | (off12 << 10));
            Le::put_at::<u32>(out, field + 8, 0xd61f_0200);
        }
        Arch::X86_64 => {
            // jmpq *disp(%rip): ff 25 <rel32 to the GOT slot from end of insn>.
            out[field] = 0xff;
            out[field + 1] = 0x25;
            let rel = i32::try_from(Pc::at(stub_addr, 6).displacement(slot_addr)).ok()?;
            Le::put_at::<u32>(out, field + 2, rel as u32);
        }
        Arch::Arm => {
            // ld64's picsymbolstub: load the slot delta, add pc, jump through it.
            Le::put_at::<u32>(out, field, 0xe59f_c004); // ldr r12, [pc, #4]
            Le::put_at::<u32>(out, field + 4, 0xe08f_c00c); // add r12, pc, r12
            Le::put_at::<u32>(out, field + 8, 0xe59c_f000); // ldr pc, [r12]
            Le::put_at::<u32>(out, field + 12, Pc::at(stub_addr, 12).displacement(slot_addr) as u32);
        }
    }
    Some(())
}

/// Apple Clang names these undefined call targets `_objc_msgSend$selector`.
/// The linker-defined stub loads the selector reference into x1, then jumps
/// through `_objc_msgSend`'s GOT slot.
pub fn write_objc_stub(out: &mut [u8], field: usize, stub_addr: u64, selector_ref_addr: u64, msg_send_slot_addr: u64) {
    let write_adrp = |out: &mut [u8], field: usize, reg: u32, target: u64, pc: Pc| {
        Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0000 | reg, pc.pages(target)));
    };
    write_adrp(out, field, 1, selector_ref_addr, Pc::at(stub_addr, 0));
    Le::put_at::<u32>(
        out,
        field + 4,
        bald_aarch64_encoding::patch_field(0xf940_0021, 10, 12, ((selector_ref_addr & 0xfff) >> 3) as u32),
    );
    write_adrp(out, field + 8, 16, msg_send_slot_addr, Pc::at(stub_addr, 8));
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
    let page = Pc::at(pc, 0).pages(selref);
    anyhow::ensure!((-0x10_0000..0x10_0000).contains(&page), "Objective-C selector reference out of ADRP range");
    let branch = Pc::at(pc, 8).displacement(dispatcher);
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

#[test]
fn displacements_wrap_before_becoming_signed() {
    let boundary = 1 << 63;
    assert_eq!(Pc::at(boundary - 8, 0).pages(boundary), 1);
    assert_eq!(Pc::at(boundary, 0).pages(boundary - 8), -1);
    assert_eq!(Pc::at(u64::MAX - 7, 8).displacement(4), 4);
    write_objc_stub_small(&mut [0; 12], 0, u64::MAX - 7, 0, 4).unwrap();
    let mut out = [0; 16];
    write_stub(&mut out, Arch::Arm, 0, u64::MAX - 11, 4).unwrap();
    assert_eq!(Le::get_at::<u32>(&out, 12), 4);
}

#[test]
fn stubs_refuse_slots_out_of_reach() {
    let mut out = [0; 12];
    write_stub(&mut out, Arch::X86_64, 0, 0x1_0000_0000, 0x1_7fff_f000).unwrap();
    write_stub(&mut out, Arch::X86_64, 0, 0x1_0000_0000, 0x1_9000_1000).unwrap_err();
    write_stub(&mut out, Arch::Arm64, 0, 0x1_0000_0000, 0x1_ffff_f000).unwrap();
    write_stub(&mut out, Arch::Arm64, 0, 0x1_0000_0000, 0x2_0000_0000).unwrap_err();
}

#[cfg(kani)]
mod proofs;
