//! Machine code for Mach-O import and selector stubs.
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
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
        .map_err(|_| anyhow::anyhow!("Mach-O stub at {stub_addr:#x} cannot reach its GOT slot at {slot_addr:#x}"))
}

// Keep the reachability decision and the emitted bytes together so the Lean
// proof can check every address pair without formatting a diagnostic.
fn encode_stub(out: &mut [u8], arch: Arch, field: usize, stub_addr: u64, slot_addr: u64) -> Result<(), Failure> {
    match arch {
        Arch::Arm64 => {
            // adrp x16, slot@page; ldr x16,[x16,slot@pageoff]; br x16.
            let pages = Pc::at(stub_addr, 0).pages(slot_addr);
            if !(-(1 << 20)..1 << 20).contains(&pages) {
                return Err(Failure::DoesNotFit);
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
            let rel = i32::try_from(Pc::at(stub_addr, 6).displacement(slot_addr)).map_err(|_| Failure::DoesNotFit)?;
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
    Ok(())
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
    encode_objc_stub_small(out, field, pc, selref, dispatcher).map_err(|error| match error {
        OutOfReach::Selector => anyhow::anyhow!("Objective-C selector reference out of ADRP range"),
        OutOfReach::Dispatcher => anyhow::anyhow!("Objective-C dispatcher out of branch range"),
    })
}

enum OutOfReach {
    Selector,
    Dispatcher,
}

fn encode_objc_stub_small(
    out: &mut [u8],
    field: usize,
    pc: u64,
    selref: u64,
    dispatcher: u64,
) -> Result<(), OutOfReach> {
    let page = Pc::at(pc, 0).pages(selref);
    if !(-0x10_0000..0x10_0000).contains(&page) {
        return Err(OutOfReach::Selector);
    }
    let branch = Pc::at(pc, 8).displacement(dispatcher);
    if branch & 3 != 0 || !(-0x800_0000..0x800_0000).contains(&branch) {
        return Err(OutOfReach::Dispatcher);
    }
    Le::put_at::<u32>(out, field, bald_aarch64_encoding::patch_adr(0x9000_0001, page));
    Le::put_at::<u32>(
        out,
        field + 4,
        bald_aarch64_encoding::patch_field(0xf940_0021, 10, 12, ((selref & 0xfff) >> 3) as u32),
    );
    Le::put_at::<u32>(out, field + 8, 0x1400_0000 | ((branch >> 2) as u32 & 0x3ff_ffff));
    Ok(())
}

/// An x86-64 selector stub, as ld64.lld writes it: load the selector
/// reference into %rsi, then jump through `_objc_msgSend`'s GOT slot. The
/// caller checks that both are in reach.
pub fn write_objc_stub_x86_64(out: &mut [u8], field: usize, stub: u64, selref: u64, msg_send_slot: u64) {
    // movq selref(%rip), %rsi: 48 8b 35 <rel32>; jmpq *slot(%rip): ff 25 <rel32>.
    out[field] = 0x48;
    Le::put_at::<u16>(out, field + 1, 0x358b);
    Le::put_at::<u32>(out, field + 3, Pc::at(stub, 7).displacement(selref) as u32);
    Le::put_at::<u16>(out, field + 7, 0x25ff);
    Le::put_at::<u32>(out, field + 9, Pc::at(stub, 13).displacement(msg_send_slot) as u32);
}

/// An ARM selector stub. It materializes the PC-relative addresses of the
/// selector and dispatcher slots, whose distances follow the code.
pub fn write_objc_stub_arm(out: &mut [u8], field: usize, stub: u64, selref: u64, msg_send_slot: u64) {
    Le::put_at::<u32>(out, field, 0xe59f_1010); // ldr r1, [pc, #16]
    Le::put_at::<u32>(out, field + 4, 0xe08f_1001); // add r1, pc, r1
    Le::put_at::<u32>(out, field + 8, 0xe591_1000); // ldr r1, [r1]
    Le::put_at::<u32>(out, field + 12, 0xe59f_c008); // ldr r12, [pc, #8]
    Le::put_at::<u32>(out, field + 16, 0xe08f_c00c); // add r12, pc, r12
    Le::put_at::<u32>(out, field + 20, 0xe59c_f000); // ldr pc, [r12]
    Le::put_at::<u32>(out, field + 24, Pc::at(stub, 12).displacement(selref) as u32);
    Le::put_at::<u32>(out, field + 28, Pc::at(stub, 24).displacement(msg_send_slot) as u32);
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
fn selector_stubs_hold_both_distances() {
    let mut out = [0; 14];
    write_objc_stub_x86_64(&mut out, 1, 0x1000, 0x3007, 0x100d);
    assert_eq!(out, [0, 0x48, 0x8b, 0x35, 0, 0x20, 0, 0, 0xff, 0x25, 0, 0, 0, 0]);
    let mut out = [0; 32];
    write_objc_stub_arm(&mut out, 0, 0x1000, 0x300c, 0x1000);
    let words: Vec<u32> = (0..8).map(|i| Le::get_at(&out, i * 4)).collect();
    assert_eq!(words[..6], [0xe59f_1010, 0xe08f_1001, 0xe591_1000, 0xe59f_c008, 0xe08f_c00c, 0xe59c_f000]);
    assert_eq!(words[6..], [0x2000, 0xffff_ffe8]);
}

#[test]
fn compact_selector_stubs_refuse_distant_targets() {
    let mut out = [0; 12];
    write_objc_stub_small(&mut out, 0, 0x1_0000_0000, 0x1_ffff_f000, 0x1_0800_0004).unwrap();
    for (selref, dispatcher) in
        [(0x2_0000_0000, 0x1_0000_0000), (0x1_0000_0000, 0x1_0800_0008), (0x1_0000_0000, 0x1_0000_000a)]
    {
        write_objc_stub_small(&mut out, 0, 0x1_0000_0000, selref, dispatcher).unwrap_err();
    }
}

#[test]
fn stubs_refuse_slots_out_of_reach() {
    let mut out = [0; 12];
    write_stub(&mut out, Arch::X86_64, 0, 0x1_0000_0000, 0x1_7fff_f000).unwrap();
    write_stub(&mut out, Arch::X86_64, 0, 0x1_0000_0000, 0x1_9000_1000).unwrap_err();
    write_stub(&mut out, Arch::Arm64, 0, 0x1_0000_0000, 0x1_ffff_f000).unwrap();
    write_stub(&mut out, Arch::Arm64, 0, 0x1_0000_0000, 0x2_0000_0000).unwrap_err();
}
