//! ELFv2 glink keeps the caller's LR in r0 while acquiring its own PC.
use anyhow::Result;
use bald_elf_types::Arch;
use bald_error::implementation::missing;
use bald_layout_script_types::EhFrames;
use bald_layout_types::PltSections;
use bald_plt_unwind_types::{Hints, Plan};

const CIE_SIZE: usize = 20;

pub(super) fn attach(eh: &mut EhFrames, plt: PltSections, arch: Arch, hints: Hints) -> Result<()> {
    let big = arch.big_endian();
    let mut plan = Box::new(Plan {
        wide: hints.wide,
        x64: true,
        big,
        fde: CIE_SIZE as u8,
        // The resolver and lazy branch stubs precede the ordinary and
        // NOTOC call stubs, whose different instruction streams are outside
        // this program. PLT0's initial tail does not change LR or SP.
        ..super::empty_plan(eh, plt.code, plt.header_size)
    });
    write_cie(&mut plan);
    put32(&mut plan.bytes[CIE_SIZE + 4..CIE_SIZE + 8], (CIE_SIZE + 4) as u32, big);
    let start = program_start(&plan);
    // mflr r0 completes at resolver+4. The bcl overwrites LR, then mtlr
    // restores it three instructions later. CIE instruction alignment is 4.
    let v1 = arch == Arch::Ppc64V1;
    let resolver = if v1 { bald_elf_ppc64::V1_PLT_RESOLVER } else { bald_elf_ppc64::PLT_RESOLVER };
    let saved = ((resolver + 4) / 4) as u8;
    let program = [0x40 + saved, 0x09, 65, if v1 { 12 } else { 0 }, 0x43, 0x06, 65];
    plan.bytes[start..start + program.len()].copy_from_slice(&program);
    let len = (start + program.len()).next_multiple_of(8);
    put32(&mut plan.bytes[CIE_SIZE..CIE_SIZE + 4], (len - CIE_SIZE - 4) as u32, big);
    plan.len = len as u8;
    eh.size = plan
        .offset
        .checked_add(len as u64)
        .and_then(|n| n.checked_add(4))
        .ok_or_else(|| missing("generated PPC64 glink unwind size overflows"))?;
    eh.fde_count = eh.fde_count.checked_add(1).ok_or_else(|| missing("generated PPC64 glink FDE count overflows"))?;
    plan.next = eh.generated.take();
    eh.generated = Some(plan);
    Ok(())
}

/// Glink uses a 20-byte CIE. A standalone stub pads it to 24 bytes.
/// The FDE starts after that padding, which counts toward the CIE length.
pub(super) fn write_cie(plan: &mut Plan) {
    put32(&mut plan.bytes[..4], u32::from(plan.fde) - 4, plan.big);
    let encoding = if plan.wide { 0x1c } else { 0x1b };
    plan.bytes[4..CIE_SIZE].copy_from_slice(&[0, 0, 0, 0, 1, b'z', b'R', 0, 4, 0x78, 65, 1, encoding, 0x0c, 1, 0]);
}

pub(super) fn program_start(plan: &Plan) -> usize {
    plan.pc_offset() + 2 * if plan.wide { 8 } else { 4 } + 1
}

pub(super) fn put32(out: &mut [u8], value: u32, big: bool) {
    out.copy_from_slice(&if big { value.to_be_bytes() } else { value.to_le_bytes() });
}
