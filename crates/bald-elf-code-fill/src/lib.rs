use bald_elf_loongarch as la;
use bald_elf_types::Arch;
use bald_failure::Failure;

/// Fill executable padding with the target's GNU default: multi-byte no-ops
/// on x86-64 (so objtool stays synchronized), two-byte ones on i386, zeros on ARM and RISC-V.
///
/// `at` is `dst`'s file offset (or any position with its alignment): no-ops
/// start on an instruction boundary, and bytes before the first boundary and
/// after the last whole no-op are zeroed.
pub fn code_fill(arch: Arch, dst: &mut [u8], at: u64) {
    code_fill_for(arch, false, dst, at);
}

/// Whether output section `name` takes LLD's trap padding (`code_fill_for`'s
/// `lld`) rather than no-ops. glibc's crti/crtn build `.init` and `.fini`
/// from fragments that execution falls through, so any padding between them
/// must execute (gold PRs 10419, 13617, 18975), whichever personality links.
pub fn traps(lld: bool, name: &[u8]) -> bool {
    lld && !matches!(name, b".init" | b".fini")
}

/// Select LLD's target padding or GNU's default instruction fill.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn code_fill_for(arch: Arch, lld: bool, dst: &mut [u8], at: u64) {
    if lld && arch.is_x86_family() {
        dst.fill(0xcc);
        return;
    }
    match arch {
        // The multi-byte no-ops binutils emits, longest first. Ten is the
        // longest form it uses, and a 13-byte gap comes out as 10 + 3 —
        // which is what ld writes.
        // i386 code may run on CPUs before the i686, which lack the long
        // `0f 1f` no-ops (GNU ld PR 13675): pad with `xchg %ax,%ax` and
        // `nop`, which every x86 decodes.
        Arch::X86 => {
            let (pairs, tail) = dst.as_chunks_mut::<2>();
            pairs.fill([0x66, 0x90]);
            tail.fill(0x90);
        }
        Arch::X86_64 | Arch::X32 => {
            const NOPS: [&[u8]; 10] = [
                &[0x90],
                &[0x66, 0x90],
                &[0x0f, 0x1f, 0x00],
                &[0x0f, 0x1f, 0x40, 0x00],
                &[0x0f, 0x1f, 0x44, 0x00, 0x00],
                &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
                &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
                &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
            ];
            if dst.is_empty() {
                return;
            }
            let (chunks, tail) = dst.as_chunks_mut::<10>();
            chunks.fill([0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]);
            if !tail.is_empty() {
                tail.copy_from_slice(NOPS[tail.len() - 1]);
            }
        }
        // 32-bit ARM code is padded with zeros, as GNU ld pads it: an ARM
        // no-op would sit after Thumb code too, and in a relocatable armeb
        // (BE32) object its bytes would also be in the wrong order.
        Arch::Arm | Arch::ArmBe => dst.fill(if lld { 0xd4 } else { 0 }),
        // GNU ld's own scripts fill with no-ops, for zero is an undefined
        // instruction; instructions are little-endian on either variant.
        Arch::Aarch64 | Arch::Aarch64Be if !lld => fill_instructions(dst, at, bald_aarch64_encoding::NOP.to_le_bytes()),
        Arch::Aarch64 | Arch::Aarch64Be | Arch::Amdgpu => dst.fill(0),
        // RISC-V padding is zeros too: GNU ld's default and its scripts give
        // no fill pattern, and BFD's RISC-V fill is zeros, as is ld.lld's.
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => dst.fill(0),
        // Fixed-width instructions: a whole number of no-ops, and anything
        // left over is zeroed: the output may be an old image's mapping.
        Arch::LoongArch64 | Arch::LoongArch32 | Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 | Arch::Ppc32 => {
            if lld {
                let trap = match arch {
                    Arch::LoongArch64 | Arch::LoongArch32 => la::BREAK.to_le_bytes(),
                    Arch::Ppc64 => 0x7fe0_0008u32.to_le_bytes(),
                    Arch::Ppc64V1 | Arch::Ppc64Be | Arch::Ppc32 => 0x7fe0_0008u32.to_be_bytes(),
                    _ => unreachable!(),
                };
                fill_pattern(dst, trap);
                return;
            }
            let nop: [u8; 4] = match arch {
                Arch::LoongArch64 | Arch::LoongArch32 => la::NOP.to_le_bytes(),
                Arch::Ppc64 => bald_elf_ppc64::NOP.to_le_bytes(),
                Arch::Ppc64V1 | Arch::Ppc64Be => bald_elf_ppc64::NOP.to_be_bytes(),
                Arch::Ppc32 => bald_elf_ppc32::NOP.to_be_bytes(),
                _ => unreachable!(),
            };
            let (_, dst) = unaligned_lead(dst, at, 4);
            let (chunks, tail) = dst.as_chunks_mut::<4>();
            chunks.fill(nop);
            tail.fill(0);
        }
        // LLD deliberately uses 0707, a no-op on s390x: glibc joins
        // executable .init/.fini fragments by falling through their padding.
        Arch::S390x if lld => dst.fill(0x07),
        // Fixed halfword no-ops: SH, s390x `nopr`, and m68k.
        Arch::Sh4 | Arch::Sh4Be | Arch::S390x | Arch::M68k => {
            let nop = match arch {
                Arch::Sh4 => [0x09, 0x00],
                Arch::Sh4Be => [0x00, 0x09],
                Arch::S390x => [0x07, 0x00],
                Arch::M68k => [0x4e, 0x71],
                _ => unreachable!(),
            };
            fill_instructions(dst, at, nop);
        }
        Arch::Sparc64 if lld => dst.fill(0),
        Arch::Sparc64 => fill_instructions(dst, at, bald_elf_sparc64::NOP.to_be_bytes()),
    }
}

/// LLD restarts the target pattern at each gap, even an unaligned or partial
/// instruction. Unlike GNU instruction padding, no edge bytes are zeroed.
fn fill_pattern<const N: usize>(dst: &mut [u8], pattern: [u8; N]) {
    let (chunks, tail) = dst.as_chunks_mut::<N>();
    chunks.fill(pattern);
    tail.copy_from_slice(&pattern[..tail.len()]);
}

/// Zero partial instructions and repeat whole fixed-width no-ops.
fn fill_instructions<const N: usize>(dst: &mut [u8], at: u64, nop: [u8; N]) {
    let dst = unaligned_lead(dst, at, N as u64).1;
    let (chunks, tail) = dst.as_chunks_mut::<N>();
    tail.fill(0);
    chunks.fill(nop);
}

/// Split off and zero the bytes of `dst` (at `at`) before the first
/// `width`-aligned position; the rest is aligned.
fn unaligned_lead(dst: &mut [u8], at: u64, width: u64) -> (&mut [u8], &mut [u8]) {
    let lead = (at.wrapping_neg() & (width - 1)).min(dst.len() as u64) as usize;
    let (lead, rest) = dst.split_at_mut(lead);
    lead.fill(0);
    (lead, rest)
}

#[cfg(test)]
/// Fill the gaps before and between executable contents in a relocatable
/// output. `contents` are (output section, start, end) within the section,
/// in any order (an input may be placed before one copied earlier);
/// `offsets` are the sections' file offsets. `None` if a gap is out of range.
pub(crate) fn fill_gaps(
    arch: Arch,
    out: &mut [u8],
    contents: Vec<(usize, u64, u64)>,
    offsets: &[u64],
) -> Result<(), Failure> {
    fill_gaps_for(arch, false, |_| false, out, contents, offsets)
}

/// `traps` tells which output sections take trap padding (see [`traps`]).
pub fn fill_gaps_for(
    arch: Arch,
    lld: bool,
    traps: impl Fn(usize) -> bool,
    out: &mut [u8],
    mut contents: Vec<(usize, u64, u64)>,
    offsets: &[u64],
) -> Result<(), Failure> {
    // LLD uses LoongArch NOPs in -r output so later relaxation can consume
    // the padding, while a final image uses BREAK. Keep its per-gap phase.
    let loongarch_nop = lld && arch.is_loongarch();
    contents.sort_unstable();
    let mut reached = (usize::MAX, 0);
    for (section, start, end) in contents {
        let at = if reached.0 == section { reached.1 } else { 0 };
        if start > at {
            let from = usize::try_from(
                offsets.get(section).ok_or(Failure::DoesNotFit)?.checked_add(at).ok_or(Failure::DoesNotFit)?,
            )
            .map_err(|_| Failure::DoesNotFit)?;
            let to = from
                .checked_add(usize::try_from(start - at).map_err(|_| Failure::DoesNotFit)?)
                .ok_or(Failure::DoesNotFit)?;
            let gap = out.get_mut(from..to).ok_or(Failure::DoesNotFit)?;
            if loongarch_nop {
                fill_pattern(gap, la::NOP.to_le_bytes());
            } else {
                code_fill_for(arch, traps(section), gap, at);
            }
        }
        reached = (section, at.max(end));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{code_fill, code_fill_for, fill_gaps, fill_gaps_for};
    use bald_elf_types::Arch;

    #[test]
    fn no_ops_start_on_an_instruction_boundary_and_partial_ones_are_zeroed() {
        for arch in [Arch::Aarch64, Arch::Aarch64Be] {
            let mut gap = [0xff; 6];
            code_fill(arch, &mut gap, 0x100b6);
            assert_eq!(gap, [0, 0, 0x1f, 0x20, 0x03, 0xd5]);
            let mut gap = [0xff; 6];
            code_fill(arch, &mut gap, 0x100b8);
            assert_eq!(gap, [0x1f, 0x20, 0x03, 0xd5, 0, 0]);
            code_fill_for(arch, true, &mut gap, 0x100b8);
            assert_eq!(gap, [0; 6]);
        }
        for arch in [Arch::Arm, Arch::ArmBe] {
            let mut gap = [0xff; 6];
            code_fill(arch, &mut gap, 0x100b6);
            assert_eq!(gap, [0; 6]);
        }
        let mut gap = [0xff; 4];
        code_fill(Arch::Sh4, &mut gap, 1);
        assert_eq!(gap, [0, 0x09, 0x00, 0]);
        // RISC-V pads with zeros, as GNU ld and ld.lld do.
        for arch in [Arch::Riscv64, Arch::Riscv32, Arch::Riscv64Be] {
            let mut gap = [0xff; 9];
            code_fill(arch, &mut gap, 2);
            assert_eq!(gap, [0; 9]);
        }
        let mut gap = [0xff; 3];
        code_fill(Arch::X86_64, &mut gap, 3);
        assert_eq!(gap, [0x0f, 0x1f, 0x00]);
    }

    #[test]
    fn lld_patterns_restart_at_each_gap_and_keep_partial_instructions() {
        for (arch, pattern) in [
            (Arch::Arm, [0xd4; 4]),
            (Arch::ArmBe, [0xd4; 4]),
            (Arch::Ppc64, [0x08, 0x00, 0xe0, 0x7f]),
            (Arch::Ppc64Be, [0x7f, 0xe0, 0x00, 0x08]),
            (Arch::Ppc64V1, [0x7f, 0xe0, 0x00, 0x08]),
            (Arch::Ppc32, [0x7f, 0xe0, 0x00, 0x08]),
            (Arch::LoongArch64, [0x00, 0x00, 0x2a, 0x00]),
            (Arch::LoongArch32, [0x00, 0x00, 0x2a, 0x00]),
            (Arch::S390x, [0x07; 4]),
            (Arch::Sparc64, [0x00; 4]),
        ] {
            for at in 0..4 {
                for len in 0..12 {
                    let mut bytes = vec![0xa5; len];
                    code_fill_for(arch, true, &mut bytes, at);
                    assert_eq!(bytes, pattern.into_iter().cycle().take(len).collect::<Vec<_>>(), "{arch:?} {at} {len}");
                }
            }
        }
    }

    #[test]
    fn lld_relocatable_loongarch_uses_nops_without_zeroing_partial_edges() {
        for arch in [Arch::LoongArch64, Arch::LoongArch32] {
            let mut out = [0xaa; 12];
            assert_eq!(fill_gaps_for(arch, true, |_| true, &mut out, vec![(0, 8, 12), (0, 0, 3)], &[0]), Ok(()));
            assert_eq!(&out[3..8], &[0x00, 0x00, 0x40, 0x03, 0x00]);
            assert_eq!(&out[..3], &[0xaa; 3]);
            assert_eq!(&out[8..], &[0xaa; 4]);
        }
    }

    #[test]
    fn relocatable_gaps_are_found_whatever_order_inputs_were_copied_in() {
        // The second input is copied first: no-ops must not start from 0.
        let mut out = [0xaa; 16];
        assert_eq!(fill_gaps(Arch::Aarch64, &mut out, vec![(0, 8, 12), (0, 0, 2)], &[0]), Ok(()));
        assert_eq!(out[..8], [0xaa, 0xaa, 0, 0, 0x1f, 0x20, 0x03, 0xd5]);
        assert_eq!(out[8..], [0xaa; 8]);
    }
}
