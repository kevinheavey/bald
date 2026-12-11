//! Landing pads a re-placing ELF patch writes back. A link that rewrites
//! them (`-z rewrite-endbr`) leaves a no-op where a function's address was
//! not taken; code a patch lays out may take it now.
use bald_elf_replace_arch::Machine;
use bald_elf_replace_image::Image;

/// Whether relocation `(kind, offset, _)` of `bytes` is a direct branch,
/// which needs no landing pad where it goes.
pub fn branch(machine: Machine, bytes: &[u8], (kind, offset, _): (u32, u64, i64)) -> bool {
    let at = usize::try_from(offset).unwrap_or(usize::MAX);
    match machine {
        Machine::X86_64 => {
            let before = |back: usize| at.checked_sub(back).and_then(|at| bytes.get(at)).copied();
            kind == bald_elf_types::R_X86_64_PLT32
                || kind == bald_elf_types::R_X86_64_PC32
                    && (matches!(before(1), Some(0xe8 | 0xe9))
                        || before(2) == Some(0x0f) && before(1).is_some_and(|op| op & 0xf0 == 0x80))
        }
        Machine::Aarch64 => matches!(
            kind,
            bald_elf_types::R_AARCH64_CALL26
                | bald_elf_types::R_AARCH64_JUMP26
                | bald_elf_types::R_AARCH64_CONDBR19
                | bald_elf_types::R_AARCH64_TSTBR14
        ),
        Machine::Riscv64 => true,
    }
}

/// The landing pad and the no-op that stands in for it on `machine`.
pub fn kind(machine: Machine) -> bald_code_rewrite::Kind {
    if machine == Machine::Aarch64 { bald_code_rewrite::Kind::Arm64 } else { bald_code_rewrite::Kind::X64 }
}

/// The addresses among `taken` (functions laid-out code takes the address
/// of) whose pad the image has the no-op in place of, outside what the
/// patch writes (`written`: start, size). Both run as no-ops, so a
/// function that began with that no-op of its own loses nothing.
pub fn pads(image: &Image<'_>, machine: Machine, mut taken: Vec<u64>, written: &[(u64, u64)]) -> Vec<u64> {
    if taken.is_empty() || machine == Machine::Riscv64 {
        return Vec::new();
    }
    taken.sort_unstable();
    taken.dedup();
    let nop = kind(machine).nop();
    let code = |at: u64| {
        image.elf.segments.iter().any(|s| {
            s.kind == bald_elf_types::PT_LOAD
                && s.flags & bald_elf_types::PF_X != 0
                && s.vaddr <= at
                && at.saturating_add(4) <= s.vaddr.saturating_add(s.filesz)
        })
    };
    let holds_nop = |at: u64| {
        let offset = image.elf.offset_of(at);
        offset.and_then(|offset| bald_elf_replace_elf::span(image.elf.data, offset, 4)) == Some(&nop[..])
    };
    // (Code the patch lays out is its objects' own, pads and all.)
    let laid = |at: u64| written.iter().any(|&(start, size)| start <= at && at - start < size.max(1));
    taken.into_iter().filter(|&at| !laid(at) && code(at) && holds_nop(at)).collect()
}
