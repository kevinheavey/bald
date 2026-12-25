//! Code that runs off the end of its section into the next.
//!
//! Assembly may split one function over sections and count on the link
//! keeping them together. Compilers never do: their code ends in a branch, a
//! trap or a call that does not return. An incremental layout parts sections
//! with room to grow, and a patch moves one without the other.
//!
//! The last bytes show it. Those of x86-64, whose instructions cannot be read
//! backwards, are compared with the ways to end code: what ends in none runs
//! on, but for zeros, which are data. One instruction in 30 looks like such an end by its operand's bytes.

use bald_elf_types::{
    EM_AARCH64, EM_RISCV, EM_X86_64, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, SHT_RISCV_ATTRIBUTES, SHT_SYMTAB,
    STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE,
};

/// What an instruction does with the one after it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Flow {
    /// A branch or a trap: it never gets there.
    Stops,
    /// A call or a system call, which may not return.
    Calls,
    Continues,
}

fn aarch64(instruction: u32) -> Flow {
    // B; then BR, RET and ERET with their authenticating forms, but for
    // BLR's; BRK, HLT; UDF.
    let register = instruction & 0xfe00_0000 == 0xd600_0000;
    let links = matches!((instruction >> 21) & 0xf, 1 | 9);
    if instruction >> 26 == 0b10_0101 || register && links || instruction & 0xffe0_001f == 0xd400_0001 {
        Flow::Calls
    } else if instruction >> 26 == 0b00_0101
        || register
        || matches!(instruction & 0xffe0_001f, 0xd420_0000 | 0xd440_0000)
        || instruction >> 16 == 0
    {
        Flow::Stops
    } else {
        Flow::Continues
    }
}

/// Whether `code` ends in a system call that never returns: `exit`,
/// `exit_group` or `rt_sigreturn`, whose number is loaded shortly before it,
/// as a `_start` in assembly has it.
fn exits(machine: u16, code: &[u8]) -> bool {
    let unified = |number: u32| matches!(number, 93 | 94 | 139);
    match machine {
        // `mov x8, #93`, then `svc`.
        EM_AARCH64 => {
            let mut words = code.rchunks_exact(4).map(|word| u32::from_le_bytes([word[0], word[1], word[2], word[3]]));
            words.next().is_some_and(|last| last & 0xffe0_001f == 0xd400_0001)
                && (words.take(8))
                    .find(|word| word & 0x7fe0_001f == 0x5280_0008)
                    .is_some_and(|number| unified((number >> 5) & 0xffff))
        }
        // `li a7, 93` (compressed for small numbers), then `ecall`.
        EM_RISCV => {
            let mut before = code;
            let mut previous = || {
                let (instruction, length) = riscv_last(before)?;
                before = &before[..before.len() - length];
                Some(instruction)
            };
            previous() == Some(ECALL)
                && std::iter::from_fn(previous)
                    .take(8)
                    .find(|&i| i & 0xf_ffff == 0x893 || i < 0x1_0000 && i & 0xef83 == 0x4881)
                    .is_some_and(|number| number >= 0x1_0000 && unified(number >> 20))
        }
        // `mov $60, %eax` or `mov $60, %rax`, then `syscall`.
        EM_X86_64 => {
            let Some(before) = code.strip_suffix(&[0x0f, 0x05]) else { return false };
            let number = (before.windows(5).rev().take(32))
                .find(|mov| mov[0] == 0xb8 || mov[0] == 0xc0 && mov[2..] == [0; 3])
                .and_then(|mov| word(mov, 1).map(u32::from_le_bytes));
            matches!(number, Some(60 | 231 | 15))
        }
        _ => false,
    }
}

/// What x86-64 `code` ends in. Filler after code counts as an end.
fn x86_64(code: &[u8]) -> Flow {
    // NOP, INT3 and the long NOPs of assemblers, by their last bytes.
    let filler = matches!(code, [.., 0x90 | 0xcc])
        || matches!(
            code,
            [.., 0x0f, 0x1f, 0]
                | [.., 0x0f, 0x1f, 0x40, 0]
                | [.., 0x0f, 0x1f, 0x44, 0, 0]
                | [.., 0x0f, 0x1f, 0x80, 0, 0, 0, 0]
                | [.., 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]
        );
    // RET, IRET, HLT; UD2, SYSRET; INT; UD1; JMP.
    let stops = matches!(code, [.., 0xc3 | 0xcb | 0xcf | 0xf4])
        || matches!(code, [.., 0x0f, 0x0b | 0x07] | [.., 0xcd | 0xeb, _])
        || matches!(code, [.., 0xc2 | 0xca, _, _] | [.., 0x0f, 0xb9 | 0xff, _] | [.., 0xe9, _, _, _, _]);
    if filler || stops {
        return Flow::Stops;
    }
    // JMP and CALL through a register or memory: FF, whose operand must end
    // where the code does.
    let indirect = (2..=7).find_map(|length| {
        let [0xff, modrm, rest @ ..] = code.get(code.len().checked_sub(length)?..)? else { return None };
        let (mode, base) = (modrm >> 6, modrm & 7);
        let index = usize::from(mode != 3 && base == 4);
        let absolute = mode == 0 && (base == 5 || index == 1 && rest.first()? & 7 == 5);
        let displacement = if absolute { 4 } else { [0, 1, 4, 0][usize::from(mode)] };
        let operation = (modrm >> 3) & 7;
        (rest.len() == index + displacement && matches!(operation, 2..=5)).then_some(operation)
    });
    match indirect {
        Some(4 | 5) => Flow::Stops,
        Some(_) => Flow::Calls,
        // CALL; SYSCALL, SYSENTER.
        None if matches!(code, [.., 0xe8, _, _, _, _] | [.., 0x0f, 0x05 | 0x34]) => Flow::Calls,
        None => Flow::Continues,
    }
}

const ECALL: u32 = 0x73;

/// The last instruction of RISC-V `code`, and its length. Only the first half
/// of a 32-bit instruction must have its low bits set, so a run of halves
/// with them set starts at an instruction.
fn riscv_last(code: &[u8]) -> Option<(u32, usize)> {
    let mut halves = code.rchunks_exact(2).map(|half| u16::from_le_bytes([half[0], half[1]]));
    let last = u32::from(halves.next()?);
    match halves.clone().take_while(|half| half & 3 == 3).count() % 2 {
        0 => Some((last, 2)),
        _ => halves.next().map(|first| (last << 16 | u32::from(first), 4)),
    }
}

/// What RISC-V `code` ends in, before any NOPs that fill up to its end.
fn riscv(mut code: &[u8]) -> Flow {
    let instruction = loop {
        match riscv_last(code) {
            Some((1 | 0x13, length)) => code = &code[..code.len() - length],
            Some((instruction, _)) => break instruction,
            None => return Flow::Continues,
        }
    };
    match instruction {
        // EBREAK; URET, SRET, MRET, MNRET, DRET; UNIMP.
        0x0010_0073 | 0x0020_0073 | 0x1020_0073 | 0x3020_0073 | 0x7020_0073 | 0x7b20_0073 | 0xc000_1073 => Flow::Stops,
        // JAL and JALR.
        _ if matches!(instruction & 0xfff, 0x6f | 0x67) => Flow::Stops,
        _ if instruction == ECALL || matches!(instruction & 0x7f, 0x6f | 0x67) => Flow::Calls,
        // C.UNIMP, C.EBREAK; C.J; C.JR, then C.JALR.
        0 | 0x9002 => Flow::Stops,
        _ if instruction & 0xffff_e003 == 0xa001 => Flow::Stops,
        _ if instruction & 0xffff_f07f == 0x8002 && instruction != 0x8002 => Flow::Stops,
        _ if instruction & 0xffff_f07f == 0x9002 => Flow::Calls,
        _ => Flow::Continues,
    }
}

/// Whether RISC-V `code` ends in CM.POPRET or CM.POPRETZ, or C.FSDSP, which
/// has the same encoding: no processor has both.
fn pops(code: &[u8]) -> bool {
    riscv_last(code).is_some_and(|(instruction, _)| instruction & 0xffff_fd03 == 0xbc02)
}

/// Whether the attributes of a RISC-V object name the extension of the former.
fn has_zcmp(data: &[u8], headers: &[[u8; 64]]) -> bool {
    let named = |header| contents(data, header).is_some_and(|bytes| bytes.windows(5).any(|name| name == b"_zcmp"));
    headers.iter().any(|header| kind(header) == SHT_RISCV_ATTRIBUTES && named(header))
}

/// What `code` for `machine` ends in.
fn flow(machine: u16, code: &[u8]) -> Flow {
    match machine {
        // Data, or what is not used.
        _ if code.ends_with(&[0; 8]) || code.iter().all(|&byte| byte == 0) => Flow::Stops,
        _ if exits(machine, code) => Flow::Stops,
        EM_X86_64 => x86_64(code),
        EM_RISCV => riscv(code),
        _ => code.last_chunk::<4>().map_or(Flow::Stops, |&last| aarch64(u32::from_le_bytes(last))),
    }
}

/// Whether the code of some object for `machine` can be told to run on.
pub fn known(machine: u16) -> bool {
    matches!(machine, EM_AARCH64 | EM_X86_64 | EM_RISCV)
}

/// Whether code for `machine` that ends in `code`, some bytes of an image,
/// surely runs on: no call, whose return is in doubt, no filler and no CM.POPRET.
pub fn surely(machine: u16, code: &[u8]) -> bool {
    const NOP: [u8; 4] = 0xd503_201f_u32.to_le_bytes();
    let filler = match machine {
        EM_AARCH64 => code.ends_with(&NOP),
        EM_RISCV => pops(code) || matches!(riscv_last(code), Some((1 | 0x13, _))),
        _ => false,
    };
    known(machine) && !code.is_empty() && !filler && flow(machine, code) == Flow::Continues
}

fn word<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    bytes.get(at..at.checked_add(N)?)?.try_into().ok()
}

fn wide(bytes: &[u8], at: usize) -> Option<u64> {
    word(bytes, at).map(u64::from_le_bytes)
}

fn kind(header: &[u8; 64]) -> u32 {
    word(header, 4).map_or(0, u32::from_le_bytes)
}

/// The contents of the section `header` describes.
fn contents<'a>(data: &'a [u8], header: &[u8; 64]) -> Option<&'a [u8]> {
    let at = usize::try_from(wide(header, 24)?).ok()?;
    data.get(at..at.checked_add(usize::try_from(wide(header, 32)?).ok()?)?)
}

/// Whether the object `data` has code that runs on past its section.
/// A call at the end of a function with a size does not return, as in
/// compiled code.
pub fn any(data: &[u8]) -> bool {
    let Ok(view) = crate::Elf64View::parse(data) else { return false };
    if !known(view.machine()) {
        return false;
    }
    let headers = view.section_table_bytes().as_chunks::<64>().0;
    let zcmp = std::cell::LazyCell::new(|| has_zcmp(data, headers));
    // The code in doubt, and one more than its place there for each such section.
    let mut doubts: Vec<Doubt> = Vec::new();
    let mut places: Vec<u32> = Vec::new();
    for (index, header) in headers.iter().enumerate() {
        let flags = wide(header, 8).unwrap_or(0);
        if kind(header) != SHT_PROGBITS || flags & (SHF_ALLOC | SHF_EXECINSTR) != SHF_ALLOC | SHF_EXECINSTR {
            continue;
        }
        // The pieces of `.init` and `.fini` all run on; no layout parts them.
        let name = word(header, 0).map_or(0, u32::from_le_bytes) as usize;
        let name = view.section_name_table().get(name..).unwrap_or_default();
        if name.starts_with(b".init\0") || name.starts_with(b".fini\0") {
            continue;
        }
        let Some(code) = contents(data, header) else { continue };
        let flow = flow(view.machine(), code);
        if !code.is_empty() && flow != Flow::Stops && !(view.machine() == EM_RISCV && pops(code) && *zcmp) {
            if places.is_empty() {
                places = vec![0; headers.len()];
            }
            doubts.push(Doubt { size: code.len() as u64, calls: flow == Flow::Calls, mapped: (0, false) });
            places[index] = doubts.len() as u32;
        }
    }
    !doubts.is_empty() && !end(data, headers, doubts, places).unwrap_or(false)
}

/// A section whose last instruction does not stop.
struct Doubt {
    size: u64,
    calls: bool,
    /// The last mapping symbol, and whether it starts data.
    mapped: (u64, bool),
}

/// Whether symbols show of all `doubts` that they do not run on: their last
/// bytes are data, or a function that ends there ends in a call. `places` has
/// one more than the place in `doubts` for each such section.
fn end(data: &[u8], headers: &[[u8; 64]], mut doubts: Vec<Doubt>, mut places: Vec<u32>) -> Option<bool> {
    let table = headers.iter().find(|header| kind(header) == SHT_SYMTAB)?;
    let names = contents(data, headers.get(u32::from_le_bytes(word(table, 40)?) as usize)?)?;
    for symbol in contents(data, table)?.as_chunks::<24>().0 {
        let Some(place) = places.get_mut(usize::from(u16::from_le_bytes([symbol[6], symbol[7]]))) else { continue };
        let Some(at) = (*place as usize).checked_sub(1) else { continue };
        let doubt = &mut doubts[at];
        let (value, length) = (wide(symbol, 8)?, wide(symbol, 16)?);
        let kind = symbol[4] & 0xf;
        if matches!(kind, STT_FUNC | STT_GNU_IFUNC) {
            if doubt.calls && length != 0 && value.checked_add(length)? >= doubt.size {
                doubt.mapped.1 = true;
                *place = 0;
            }
        } else if kind == STT_NOTYPE && value >= doubt.mapped.0 {
            // `$x` and `$d` start code and data, by the ABI's mapping symbols.
            match word(names, u32::from_le_bytes(word(symbol, 0)?) as usize) {
                Some([b'$', b'd']) => doubt.mapped = (value, true),
                Some([b'$', b'x']) => doubt.mapped = (value, false),
                _ => {}
            }
        }
    }
    Some(doubts.iter().all(|doubt| doubt.mapped.1))
}

#[cfg(test)]
mod tests {
    use super::{Flow, aarch64, exits, flow, pops, riscv, surely, x86_64};
    use bald_elf_types::{EM_AARCH64, EM_RISCV, EM_X86_64};

    #[test]
    fn instructions_that_end_code_are_known() {
        let all =
            |expected, words: &[u32]| words.iter().for_each(|&word| assert_eq!(aarch64(word), expected, "{word:#x}"));
        // b, ret, br x16, retaa; braa x16, x17, eret, brk #1, udf #0.
        all(Flow::Stops, &[0x1400_0000, 0xd65f_03c0, 0xd61f_0200, 0xd65f_0bff]);
        all(Flow::Stops, &[0xd71f_0a11, 0xd69f_03e0, 0xd420_0020, 0]);
        // bl, blr x8, blraa x16, x17, svc #0.
        all(Flow::Calls, &[0x9400_0000, 0xd63f_0100, 0xd73f_0a11, 0xd400_0001]);
        // b.eq, cbz x0, mov w0, #40, nop.
        all(Flow::Continues, &[0x5400_0000, 0xb400_0000, 0x5280_0500, 0xd503_201f]);
        let surely = |word: u32| surely(EM_AARCH64, &word.to_le_bytes());
        assert!(!surely(0xd503_201f) && surely(0x5280_0500));
    }

    #[test]
    fn exit_system_calls_do_not_return() {
        let code = |words: &[u32]| words.iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<u8>>();
        const SVC: u32 = 0xd400_0001;
        // mov w0, #0; mov x8, #93, mov w8, #94, mov x8, #64 (`write`).
        const ZERO: u32 = 0x5280_0000;
        assert!(exits(EM_AARCH64, &code(&[0xd280_0ba8, SVC])));
        assert!(exits(EM_AARCH64, &code(&[0x5280_0bc8, ZERO, SVC])));
        assert!(!exits(EM_AARCH64, &code(&[0xd280_0ba8, SVC, 0xd280_0808, SVC])));
        assert!(!exits(EM_AARCH64, &code(&[0xd280_0ba8, ZERO])));
        assert!(!exits(EM_AARCH64, &code(&[SVC])));
        // li a7, 93; li a7, 64; c.li a7, 1; li a0, 0; ecall.
        let ends = |words: &[u32]| flow(EM_RISCV, &code(words)) == Flow::Stops;
        assert!(ends(&[0x05d0_0893, 0x513, 0x73]));
        assert!(!ends(&[0x0400_0893, 0x513, 0x73]));
        assert!(!ends(&[0x05d0_0893, 0x73, 0x0001_4885, 0x73]));
        assert!(!ends(&[0x73]));
        for (number, expected) in [(60, Flow::Stops), (231, Flow::Stops), (186, Flow::Calls)] {
            // mov $N, %eax; xor %edi, %edi; syscall, then mov $N, %rax; syscall.
            assert_eq!(flow(EM_X86_64, &[0xb8, number, 0, 0, 0, 0x31, 0xff, 0x0f, 5]), expected);
            assert_eq!(flow(EM_X86_64, &[0x48, 0xc7, 0xc0, number, 0, 0, 0, 0x0f, 5]), expected);
        }
    }

    #[test]
    fn the_last_bytes_of_x86_64_code_are_known() {
        let all =
            |expected, codes: &[&[u8]]| codes.iter().for_each(|code| assert_eq!(x86_64(code), expected, "{code:x?}"));
        // ret; ret $8; jmp f; jmp .; jmp *%rax.
        all(Flow::Stops, &[&[0xc3], &[0xc2, 8, 0], &[0xe9, 0, 0, 0, 0], &[0xeb, 0xfe], &[0xff, 0xe0]]);
        // jmp *f(%rip); jmp *0(,%rax,8); jmp *8(%rsp).
        all(Flow::Stops, &[&[0xff, 0x25, 0, 0, 0, 0], &[0xff, 0x24, 0xc5, 0, 0, 0, 0], &[0xff, 0x64, 0x24, 8]]);
        // ud2; ret and nopw 0(%rax,%rax).
        all(Flow::Stops, &[&[0x0f, 0x0b], &[0xc3, 0x66, 0x0f, 0x1f, 0x44, 0, 0]]);
        // call f; call *f(%rip); call *24(%rax).
        all(Flow::Calls, &[&[0xe8, 0, 0, 0, 0], &[0xff, 0x15, 0, 0, 0, 0], &[0xff, 0x50, 0x18]]);
        // add $1, %eax; mov $5, %eax; je .; inc %eax.
        all(Flow::Continues, &[&[0x83, 0xc0, 1], &[0xb8, 5, 0, 0, 0], &[0x74, 0xfe], &[0xff, 0xc0]]);
    }

    #[test]
    fn the_last_bytes_of_riscv_code_are_known() {
        let code = |instructions: &[u32]| {
            let bytes = instructions.iter().map(|i| (i.to_le_bytes(), if i & 3 == 3 { 4 } else { 2 }));
            bytes.flat_map(|(bytes, length)| bytes.into_iter().take(length)).collect::<Vec<u8>>()
        };
        let all = |expected, instructions: &[u32]| {
            instructions.iter().for_each(|&i| assert_eq!(riscv(&code(&[i])), expected, "{i:#x}"));
        };
        // c.jr ra, jalr x0, ra, j ., c.j ., c.ebreak, mret, unimp.
        all(Flow::Stops, &[0x8082, 0x8067, 0x6f, 0xa001, 0x9002, 0x3020_0073, 0xc000_1073]);
        // ecall, jalr ra, c.jalr a5.
        all(Flow::Calls, &[0x73, 0x80e7, 0x9782]);
        // wfi, li a0, 0, lbu a1, 0(sp), lui a0, 16, c.addi a0, 5, add a0, a0, a0.
        all(Flow::Continues, &[0x1050_0073, 0x513, 0x1_4583, 0x1_0537, 0x515, 0xa5_053b]);
        // ret; c.nop; nop, then c.addi a0, 5; c.nop, then addi a1, t1, -1; ret.
        assert_eq!(riscv(&code(&[0x8082, 1, 0x13])), Flow::Stops);
        assert_eq!(riscv(&code(&[0x515, 1])), Flow::Continues);
        assert_eq!(riscv(&code(&[0xfff3_0593, 0x8082])), Flow::Stops);
        // cm.popret {ra, s0}, 16; cm.popretz {ra}, 16; c.fsdsp fa0, 0(sp) is no return.
        assert!(pops(&code(&[0xbe52])) && pops(&code(&[0xbc42])) && !pops(&code(&[0xa02a])));
        assert!(!surely(EM_RISCV, &code(&[0xbe52])) && surely(EM_RISCV, &code(&[0xa02a])));
    }
}
