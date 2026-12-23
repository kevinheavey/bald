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
    EM_AARCH64, EM_RISCV, EM_X86_64, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, SHT_SYMTAB, STT_FUNC, STT_GNU_IFUNC,
    STT_NOTYPE,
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

/// Whether `code` ends in a system call that never returns: `mov x8, #93`
/// (`exit`), 94 (`exit_group`) or 139 (`rt_sigreturn`) shortly before the
/// `svc`, as a `_start` in assembly has it.
fn exits(code: &[u8]) -> bool {
    let mut words = code.rchunks_exact(4).map(|word| u32::from_le_bytes([word[0], word[1], word[2], word[3]]));
    words.next().is_some_and(|last| last & 0xffe0_001f == 0xd400_0001)
        && (words.take(8))
            .find(|word| word & 0x7fe0_001f == 0x5280_0008)
            .is_some_and(|number| matches!((number >> 5) & 0xffff, 93 | 94 | 139))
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
    // RET, IRET, HLT; UD2, SYSRET, SYSCALL, SYSENTER; INT; UD1; JMP.
    let stops = matches!(code, [.., 0xc3 | 0xcb | 0xcf | 0xf4])
        || matches!(code, [.., 0x0f, 0x0b | 0x07 | 0x05 | 0x34] | [.., 0xcd | 0xeb, _])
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
        None if matches!(code, [.., 0xe8, _, _, _, _]) => Flow::Calls,
        None => Flow::Continues,
    }
}

/// What RISC-V `code` ends in. Filler after code counts as an end.
fn riscv(code: &[u8]) -> Flow {
    if let Some(&last) = code.last_chunk::<4>() {
        let instruction = u32::from_le_bytes(last);
        let link = (instruction >> 7) & 0x1f;
        match instruction & 0x7f {
            // JAL and JALR.
            0x6f | 0x67 if link != 0 => return Flow::Calls,
            0x6f | 0x67 => return Flow::Stops,
            // ECALL, EBREAK and the returns from traps; NOP.
            0x73 if instruction & 0x000f_ff80 == 0 => return Flow::Stops,
            0x13 if instruction == 0x13 => return Flow::Stops,
            _ => {}
        }
    }
    let Some(&last) = code.last_chunk::<2>() else { return Flow::Stops };
    let instruction = u16::from_le_bytes(last);
    match instruction {
        // C.UNIMP, C.NOP.
        0 | 1 => Flow::Stops,
        // C.J.
        _ if instruction & 0xe003 == 0xa001 => Flow::Stops,
        // C.JR, then C.EBREAK and C.JALR.
        _ if instruction & 0xf07f == 0x8002 && instruction != 0x8002 => Flow::Stops,
        0x9002 => Flow::Stops,
        _ if instruction & 0xf07f == 0x9002 => Flow::Calls,
        _ => Flow::Continues,
    }
}

/// What `code` for `machine` ends in.
fn flow(machine: u16, code: &[u8]) -> Flow {
    match machine {
        // Data, or what is not used.
        _ if code.ends_with(&[0; 8]) => Flow::Stops,
        EM_X86_64 => x86_64(code),
        EM_RISCV => riscv(code),
        _ if exits(code) => Flow::Stops,
        _ => code.last_chunk::<4>().map_or(Flow::Stops, |&last| aarch64(u32::from_le_bytes(last))),
    }
}

/// Whether the code of some object for `machine` can be told to run on.
pub fn known(machine: u16) -> bool {
    matches!(machine, EM_AARCH64 | EM_X86_64 | EM_RISCV)
}

/// Whether code for `machine` that ends in `code`, some bytes of an image,
/// surely runs on: no call, whose return is in doubt, and no filler.
pub fn surely(machine: u16, code: &[u8]) -> bool {
    const NOP: [u8; 4] = 0xd503_201f_u32.to_le_bytes();
    let filler = machine == EM_AARCH64 && code.ends_with(&NOP);
    known(machine) && !code.is_empty() && !filler && flow(machine, code) == Flow::Continues
}

fn word<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    bytes.get(at..at.checked_add(N)?)?.try_into().ok()
}

fn wide(bytes: &[u8], at: usize) -> Option<u64> {
    word(bytes, at).map(u64::from_le_bytes)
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
    headers.iter().enumerate().any(|(index, header)| {
        let kind = word(header, 4).map_or(0, u32::from_le_bytes);
        let flags = wide(header, 8).unwrap_or(0);
        if kind != SHT_PROGBITS || flags & (SHF_ALLOC | SHF_EXECINSTR) != SHF_ALLOC | SHF_EXECINSTR {
            return false;
        }
        // The pieces of `.init` and `.fini` all run on; no layout parts them.
        let name = word(header, 0).map_or(0, u32::from_le_bytes) as usize;
        let name = view.section_name_table().get(name..).unwrap_or_default();
        if name.starts_with(b".init\0") || name.starts_with(b".fini\0") {
            return false;
        }
        let Some(code) = contents(data, header) else { return false };
        let flow = flow(view.machine(), code);
        let size = wide(header, 32).unwrap_or(0);
        !code.is_empty() && flow != Flow::Stops && !ends(data, headers, index, size, flow).unwrap_or(false)
    })
}

/// Whether symbols show that code of `size` in section `index` does not run
/// on: its last bytes are data, or a function that ends there ends in a call.
fn ends(data: &[u8], headers: &[[u8; 64]], index: usize, size: u64, flow: Flow) -> Option<bool> {
    let table = headers.iter().find(|header| word(*header, 4).map(u32::from_le_bytes) == Some(SHT_SYMTAB))?;
    let names = contents(data, headers.get(u32::from_le_bytes(word(table, 40)?) as usize)?)?;
    let mut mapped = (0, false);
    for symbol in contents(data, table)?.as_chunks::<24>().0 {
        if usize::from(u16::from_le_bytes([symbol[6], symbol[7]])) != index {
            continue;
        }
        let (value, length) = (wide(symbol, 8)?, wide(symbol, 16)?);
        let kind = symbol[4] & 0xf;
        if matches!(kind, STT_FUNC | STT_GNU_IFUNC) {
            if flow == Flow::Calls && length != 0 && value.checked_add(length)? >= size {
                return Some(true);
            }
        } else if kind == STT_NOTYPE && value >= mapped.0 {
            // `$x` and `$d` start code and data, by the ABI's mapping symbols.
            match word(names, u32::from_le_bytes(word(symbol, 0)?) as usize) {
                Some([b'$', b'd']) => mapped = (value, true),
                Some([b'$', b'x']) => mapped = (value, false),
                _ => {}
            }
        }
    }
    Some(mapped.1)
}

#[cfg(test)]
mod tests {
    use super::{Flow, aarch64, exits, riscv, surely, x86_64};
    use bald_elf_types::EM_AARCH64;

    #[test]
    fn instructions_that_end_code_are_known() {
        for (instruction, expected) in [
            (0x1400_0000, Flow::Stops),     // b
            (0xd65f_03c0, Flow::Stops),     // ret
            (0xd61f_0200, Flow::Stops),     // br x16
            (0xd65f_0bff, Flow::Stops),     // retaa
            (0xd71f_0a11, Flow::Stops),     // braa x16, x17
            (0xd69f_03e0, Flow::Stops),     // eret
            (0xd420_0020, Flow::Stops),     // brk #1
            (0x0000_0000, Flow::Stops),     // udf #0
            (0x9400_0000, Flow::Calls),     // bl
            (0xd63f_0100, Flow::Calls),     // blr x8
            (0xd73f_0a11, Flow::Calls),     // blraa x16, x17
            (0xd400_0001, Flow::Calls),     // svc #0
            (0x5400_0000, Flow::Continues), // b.eq
            (0xb400_0000, Flow::Continues), // cbz x0
            (0x5280_0500, Flow::Continues), // mov w0, #40
            (0xd503_201f, Flow::Continues), // nop
        ] {
            assert_eq!(aarch64(instruction), expected, "{instruction:#x}");
        }
        let surely = |word: u32| surely(EM_AARCH64, &word.to_le_bytes());
        assert!(!surely(0xd503_201f) && surely(0x5280_0500));
    }

    #[test]
    fn exit_system_calls_do_not_return() {
        let code = |words: &[u32]| words.iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<u8>>();
        const SVC: u32 = 0xd400_0001;
        // mov w0, #0; mov x8, #93, mov w8, #94, mov x8, #64 (`write`).
        const ZERO: u32 = 0x5280_0000;
        assert!(exits(&code(&[0xd280_0ba8, SVC])));
        assert!(exits(&code(&[0x5280_0bc8, ZERO, SVC])));
        assert!(!exits(&code(&[0xd280_0ba8, SVC, 0xd280_0808, SVC])));
        assert!(!exits(&code(&[0xd280_0ba8, ZERO])));
        assert!(!exits(&code(&[SVC])));
    }

    #[test]
    fn the_last_bytes_of_x86_64_code_are_known() {
        for (code, expected) in [
            (&[0xc3][..], Flow::Stops),                           // ret
            (&[0xc2, 8, 0], Flow::Stops),                         // ret $8
            (&[0xe9, 0, 0, 0, 0], Flow::Stops),                   // jmp f
            (&[0xeb, 0xfe], Flow::Stops),                         // jmp .
            (&[0xff, 0xe0], Flow::Stops),                         // jmp *%rax
            (&[0xff, 0x25, 0, 0, 0, 0], Flow::Stops),             // jmp *f(%rip)
            (&[0xff, 0x24, 0xc5, 0, 0, 0, 0], Flow::Stops),       // jmp *0(,%rax,8)
            (&[0xff, 0x64, 0x24, 8], Flow::Stops),                // jmp *8(%rsp)
            (&[0x0f, 0x0b], Flow::Stops),                         // ud2
            (&[0xc3, 0x66, 0x0f, 0x1f, 0x44, 0, 0], Flow::Stops), // ret; nopw 0(%rax,%rax)
            (&[0xe8, 0, 0, 0, 0], Flow::Calls),                   // call f
            (&[0xff, 0x15, 0, 0, 0, 0], Flow::Calls),             // call *f(%rip)
            (&[0xff, 0x50, 0x18], Flow::Calls),                   // call *24(%rax)
            (&[0x83, 0xc0, 1], Flow::Continues),                  // add $1, %eax
            (&[0xb8, 5, 0, 0, 0], Flow::Continues),               // mov $5, %eax
            (&[0x74, 0xfe], Flow::Continues),                     // je .
            (&[0xff, 0xc0], Flow::Continues),                     // inc %eax
        ] {
            assert_eq!(x86_64(code), expected, "{code:x?}");
        }
    }

    #[test]
    fn the_last_bytes_of_riscv_code_are_known() {
        for (code, expected) in [
            (&[0x82, 0x80][..], Flow::Stops),          // ret
            (&[0x67, 0x80, 0, 0], Flow::Stops),        // jalr x0, ra
            (&[0x6f, 0, 0, 0], Flow::Stops),           // j .
            (&[0x01, 0xa0], Flow::Stops),              // c.j .
            (&[0x02, 0x90], Flow::Stops),              // c.ebreak
            (&[0x73, 0, 0, 0], Flow::Stops),           // ecall
            (&[0x13, 0, 0, 0], Flow::Stops),           // nop
            (&[0xe7, 0x80, 0, 0], Flow::Calls),        // jalr ra
            (&[0x82, 0x97], Flow::Calls),              // c.jalr a5
            (&[0x15, 0x05], Flow::Continues),          // c.addi a0, 5
            (&[0x3b, 0x05, 0xa5, 0], Flow::Continues), // addw a0, a0, a0
        ] {
            assert_eq!(riscv(code), expected, "{code:x?}");
        }
    }
}
