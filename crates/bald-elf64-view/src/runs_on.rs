//! AArch64 code that runs off the end of its section into the next.
//!
//! Assembly may split one function over sections and count on the link
//! keeping them together. Compilers never do: their code ends in a branch, a
//! trap or a call that does not return. An incremental layout parts sections
//! with room to grow, and a patch moves one without the other.

use bald_elf_types::{
    EM_AARCH64, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, SHT_SYMTAB, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE,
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

fn flow(instruction: u32) -> Flow {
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

/// Whether code that ends in `word` surely runs on: no call, whose return is
/// in doubt, and no filler.
pub fn surely(word: [u8; 4]) -> bool {
    const NOP: u32 = 0xd503_201f;
    let instruction = u32::from_le_bytes(word);
    instruction != NOP && flow(instruction) == Flow::Continues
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

/// Whether the AArch64 object `data` has code that runs on past its section.
/// A call at the end of a function with a size does not return, as in
/// compiled code.
pub fn any(data: &[u8]) -> bool {
    let Ok(view) = crate::Elf64View::parse(data) else { return false };
    if view.machine() != EM_AARCH64 {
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
        let Some(&last) = code.last_chunk::<4>() else { return false };
        let flow = flow(u32::from_le_bytes(last));
        let size = wide(header, 32).unwrap_or(0);
        flow != Flow::Stops && !exits(code) && !ends(data, headers, index, size, flow).unwrap_or(false)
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
    use super::{Flow, exits, flow};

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
            assert_eq!(flow(instruction), expected, "{instruction:#x}");
        }
        assert!(!super::surely(0xd503_201fu32.to_le_bytes()) && super::surely(0x5280_0500u32.to_le_bytes()));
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
}
