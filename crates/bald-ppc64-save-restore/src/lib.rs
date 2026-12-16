//! The ppc64 register save and restore routines GCC calls at `-Os`
//! (`_savegpr0_N`, `_restgpr0_N`, ...). The psABI makes the linker provide
//! them; bald appends them as an archive member extracted only if some
//! object names one. The instructions are mold's (and GCC's `crtsavres`).
//! A big-endian link gets the same member already in transcoded form.

use anyhow::Result;
use bald_elf_abi::{Ehdr, Shdr, Sym};
use bald_elf_types::{
    EI_TRANSCODED_MSB, ELF_MAGIC, ELFCLASS64, ELFDATA2LSB, ELFDATA2MSB, ET_REL, EV_CURRENT, SHF_ALLOC, SHF_EXECINSTR,
    SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, STB_GLOBAL, STT_FUNC,
};
use bald_input_storage::LinkStorage;
use bald_input_types::{MemberUnit, RawInput};

// Pack the labels at compile time. The executable only needs integer offsets
// into one string, without a dynamic relocation per entry point.
const BLR: u32 = 0x4e80_0020;
const LOAD_LR: u32 = 0xe801_0010; // ld r0,16(r1)
const MTLR: u32 = 0x7c08_03a6; // mtlr r0

struct Routines {
    names: [u8; 1500],
    words: [(u16, u8, u32); 180],
    bytes: usize,
    count: usize,
}

impl Routines {
    const fn emit(&mut self, word: u32) {
        self.words[self.count].2 = word;
        self.count += 1;
    }

    // Label the next instruction. All entry points have two-digit registers.
    const fn label(&mut self, prefix: &[u8], reg: u8) {
        let start = self.bytes;
        let mut i = 0;
        while i < prefix.len() {
            self.names[start + i] = prefix[i];
            i += 1;
        }
        self.names[start + i] = b'0' + reg / 10;
        self.names[start + i + 1] = b'0' + reg % 10;
        self.bytes += i + 2;
        self.words[self.count] = (start as u16, (i + 2) as u8, 0);
    }

    // The stack-pointer variants also save or restore the link register.
    // For restores, entry 29 starts a separate return sequence so the load
    // of LR can overlap the remaining register loads.
    const fn scalar(&mut self, prefix: &[u8], opcode: u32, base: u32, restore: bool) {
        let mut reg = 14;
        while reg < 32 {
            self.label(prefix, reg);
            if restore && base == 1 && (reg == 29 || reg == 31) {
                self.emit(LOAD_LR);
            }
            self.emit(scalar_word(opcode, base, reg));
            if restore && base == 1 && reg == 29 {
                self.emit(MTLR);
                self.emit(scalar_word(opcode, base, 30));
                self.emit(scalar_word(opcode, base, 31));
                self.emit(BLR);
            }
            reg += 1;
        }
        if base == 1 {
            self.emit(if restore { MTLR } else { 0xf801_0010 }); // mtlr r0 or std r0,16(r1)
        }
        self.emit(BLR);
    }

    const fn vector(&mut self, prefix: &[u8], opcode: u32) {
        let mut reg = 20;
        while reg < 32 {
            self.label(prefix, reg);
            self.emit(0x3980_0000 | Register::Vector(reg).displacement()); // li r12,offset
            self.emit(opcode | (reg as u32) << 21); // stvx/lvx vN,r12,r0
            reg += 1;
        }
        self.emit(BLR);
    }
}

enum Register {
    Scalar(u8),
    Vector(u8),
}
impl Register {
    // Register 31 occupies the last slot below the base.
    const fn displacement(self) -> u32 {
        let (reg, stride) = match self {
            Self::Scalar(reg) => (reg, 8),
            Self::Vector(reg) => (reg, 16),
        };
        0x1_0000 - (32 - reg as u32) * stride
    }
}

const fn scalar_word(opcode: u32, base: u32, reg: u8) -> u32 {
    opcode | (reg as u32) << 21 | base << 16 | Register::Scalar(reg).displacement()
}

const TABLE: Routines = {
    let mut table = Routines { names: [0; 1500], words: [(0, 0, 0); 180], bytes: 0, count: 0 };
    table.scalar(b"_savegpr0_", 0xf800_0000, 1, false);
    table.scalar(b"_restgpr0_", 0xe800_0000, 1, true);
    table.scalar(b"_savegpr1_", 0xf800_0000, 12, false);
    table.scalar(b"_restgpr1_", 0xe800_0000, 12, true);
    table.scalar(b"_savefpr_", 0xd800_0000, 1, false);
    table.scalar(b"_restfpr_", 0xc800_0000, 1, true);
    table.vector(b"_savevr_", 0x7c0c_01ce);
    table.vector(b"_restvr_", 0x7c0c_00ce);
    assert!(table.bytes == table.names.len() && table.count == table.words.len());
    table
};
const NAMES: &str = match str::from_utf8(&TABLE.names) {
    Ok(names) => names,
    Err(_) => panic!("invalid routine label"),
};
const ROUTINES: &[(u16, u8, u32)] = &TABLE.words;

/// The member's name in diagnostics and maps.
const MEMBER_NAME: &str = "<bald: ppc64 register save/restore routines>";

/// One relocation-free tail of the linker-generated save/restore code.
#[derive(Clone, Copy)]
pub struct Routine {
    words: &'static [(u16, u8, u32)],
}

impl Routine {
    pub fn byte_len(self) -> usize {
        self.words.len() * 4
    }

    pub fn write(self, out: &mut [u8], big: bool) {
        for (dst, &(_, _, word)) in out[..self.byte_len()].as_chunks_mut::<4>().0.iter_mut().zip(self.words) {
            *dst = if big { word.to_be_bytes() } else { word.to_le_bytes() };
        }
    }
}

/// Only a placed copy of our reserved member is a source of thunk bodies.
pub fn is_generated_member(name: &str, rank: u32) -> bool {
    rank == u32::MAX - 1 && name == MEMBER_NAME
}

/// A far call to these helpers must preserve r0, r12 and LR. Copying the
/// called tail into its caller's island avoids any scratch-register veneer.
pub fn routine(target: u64, base: Option<u64>) -> Option<Routine> {
    let offset = target.checked_sub(base?)?;
    if offset % 4 != 0 {
        return None;
    }
    let start = usize::try_from(offset / 4).ok()?;
    let tail = ROUTINES.get(start..)?;
    let len = tail.iter().position(|word| word.2 == BLR)? + 1;
    Some(Routine { words: &tail[..len] })
}

/// The relocatable object that defines every routine, each a hidden global
/// function at its offset in one `.text` section: little-endian ELFv2, or
/// the transcoded image of a big-endian ELFv1 one (little-endian tables,
/// big-endian code).
fn object(big_endian: bool) -> Vec<u8> {
    let mut code = Vec::with_capacity(ROUTINES.len() * 4);
    let mut strtab = vec![0u8];
    let mut symbols: Vec<Sym> = vec![bytemuck::Zeroable::zeroed()];
    for (index, &(start, len, insn)) in ROUTINES.iter().enumerate() {
        let start = usize::from(start);
        let label = &NAMES[start..start + usize::from(len)];
        code.extend_from_slice(&if big_endian { insn.to_be_bytes() } else { insn.to_le_bytes() });
        if label.is_empty() {
            continue;
        }
        symbols.push(Sym {
            st_name: strtab.len() as u32,
            st_info: (STB_GLOBAL << 4) | STT_FUNC,
            st_other: 2, // STV_HIDDEN: a module's private helpers.
            st_shndx: 1,
            st_value: 4 * index as u64,
            st_size: 0,
        });
        strtab.extend_from_slice(label.as_bytes());
        strtab.push(0);
    }
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let ehdr_size = std::mem::size_of::<Ehdr>();
    let code_off = ehdr_size;
    let sym_off = (code_off + code.len()).next_multiple_of(8);
    let sym_size = symbols.len() * std::mem::size_of::<Sym>();
    let str_off = sym_off + sym_size;
    let shstr_off = str_off + strtab.len();
    let sh_off = (shstr_off + shstrtab.len()).next_multiple_of(8);
    let section = |name: u32, sh_type: u32, offset: usize, size: usize| Shdr {
        sh_name: name,
        sh_type,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: offset as u64,
        sh_size: size as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    };
    let sections: [Shdr; 5] = [
        bytemuck::Zeroable::zeroed(),
        Shdr {
            sh_flags: SHF_ALLOC | SHF_EXECINSTR,
            sh_addralign: 16,
            ..section(1, SHT_PROGBITS, code_off, code.len())
        },
        Shdr {
            sh_link: 3,
            // Every symbol after the null one is global.
            sh_info: 1,
            sh_addralign: 8,
            sh_entsize: std::mem::size_of::<Sym>() as u64,
            ..section(7, SHT_SYMTAB, sym_off, sym_size)
        },
        section(15, SHT_STRTAB, str_off, strtab.len()),
        section(23, SHT_STRTAB, shstr_off, shstrtab.len()),
    ];
    let mut ident = [0u8; 16];
    ident[..4].copy_from_slice(&ELF_MAGIC);
    ident[4] = ELFCLASS64;
    ident[5] = ELFDATA2LSB;
    ident[6] = EV_CURRENT;
    if big_endian {
        ident[EI_TRANSCODED_MSB] = ELFDATA2MSB;
    }
    let ehdr = Ehdr {
        e_ident: ident,
        e_type: ET_REL,
        e_machine: bald_elf_types::EM_PPC64,
        e_version: 1,
        e_entry: 0,
        e_phoff: 0,
        e_shoff: sh_off as u64,
        // Big-endian routines work with either ABI; little-endian uses ELFv2.
        e_flags: if big_endian { 0 } else { 2 },
        e_ehsize: ehdr_size as u16,
        e_phentsize: 0,
        e_phnum: 0,
        e_shentsize: std::mem::size_of::<Shdr>() as u16,
        e_shnum: sections.len() as u16,
        e_shstrndx: 4,
    };
    let mut out = vec![0u8; sh_off + std::mem::size_of_val(&sections)];
    out[..ehdr_size].copy_from_slice(bytemuck::bytes_of(&ehdr));
    out[code_off..code_off + code.len()].copy_from_slice(&code);
    out[sym_off..str_off].copy_from_slice(bytemuck::cast_slice(&symbols));
    out[str_off..shstr_off].copy_from_slice(&strtab);
    out[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(shstrtab);
    out[sh_off..].copy_from_slice(bytemuck::cast_slice(&sections));
    out
}

/// The machine an input was built for, and its byte order, from its ELF
/// header.
fn machine(data: &[u8]) -> Option<(u16, bool)> {
    if !data.starts_with(&ELF_MAGIC) {
        return None;
    }
    let bytes = [*data.get(18)?, *data.get(19)?];
    match *data.get(5)? {
        ELFDATA2LSB => Some((u16::from_le_bytes(bytes), false)),
        ELFDATA2MSB => Some((u16::from_be_bytes(bytes), true)),
        _ => None,
    }
}

/// Offer the routines to a ppc64 link as a trailing archive member. A link
/// for any other machine is left alone.
pub fn append_member<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    raw: &mut Vec<RawInput<'link>>,
) -> Result<()> {
    let first = raw.iter().find_map(|input| match input {
        RawInput::Object(object) => Some((object.e_machine, object.big_endian)),
        RawInput::Member(member) => machine(member.data),
        RawInput::Dso(dso) => Some((dso.e_machine, dso.big_endian)),
        RawInput::Lto(_) => None,
    });
    let Some((bald_elf_types::EM_PPC64, big_endian)) = first else {
        return Ok(());
    };
    let data: &'link [u8] = storage.retain(object(big_endian));
    let scan = bald_input_scan::scan_member_retained(par, storage, MEMBER_NAME, data)?;
    // SAFETY: metadata teardown does not read borrowed input.
    raw.push(RawInput::Member(storage.with_arena(|arena| unsafe {
        arena.boxed_borrowed(MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: MEMBER_NAME,
            archive_name_len: 0,
            rank: u32::MAX - 1,
            read_until: 0.into(),
            data,
            symbols: scan.symbols,
        })
    })));
    Ok(())
}

#[cfg(test)]
mod tests {
    use bald_binary_read::endian::{ByteOrder, Le};
    #[test]
    fn every_label_is_defined_once_and_the_code_ends_in_a_return() {
        assert_eq!(super::ROUTINES.last().unwrap().2, 0x4e80_0020);
        let labels: Vec<&str> = super::ROUTINES
            .iter()
            .map(|&(start, len, _)| {
                let start = usize::from(start);
                &super::NAMES[start..start + usize::from(len)]
            })
            .filter(|label| !label.is_empty())
            .collect();
        assert_eq!(labels.len(), 6 * 18 + 2 * 12);
        let mut unique = labels.clone();
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), labels.len());
    }

    #[test]
    fn the_object_parses_as_ppc64_elfv2() {
        let data = super::object(false);
        assert_eq!(super::machine(&data), Some((bald_elf_types::EM_PPC64, false)));
        assert_eq!(&data[..4], b"\x7fELF");
    }

    #[test]
    fn the_big_endian_object_is_abi_neutral_with_big_endian_code() {
        let data = super::object(true);
        assert_eq!(data[bald_elf_types::EI_TRANSCODED_MSB], bald_elf_types::ELFDATA2MSB);
        assert_eq!(Le::get_at::<u32>(&data, 48), 0);
        // `.text` starts right after the header: `std r14,-144(r1)`.
        assert_eq!(&data[64..68], &0xf9c1_ff70u32.to_be_bytes());
    }
}

#[cfg(test)]
mod original_routines;
