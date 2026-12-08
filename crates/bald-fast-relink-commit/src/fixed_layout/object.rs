//! A relocatable ELF64 object with one code immediate, one data literal and
//! an R_X86_64_64 reference to the defined symbol. Its symbol value can move.
use bald_elf_types::{
    EM_X86_64, ET_REL, R_X86_64_64, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
};

const TEXT: usize = 64;
const DATA: usize = 72;
const RELA: usize = 88;
const SYMBOLS: usize = 112;
const STRINGS: usize = 160;
const NAMES: usize = 176;
const HEADERS: usize = 232;

fn template() -> [u8; HEADERS + 7 * 64] {
    let mut elf = [0; HEADERS + 7 * 64];
    elf.first_chunk_mut::<7>().unwrap().copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16] = ET_REL as u8;
    elf[18] = EM_X86_64 as u8;
    elf[20] = 1;
    elf[40..48].copy_from_slice(&(HEADERS as u64).to_le_bytes());
    elf[52] = 64;
    elf[58] = 64;
    elf[60] = 7;
    elf[62] = 6;
    elf[TEXT] = 0xb8; // mov imm32,%eax
    elf[TEXT + 5] = 0xc3;
    elf[RELA + 8] = R_X86_64_64 as u8;
    elf[RELA + 12] = 1; // r_info symbol index
    elf[SYMBOLS + 24] = 1;
    elf[SYMBOLS + 28] = 0x10; // global, STT_NOTYPE
    elf[SYMBOLS + 30] = 1;
    elf[STRINGS..STRINGS + 8].copy_from_slice(b"\0target\0");
    let names = b"\0.text\0.data\0.rela.data\0.symtab\0.strtab\0.shstrtab\0";
    elf[NAMES..NAMES + names.len()].copy_from_slice(names);
    // name, type, flags, file offset, size, link, info, alignment, entry size
    let sections = [
        (1, SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, TEXT, 6, 0, 0, 1, 0),
        (7, SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, DATA, 16, 0, 0, 8, 0),
        (13, SHT_RELA, 0, RELA, 24, 4, 2, 8, 24),
        (24, SHT_SYMTAB, 0, SYMBOLS, 48, 5, 1, 8, 24),
        (32, SHT_STRTAB, 0, STRINGS, 8, 0, 0, 1, 0),
        (40, SHT_STRTAB, 0, NAMES, names.len(), 0, 0, 1, 0),
    ];
    let mut i = 0;
    while i < sections.len() {
        let (name, kind, flags, offset, size, link, info, align, stride) = sections[i];
        let at = HEADERS + (i + 1) * 64;
        elf[at] = name;
        elf[at + 4] = kind as u8;
        elf[at + 8] = flags as u8;
        elf[at + 24..at + 32].copy_from_slice(&(offset as u64).to_le_bytes());
        elf[at + 32] = size as u8;
        elf[at + 40] = link;
        elf[at + 44] = info;
        elf[at + 48] = align;
        elf[at + 56] = stride;
        i += 1;
    }
    elf
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Edit {
    pub code: u8,
    pub data: u8,
    pub symbol: bool,
    pub addend: bool,
}

impl Edit {
    pub fn object(self) -> Vec<u8> {
        let mut elf = template().to_vec();
        elf[TEXT + 1] = self.code;
        elf[DATA + 8] = self.data;
        elf[RELA + 16] = u8::from(self.addend);
        elf[SYMBOLS + 32] = u8::from(self.symbol);
        elf
    }

    // The cold writer places .text at 4 and .data at 16. Include untouched
    // guard bytes on both sides and in the gap between the contributions.
    pub fn image(self) -> [u8; 36] {
        let mut bytes = [0xcc; 36];
        bytes[4..10].copy_from_slice(&[0xb8, self.code, 0, 0, 0, 0xc3]);
        bytes[16..24].copy_from_slice(&(0x401004u64 + u64::from(self.symbol) + u64::from(self.addend)).to_le_bytes());
        bytes[24..32].copy_from_slice(&u64::from(self.data).to_le_bytes());
        bytes
    }
}
