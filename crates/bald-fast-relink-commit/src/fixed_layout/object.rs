//! A relocatable ELF64 object with one code immediate, one data literal and
//! absolute and PC-relative references to a symbol whose definition can move.
use bald_elf_types::{
    EM_X86_64, ET_EXEC, ET_REL, R_X86_64_64, R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS,
    SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
};

pub(super) const TEXT: usize = 64;
pub(super) const DATA: usize = 80;
const RELA: usize = 112;
const CALL: usize = 160;
const SYMBOLS: usize = 184;
const STRINGS: usize = 232;
const NAMES: usize = 248;
const HEADERS: usize = 320;

fn template() -> [u8; HEADERS + 8 * 64] {
    let mut elf = [0; HEADERS + 8 * 64];
    elf.first_chunk_mut::<7>().unwrap().copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16] = ET_REL as u8;
    elf[18] = EM_X86_64 as u8;
    elf[20] = 1;
    elf[40..48].copy_from_slice(&(HEADERS as u64).to_le_bytes());
    elf[52] = 64;
    elf[58] = 64;
    elf[60] = 8;
    elf[62] = 6;
    elf[TEXT] = 0xb8; // mov imm32,%eax
    elf[TEXT + 5] = 0xe8;
    elf[TEXT + 10] = 0xc3;
    elf[CALL] = 6;
    elf[CALL + 8] = R_X86_64_PC32 as u8;
    elf[CALL + 12] = 1;
    elf[CALL + 16..CALL + 24].copy_from_slice(&(-4i64).to_le_bytes());
    elf[RELA + 24] = 16;
    elf[RELA + 32] = R_X86_64_64 as u8;
    elf[RELA + 36] = 1;
    elf[RELA + 40] = 8;
    elf[RELA + 8] = R_X86_64_64 as u8;
    elf[RELA + 12] = 1; // r_info symbol index
    elf[SYMBOLS + 24] = 1;
    elf[SYMBOLS + 28] = 0x10; // global, STT_NOTYPE
    elf[SYMBOLS + 30] = 1;
    elf[STRINGS..STRINGS + 8].copy_from_slice(b"\0target\0");
    let names = b"\0.text\0.data\0.rela.data\0.symtab\0.strtab\0.shstrtab\0.rela.text\0";
    elf[NAMES..NAMES + names.len()].copy_from_slice(names);
    // name, type, flags, file offset, size, link, info, alignment, entry size
    let sections = [
        (1, SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, TEXT, 11, 0, 0, 1, 0),
        (7, SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, DATA, 32, 0, 0, 8, 0),
        (13, SHT_RELA, 0, RELA, 48, 4, 2, 8, 24),
        (24, SHT_SYMTAB, 0, SYMBOLS, 48, 5, 1, 8, 24),
        (32, SHT_STRTAB, 0, STRINGS, 8, 0, 0, 1, 0),
        (40, SHT_STRTAB, 0, NAMES, names.len(), 0, 0, 1, 0),
        (50, SHT_RELA, 0, CALL, 24, 4, 1, 8, 24),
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

    // Cold oracle. The file-backed text and data are surrounded by real ELF
    // headers, padding and symbol/relocation records. Compare the whole file.
    pub fn image(self) -> Vec<u8> {
        let mut image = self.object();
        image[16] = ET_EXEC as u8;
        let symbol = 0x401000u64 + u64::from(self.symbol);
        let call = (symbol as i64 - 4 - (0x401000 + 6)) as i32;
        image[TEXT + 6..TEXT + 10].copy_from_slice(&call.to_le_bytes());
        image[DATA..DATA + 8].copy_from_slice(&(symbol + u64::from(self.addend)).to_le_bytes());
        image[DATA + 16..DATA + 24].copy_from_slice(&(symbol + 8).to_le_bytes());
        image
    }
}
