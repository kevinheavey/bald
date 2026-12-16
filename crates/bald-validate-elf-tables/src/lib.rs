//! Decode ELF64 wire records for the validator without calling the linker.
#![forbid(unsafe_code)]

pub mod extended;
pub mod relocations;
use object::{
    LittleEndian as Le, elf,
    read::elf::{FileHeader, SectionHeader},
};

pub fn name(table: &[u8], offset: u32) -> Result<&[u8], String> {
    let tail = table.get(offset as usize..).ok_or("name offset outside string table")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated ELF name")?;
    Ok(&tail[..end])
}

pub fn strings<'a>(table: &[elf::SectionHeader64<Le>], index: usize, data: &'a [u8]) -> Result<&'a [u8], String> {
    let header = table.get(index).filter(|h| h.sh_type(Le) == elf::SHT_STRTAB).ok_or("expected string table")?;
    let bytes = header.data(Le, data).map_err(|e| e.to_string())?;
    if bytes.first() != Some(&0) || bytes.last() != Some(&0) {
        return Err("missing string table sentinel".into());
    }
    Ok(bytes)
}

/// Supported ELF64 inputs. Only x86-64 has loader and debug companion profiles.
#[derive(Clone, Copy)]
pub enum Profile {
    StaticX86_64,
    StaticAarch64,
    StaticRiscv64,
    Pie,
    DynamicExec,
    Companion,
    DebugPie,
    DebugExec,
}

impl Profile {
    pub fn is_dynamic(self) -> bool {
        matches!(self, Self::Pie | Self::DynamicExec | Self::DebugPie | Self::DebugExec)
    }

    pub fn accepts(self, header: &elf::FileHeader64<Le>) -> bool {
        let kind = header.e_type(Le);
        let machine = header.e_machine(Le);
        if !header.is_little_endian() {
            return false;
        }
        let ordinary = matches!(kind, elf::ET_REL | elf::ET_EXEC);
        let sysv = header.e_ident.os_abi == elf::ELFOSABI_NONE && header.e_ident.abi_version == 0;
        match self {
            Self::StaticX86_64 | Self::Companion => ordinary && machine == elf::EM_X86_64,
            Self::StaticAarch64 => ordinary && machine == elf::EM_AARCH64 && header.e_flags(Le) == 0 && sysv,
            Self::StaticRiscv64 => {
                ordinary && machine == elf::EM_RISCV && header.e_flags(Le) & !elf::EF_RISCV_RVC == 0 && sysv
            }
            Self::Pie | Self::DebugPie => machine == elf::EM_X86_64 && kind == elf::ET_DYN,
            Self::DynamicExec | Self::DebugExec => machine == elf::EM_X86_64 && kind == elf::ET_EXEC,
        }
    }
}
