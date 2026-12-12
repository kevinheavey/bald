use bald_macho_types::{
    CPU_SUBTYPE_ARM64_ALL, CPU_TYPE_ARM64, LC_SYMTAB, MH_MAGIC_64, MachHeader64, Nlist64, SymtabCommand,
};

pub fn arm64_header(filetype: u32, ncmds: u32, sizeofcmds: u32) -> MachHeader64 {
    MachHeader64 {
        magic: MH_MAGIC_64,
        cputype: CPU_TYPE_ARM64,
        cpusubtype: CPU_SUBTYPE_ARM64_ALL,
        filetype,
        ncmds,
        sizeofcmds,
        flags: 0,
        reserved: 0,
    }
}

/// A symbol table followed immediately by its strings.
pub fn symtab(symoff: u32, nsyms: u32, strsize: u32) -> SymtabCommand {
    SymtabCommand {
        cmd: LC_SYMTAB,
        cmdsize: size_of::<SymtabCommand>() as u32,
        symoff,
        nsyms,
        stroff: symoff + nsyms * size_of::<Nlist64>() as u32,
        strsize,
    }
}
