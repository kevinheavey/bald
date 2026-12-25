use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY};

/// The flags BFD's special-section table (`_bfd_elf_special_sections`, and
/// x86-64's own entries) gives an output section of this name that no input
/// section initialized: `.data : { QUAD(0) }` is writable, `.text.x` executable.
/// Entries are exact (`=`), a prefix (`*`), or the name and its `.`-suffixed
/// children (`.`), as BFD's suffix lengths 0, -1 and -2 match. ld.lld
/// derives nothing from the name, but every link has its `.got` and
/// `.got.plt`: placed by name even when empty, they make those writable.
pub fn name_flags(name: &[u8], lld: bool, x86_64: bool) -> u64 {
    const WA: u64 = SHF_ALLOC | SHF_WRITE;
    if lld {
        return if matches!(name, b".got" | b".got.plt") { WA } else { 0 };
    }
    const AX: u64 = SHF_ALLOC | SHF_EXECINSTR;
    const LARGE: u64 = 0x1000_0000;
    const GENERIC: &[(&[u8], u8, u64)] = &[
        (b".bss", b'.', WA),
        (b".data", b'.', WA),
        (b".data1", b'=', WA),
        (b".dynamic", b'=', SHF_ALLOC),
        (b".fini", b'=', AX),
        (b".fini_array", b'.', WA),
        (b".gnu.linkonce.b", b'.', WA),
        (b".got", b'=', WA),
        (b".init", b'=', AX),
        (b".init_array", b'.', WA),
        (b".noinit", b'.', WA),
        (b".persistent.bss", b'=', WA),
        (b".persistent", b'.', WA),
        (b".preinit_array", b'.', WA),
        (b".plt", b'=', AX),
        (b".tbss", b'.', WA | SHF_TLS),
        (b".tdata", b'.', WA | SHF_TLS),
        (b".text", b'.', AX),
    ];
    const X86_64: &[(&[u8], u8, u64)] = &[
        (b".gnu.linkonce.lb", b'.', WA | LARGE),
        (b".gnu.linkonce.lr", b'.', SHF_ALLOC | LARGE),
        (b".gnu.linkonce.lt", b'.', AX | LARGE),
        (b".lbss", b'.', WA | LARGE),
        (b".ldata", b'.', WA | LARGE),
        (b".lrodata", b'.', SHF_ALLOC | LARGE),
    ];
    let matches = |&&(prefix, kind, _): &&(&[u8], u8, u64)| {
        name.strip_prefix(prefix).is_some_and(|rest| match kind {
            b'=' => rest.is_empty(),
            b'.' => rest.is_empty() || rest[0] == b'.',
            _ => true,
        })
    };
    // BFD searches the backend's table before the generic one.
    let backend = if x86_64 { X86_64 } else { &[] };
    backend.iter().find(matches).or_else(|| GENERIC.iter().find(matches)).map_or(0, |&(_, _, flags)| flags)
}

pub fn array_type(name: &[u8], sh_type: u32) -> u32 {
    match name {
        b".init_array" => SHT_INIT_ARRAY,
        b".fini_array" => SHT_FINI_ARRAY,
        b".preinit_array" => SHT_PREINIT_ARRAY,
        _ => sh_type,
    }
}

/// The flags and type of a script's output section that `-r` keeps only for
/// its symbols. GNU ld gives it those its name implies, which the final link
/// needs of a `.tbss`, and otherwise no storage at all.
pub fn partial_shell(name: &[u8], lld: bool, x86_64: bool) -> (u64, u32) {
    let family = |base: &[u8]| name.strip_prefix(base).is_some_and(|rest| rest.is_empty() || rest[0] == b'.');
    let implied = name_flags(name, false, x86_64);
    if lld || implied == 0 && !family(b".rodata") && name != b".rodata1" {
        let note = name.starts_with(b".note");
        return (SHF_WRITE, if note { bald_elf_types::SHT_NOTE } else { bald_elf_types::SHT_PROGBITS });
    }
    const EMPTY: [&[u8]; 6] =
        [b".bss", b".tbss", b".noinit", b".persistent.bss", b".gnu.linkonce.b", b".gnu.linkonce.lb"];
    let sh_type = if EMPTY.into_iter().any(family) || x86_64 && family(b".lbss") {
        bald_elf_types::SHT_NOBITS
    } else {
        let arrays: [&[u8]; 3] = [b".init_array", b".fini_array", b".preinit_array"];
        array_type(arrays.into_iter().find(|base| family(base)).unwrap_or(name), bald_elf_types::SHT_PROGBITS)
    };
    (implied | SHF_ALLOC | SHF_WRITE, sh_type)
}

/// [`partial_shell`] for a body that only reserves space, if its name implies
/// storage. `flags` are the section's so far: only x86-64 makes one large.
pub fn partial_space(name: &[u8], flags: u64) -> Option<(u64, u32)> {
    let (implied, sh_type) = partial_shell(name, false, flags & 0x1000_0000 != 0);
    (implied & SHF_ALLOC != 0).then_some((implied, sh_type))
}

/// The flags and type of a section of the linker's own that is described and
/// kept, but empty.
pub fn empty_backend(name: &[u8]) -> Option<(u64, u32)> {
    let (extra, sh_type) = match name {
        b".hash" => (0, bald_elf_types::SHT_HASH),
        b".data.rel.ro" => (0, bald_elf_types::SHT_PROGBITS),
        b".tbss" => (SHF_TLS, bald_elf_types::SHT_NOBITS),
        b".dynbss" => (0, bald_elf_types::SHT_NOBITS),
        _ => return None,
    };
    Some((SHF_ALLOC | SHF_WRITE | extra, sh_type))
}

/// INFO-like descriptions use the default type implied by the output name.
pub fn nonallocated_output_type(name: &[u8]) -> u32 {
    array_type(
        name,
        if name == b".rela" || name.starts_with(b".rela.") {
            bald_elf_types::SHT_RELA
        } else if name == b".rel" || name.starts_with(b".rel.") {
            bald_elf_types::SHT_REL
        } else {
            bald_elf_types::SHT_PROGBITS
        },
    )
}

/// Whether an output (name, type) with a linker's section (name, type) in it is
/// a table such as `.dynamic`: GNU ld types those by their name, also behind inputs.
pub fn named_table(output: (&[u8], u32), made: (&[u8], u32)) -> bool {
    use bald_elf_types::{SHT_NOBITS, SHT_NOTE, SHT_PROGBITS, SHT_RISCV_ATTRIBUTES};
    const SHT_GNU_ATTRIBUTES: u32 = 0x6fff_fff5;
    output == (made.0, SHT_PROGBITS)
        && !matches!(made.1, SHT_PROGBITS | SHT_NOBITS | SHT_NOTE | SHT_RISCV_ATTRIBUTES | SHT_GNU_ATTRIBUTES)
}

/// Rebuilt attributes have no allocation flags of their own; scripts add storage.
pub fn backend_flags(name: &[u8], flags: u64) -> u64 {
    if matches!(name, b".riscv.attributes" | b".ARM.attributes" | b".gnu.attributes") { 0 } else { flags }
}
