//! The relocatable object synthesized for `-b binary` input bytes.
use bald_elf_abi::{Ehdr, Shdr, Sym};
use bald_elf_types::{
    ET_REL, EV_CURRENT, SHF_ALLOC, SHF_WRITE, SHN_ABS, SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, STB_GLOBAL, STT_NOTYPE,
};
use bald_input_storage::LinkStorage;
mod mapping;
pub fn binary_object<'link>(storage: &'link LinkStorage, path: &std::path::Path, data: &[u8]) -> &'link [u8] {
    let (mut out, data_off) = headers::<false>(path, data.len() as u64);
    out[data_off..][..data.len()].copy_from_slice(data);
    storage.retain(out).as_slice()
}

/// `binary_object`, with `data` mapped a second time behind the headers
/// instead of copied, so a large blob needs no anonymous memory (LLD
/// #207459: under `ulimit -d` the copy cannot even be made). `None` unless
/// `data` is a page-aligned shared mapping, such as an mmapped input file.
pub fn mapped_binary_object<'link>(
    storage: &'link LinkStorage,
    path: &std::path::Path,
    data: &[u8],
) -> Option<&'link [u8]> {
    #[cfg(target_os = "linux")]
    {
        let (head, data_off) = headers::<true>(path, data.len() as u64);
        let mapping = mapping::Mapping::new(&head, data_off, data)?;
        Some(storage.retain(mapping).bytes())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (storage, path, data);
        None
    }
}

/// The object's headers and tables, and where its `.data` bytes go: after
/// the ELF header, or (`TABLES_FIRST`) after all tables, on a page boundary.
fn headers<const TABLES_FIRST: bool>(path: &std::path::Path, size: u64) -> (Vec<u8>, usize) {
    // ld's name mangling: the path as written, with everything that is not
    // alphanumeric turned into an underscore.
    let stem: String = path
        .as_os_str()
        .as_encoded_bytes()
        .iter()
        .copied()
        .map(|b| if b.is_ascii_alphanumeric() { b as char } else { '_' })
        .collect();
    let names = [format!("_binary_{stem}_start"), format!("_binary_{stem}_end"), format!("_binary_{stem}_size")];

    let mut strtab = vec![0u8];
    let mut name_offs = Vec::new();
    for n in &names {
        name_offs.push(strtab.len() as u32);
        strtab.extend_from_slice(n.as_bytes());
        strtab.push(0);
    }
    let mut shstrtab = vec![0u8];
    let mut sh_name = |text: &str| -> u32 {
        let off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(text.as_bytes());
        shstrtab.push(0);
        off
    };
    let (n_data, n_symtab, n_strtab, n_shstrtab) =
        (sh_name(".data"), sh_name(".symtab"), sh_name(".strtab"), sh_name(".shstrtab"));

    // start and end bracket the content; size is the length itself, an
    // absolute symbol — which is why reading it takes the ADDRESS of
    // `_binary_..._size`, not its contents.
    let syms = [
        Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 },
        Sym {
            st_name: name_offs[0],
            st_info: (STB_GLOBAL << 4) | STT_NOTYPE,
            st_other: 0,
            st_shndx: 1,
            st_value: 0,
            st_size: 0,
        },
        Sym {
            st_name: name_offs[1],
            st_info: (STB_GLOBAL << 4) | STT_NOTYPE,
            st_other: 0,
            st_shndx: 1,
            st_value: size,
            st_size: 0,
        },
        Sym {
            st_name: name_offs[2],
            st_info: (STB_GLOBAL << 4) | STT_NOTYPE,
            st_other: 0,
            st_shndx: SHN_ABS,
            st_value: size,
            st_size: 0,
        },
    ];

    let ehdr_size = std::mem::size_of::<Ehdr>() as u64;
    let shdr_size = std::mem::size_of::<Shdr>() as u64;
    let align8 = |v: u64| (v + 7) & !7;
    let symtab_size = (syms.len() * std::mem::size_of::<Sym>()) as u64;
    let shnum = 5u64;
    let (data_off, symtab_off) = if TABLES_FIRST {
        let tables = align8(ehdr_size + symtab_size + strtab.len() as u64 + shstrtab.len() as u64);
        (mapping::page_align(tables + shnum * shdr_size), ehdr_size)
    } else {
        (ehdr_size, align8(ehdr_size + size))
    };
    let strtab_off = symtab_off + symtab_size;
    let shstrtab_off = strtab_off + strtab.len() as u64;
    let shoff = align8(shstrtab_off + shstrtab.len() as u64);

    let mut ident = [0u8; 16];
    ident[..4].copy_from_slice(b"\x7fELF");
    ident[4] = 2; // ELFCLASS64
    ident[5] = 1; // ELFDATA2LSB
    ident[6] = EV_CURRENT;
    let ehdr = Ehdr {
        e_ident: ident,
        e_type: ET_REL,
        e_machine: 0,
        e_version: 1,
        e_entry: 0,
        e_phoff: 0,
        e_shoff: shoff,
        e_flags: 0,
        e_ehsize: ehdr_size as u16,
        e_phentsize: 0,
        e_phnum: 0,
        e_shentsize: shdr_size as u16,
        e_shnum: shnum as u16,
        e_shstrndx: 4,
    };
    let empty = Shdr {
        sh_name: 0,
        sh_type: 0,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 0,
        sh_entsize: 0,
    };
    let shdrs = [
        empty,
        Shdr {
            sh_name: n_data,
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_ALLOC | SHF_WRITE,
            sh_offset: data_off,
            sh_size: size,
            // Byte-aligned in every personality, as in GNU ld, so the blob
            // directly follows the preceding `.data` (gold PR 6584).
            sh_addralign: 1,
            ..empty
        },
        Shdr {
            sh_name: n_symtab,
            sh_type: SHT_SYMTAB,
            sh_offset: symtab_off,
            sh_size: symtab_size,
            sh_link: 3,
            sh_info: 1, // one local (the null entry)
            sh_addralign: 8,
            sh_entsize: std::mem::size_of::<Sym>() as u64,
            ..empty
        },
        Shdr {
            sh_name: n_strtab,
            sh_type: SHT_STRTAB,
            sh_offset: strtab_off,
            sh_size: strtab.len() as u64,
            sh_addralign: 1,
            ..empty
        },
        Shdr {
            sh_name: n_shstrtab,
            sh_type: SHT_STRTAB,
            sh_offset: shstrtab_off,
            sh_size: shstrtab.len() as u64,
            sh_addralign: 1,
            ..empty
        },
    ];

    let tables_end = (shoff + shdrs.len() as u64 * shdr_size) as usize;
    // The copied layout holds the data as well; the mapped one only headers.
    let mut out = vec![0u8; if TABLES_FIRST { tables_end } else { tables_end.max((data_off + size) as usize) }];
    out[..ehdr_size as usize].copy_from_slice(bytemuck::bytes_of(&ehdr));
    out[symtab_off as usize..][..symtab_size as usize].copy_from_slice(bytemuck::cast_slice(&syms));
    out[strtab_off as usize..][..strtab.len()].copy_from_slice(&strtab);
    out[shstrtab_off as usize..][..shstrtab.len()].copy_from_slice(&shstrtab);
    out[shoff as usize..tables_end].copy_from_slice(bytemuck::cast_slice(&shdrs));
    (out, data_off as usize)
}
