use bald_elf_abi::{Ehdr, Shdr, Sym};
use bald_elf_types::{EM_X86_64, SHN_ABS, STB_GLOBAL, STB_WEAK, STT_OBJECT, VERSYM_HIDDEN};
use bytemuck::Zeroable as _;

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_error(_: &mut anyhow::Error) {
    panic!("valid section rejected")
}

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected diagnostic")
}

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

// Use one bucket and two definitions of A. Both their value and visibility
// cross the section boundary. The native test also builds the names, orders
// the symbols and parses version definitions through SharedObject::parse.
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(6)]
fn headers_preserve_definition_identity() {
    let (weak, hide_first, hide_second): (bool, bool, bool) = kani::any();
    let values: [u64; 2] = kani::any();
    let mut image = [0u64; 64];
    let bytes: &mut [u8] = bytemuck::cast_slice_mut(&mut image);
    let mut eh = Ehdr {
        e_type: super::ET_DYN,
        e_machine: EM_X86_64,
        e_version: 1,
        e_ehsize: 64,
        e_shoff: 64,
        e_shentsize: 64,
        e_shnum: 5,
        ..Ehdr::zeroed()
    };
    eh.e_ident[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[..64].copy_from_slice(bytemuck::bytes_of(&eh));
    let sections: &mut [Shdr] = bytemuck::cast_slice_mut(&mut bytes[64..384]);
    let header = |sh_type, sh_offset, sh_size, sh_link, sh_entsize, sh_addralign| Shdr {
        sh_type,
        sh_offset,
        sh_size,
        sh_link,
        sh_entsize,
        sh_addralign,
        ..Shdr::zeroed()
    };
    sections[1] = header(super::SHT_STRTAB, 384, 3, 0, 0, 1);
    sections[2] = header(super::SHT_DYNSYM, 392, 72, 1, 24, 8);
    sections[2].sh_info = 1;
    sections[3] = header(super::SHT_GNU_VERSYM, 464, 6, 2, 2, 2);
    sections[4] = header(super::SHT_GNU_HASH, 472, 36, 2, 0, 8);
    bytes[385] = b'A';
    let rows: &mut [Sym] = bytemuck::cast_slice_mut(&mut bytes[392..464]);
    let row = |binding: u8, st_value| Sym {
        st_name: 1,
        st_info: (binding << 4) | STT_OBJECT,
        st_value,
        st_shndx: SHN_ABS,
        ..Sym::zeroed()
    };
    rows[1] = row(if weak { STB_WEAK } else { STB_GLOBAL }, values[0]);
    rows[2] = row(STB_GLOBAL, values[1]);
    let version = |hide| if hide { VERSYM_HIDDEN | 2 } else { 2u16 };
    bytes[464..470].copy_from_slice(bytemuck::cast_slice(&[0, version(hide_first), version(hide_second)]));
    // GNU hash(A) = 177638, bloom bits 38 and 0, second chain word terminates.
    bytes[472..508].copy_from_slice(bytemuck::cast_slice(&[1u32, 1, 1, 26, 1, 64, 1, 177638, 177639]));
    let (eh, sections) = super::headers("a", bytes).unwrap();
    let vs = super::parse_versym("a", bytes, sections).unwrap().unwrap();
    let sh = sections.iter().find(|s| s.sh_type == super::SHT_DYNSYM).unwrap();
    let table = super::dynsym("a", bytes, eh, sections, sh, Some(vs.len()), false).unwrap();
    assert_eq!(table.syms.len(), 3);
    assert_eq!(table.syms[0].st_name, 0);
    assert_eq!(vs.len(), 3);
    let lookup = bald_dso_gnu_hash::Lookup::new(
        table.syms,
        table.strtab,
        Some(vs),
        &[],
        sh.sh_info as usize,
        eh.e_machine,
        table.hash,
    );
    assert!(lookup.hashed());
    let found = lookup.find(b"A");
    let expected = if !hide_first && (!weak || hide_second) {
        Some(1)
    } else if !hide_second {
        Some(2)
    } else {
        None
    };
    assert_eq!(found, expected);
    if let Some(i) = found {
        assert_eq!(table.syms[i].st_value, values[i - 1]);
    }
    kani::cover!(weak && !hide_first && found == Some(2), "strong supersedes weak");
    kani::cover!(weak && found == Some(1), "visible weak fallback");
    kani::cover!(found.is_none(), "both definitions hidden");
}
