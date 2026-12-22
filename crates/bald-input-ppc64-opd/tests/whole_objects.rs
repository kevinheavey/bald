//! ELFv1 `.opd` rewriting of whole objects.

use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::{Ehdr, Rela, Shdr, Sym};
use bald_elf_ppc64_abi::{R_PPC64_ADDR64, R_PPC64_TOC};
use bald_elf_types::{
    EM_S390, ET_REL, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_CREL, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
    STB_GLOBAL, STB_LOCAL, STT_FUNC, STT_SECTION,
};
use bald_input_ppc64_opd::{growth_bound, prepare_for};
use bytemuck::Pod;

fn read<T: Pod>(data: &[u8], at: usize) -> Option<T> {
    data.get(at..at.checked_add(size_of::<T>())?).map(bytemuck::pod_read_unaligned)
}

fn table<T: Pod>(data: &[u8], header: &Shdr, name: &str) -> Result<Vec<T>> {
    let (offset, size) = (header.sh_offset as usize, header.sh_size as usize);
    let bytes = data
        .get(offset..offset.saturating_add(size))
        .with_context(|| format!("{name}: a section is outside the file"))?;
    Ok(bytes.chunks_exact(size_of::<T>()).map(bytemuck::pod_read_unaligned).collect())
}

fn store<T: Pod>(data: &mut [u8], at: usize, items: &[T]) {
    for (i, item) in items.iter().enumerate() {
        let at = at + i * size_of::<T>();
        data[at..at + size_of::<T>()].copy_from_slice(bytemuck::bytes_of(item));
    }
}

fn c_str(data: &[u8], at: usize) -> &[u8] {
    let tail = data.get(at..).unwrap_or_default();
    &tail[..tail.iter().position(|&b| b == 0).unwrap_or(tail.len())]
}

/// Rewrite a transcoded (little-endian) ELFv1 relocatable object in place;
/// see the crate documentation. Anything else is left alone. The image is
/// `out[..len]`, followed by at least `growth_bound` bytes of room; returns
/// the rewritten image's length.
fn prepare(out: &mut [u8], len: usize, name: &str) -> Result<usize> {
    prepare_for(out, len, name, true, false)
}

fn rela(offset: u64, sym: u64, rtype: u32, addend: i64) -> Rela {
    Rela { r_offset: offset, r_info: (sym << 32) | u64::from(rtype), r_addend: addend }
}

fn sym(name: u32, info: u8, shndx: u16, value: u64) -> Sym {
    Sym { st_name: name, st_info: info, st_other: 0, st_shndx: shndx, st_value: value, st_size: 0 }
}

fn header(name: u32, sh_type: u32, flags: u64, at: (usize, usize), link: u32, info: u32) -> Shdr {
    Shdr {
        sh_name: name,
        sh_type,
        sh_flags: flags,
        sh_addr: 0,
        sh_offset: at.0 as u64,
        sh_size: at.1 as u64,
        sh_link: link,
        sh_info: info,
        sh_addralign: 8,
        sh_entsize: 0,
    }
}

/// Append `bytes` 8-byte aligned; returns where they start.
fn push(out: &mut Vec<u8>, bytes: &[u8]) -> usize {
    out.resize(out.len().next_multiple_of(8), 0);
    let at = out.len();
    out.extend_from_slice(bytes);
    at
}

/// `prepare` as the transcoder runs it: in the room `growth_bound`
/// reserves, which must be enough.
fn run(out: &mut Vec<u8>) {
    let ehdr: Ehdr = read(out, 0).unwrap();
    let bound = growth_bound(&headers(out), ehdr.e_shstrndx.into(), out);
    let len = out.len();
    out.resize(len + bound, 0);
    let len = prepare(out, len, "t").unwrap();
    out.truncate(len);
}

/// `.text`, a two-descriptor `.opd` and its relocations (out of order,
/// as nothing promises otherwise), `.data` naming the second descriptor
/// through `.opd`'s section symbol, and the tables.
fn object() -> Vec<u8> {
    let syms = [
        sym(0, 0, 0, 0),
        sym(0, (STB_LOCAL << 4) | STT_SECTION, 1, 0),
        sym(0, (STB_LOCAL << 4) | STT_SECTION, 2, 0),
        sym(1, (STB_GLOBAL << 4) | STT_FUNC, 2, 0),
        sym(3, (STB_GLOBAL << 4) | STT_FUNC, 2, 24),
    ];
    let opd_relas = [
        rela(24, 1, R_PPC64_ADDR64, 16),
        rela(32, 0, R_PPC64_TOC, 0),
        rela(0, 1, R_PPC64_ADDR64, 0),
        rela(8, 0, R_PPC64_TOC, 0),
    ];
    let data_relas = [rela(0, 2, R_PPC64_ADDR64, 24)];
    let mut out = vec![0u8; 64];
    let mut place = |bytes: &[u8]| (push(&mut out, bytes), bytes.len());
    let text = place(&[0x60; 32]);
    let opd = place(&[0; 48]);
    let opd_rel = place(bytemuck::cast_slice(&opd_relas));
    let data = place(&[0; 8]);
    let data_rel = place(bytemuck::cast_slice(&data_relas));
    let symtab = place(bytemuck::cast_slice(&syms));
    let strings = place(b"\0f\0g\0");
    let names = place(b"\0.text\0.opd\0.rela.opd\0.data\0.rela.data\0.symtab\0.strtab\0.shstrtab\0");
    let headers = [
        header(0, 0, 0, (0, 0), 0, 0),
        header(1, SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, text, 0, 0),
        header(7, SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, opd, 0, 0),
        header(12, SHT_RELA, 0, opd_rel, 6, 2),
        header(22, SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, data, 0, 0),
        header(28, SHT_RELA, 0, data_rel, 6, 4),
        header(39, SHT_SYMTAB, 0, symtab, 7, 3),
        header(47, SHT_STRTAB, 0, strings, 0, 0),
        header(55, SHT_STRTAB, 0, names, 0, 0),
    ];
    let shoff = push(&mut out, bytemuck::cast_slice(&headers));
    let ehdr = Ehdr {
        e_ident: *b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\x02\0",
        e_type: ET_REL,
        e_machine: bald_elf_types::EM_PPC64,
        e_version: 1,
        e_entry: 0,
        e_phoff: 0,
        e_shoff: shoff as u64,
        e_flags: 1,
        e_ehsize: 64,
        e_phentsize: 0,
        e_phnum: 0,
        e_shentsize: 64,
        e_shnum: headers.len() as u16,
        e_shstrndx: 8,
    };
    out[..64].copy_from_slice(bytemuck::bytes_of(&ehdr));
    out
}

fn headers(out: &[u8]) -> Vec<Shdr> {
    let ehdr: Ehdr = read(out, 0).unwrap();
    (0..ehdr.e_shnum as usize).map(|i| read(out, ehdr.e_shoff as usize + i * 64).unwrap()).collect()
}

#[test]
fn each_descriptor_becomes_a_section_and_toc_names_a_symbol() {
    let mut out = object();
    run(&mut out);
    let headers = headers(&out);
    // A descriptor section and its relocations were added.
    assert_eq!(headers.len(), 11);
    assert_eq!((headers[2].sh_size, headers[9].sh_size), (24, 24));
    assert_eq!({ headers[9].sh_offset }, headers[2].sh_offset + 24);
    assert_eq!((headers[10].sh_info, headers[10].sh_size), (9, 48));
    assert_eq!({ headers[3].sh_size }, 48);
    // `g` moved into it, at its start; `.TOC.` was added last.
    let syms: Vec<Sym> = table(&out, &headers[6], "t").unwrap();
    let g = syms[5];
    assert_eq!(({ g.st_shndx }, { g.st_value }), (9, 0));
    let toc = syms.len() as u32 - 1;
    let name = c_str(&out, (headers[7].sh_offset + u64::from(syms[toc as usize].st_name)) as usize);
    assert_eq!(name, b".TOC.");
    for (name, value) in [(b".f".as_slice(), 0), (b".g".as_slice(), 16)] {
        let alias =
            syms.iter().find(|s| c_str(&out, (headers[7].sh_offset + u64::from(s.st_name)) as usize) == name).unwrap();
        assert_eq!((alias.st_shndx, alias.st_value), (1, value));
        assert_eq!(alias.st_other & 3, 2);
    }

    // Its relocations are sorted, rebased, and name `.TOC.`.
    let second: Vec<(u64, u32, u32)> =
        table::<Rela>(&out, &headers[10], "t").unwrap().iter().map(|r| (r.r_offset, r.sym(), r.rtype())).collect();
    assert_eq!(second, [(0, 1, R_PPC64_ADDR64), (8, toc, R_PPC64_TOC)]);
    // `.opd + 24` in `.data` names the section, not the global `g` that
    // another definition may replace.
    let data: Vec<Rela> = table(&out, &headers[5], "t").unwrap();
    assert_eq!((data[0].sym(), { data[0].r_addend }), (3, 0));
    assert_eq!(({ syms[3].st_info }, { syms[3].st_shndx }, { headers[6].sh_info }), (STT_SECTION, 9, 4));
}

#[test]
fn a_local_function_stands_for_its_descriptor() {
    let mut out = object();
    let symtab = headers(&out)[6];
    let mut syms: Vec<Sym> = table(&out, &symtab, "t").unwrap();
    syms.swap(3, 4);
    syms[3].st_info = STT_FUNC;
    store(&mut out, symtab.sh_offset as usize, &syms);
    let info = read::<Ehdr>(&out, 0).unwrap().e_shoff as usize + 6 * 64 + 44;
    Le::put_at(&mut out, info, 4u32);
    run(&mut out);
    let headers = headers(&out);
    let data: Vec<Rela> = table(&out, &headers[5], "t").unwrap();
    assert_eq!((data[0].sym(), { data[0].r_addend }, { headers[6].sh_info }), (3, 0, 4));
}

#[test]
fn a_missing_string_table_is_an_error_not_a_panic() {
    let section = |out: &[u8], i: usize| {
        let ehdr: Ehdr = read(out, 0).unwrap();
        ehdr.e_shoff as usize + i * 64
    };
    // The symbol table names a string table that does not exist, in
    // an object whose `R_PPC64_TOC`s need `.TOC.` named in it.
    let mut out = object();
    let at = section(&out, 6) + 40;
    Le::put_at(&mut out, at, 99u32);
    let len = out.len();
    out.resize(len + 4096, 0);
    assert!(prepare(&mut out, len, "t").is_err());
}

#[test]
fn out_of_file_name_tables_are_not_a_panic() {
    // Section and symbol names read from tables placed past the address
    // space: no `.opd` is found and nothing overflows.
    for (index, field) in [(8, 24), (7, 24)] {
        let mut out = object();
        let ehdr: Ehdr = read(&out, 0).unwrap();
        let at = ehdr.e_shoff as usize + index * 64 + field;
        Le::put_at::<u64>(&mut out, at, u64::MAX - 0x10);
        Le::put_at(&mut out, 48, 0u32);
        let len = out.len();
        out.resize(len + 4096, 0);
        let _ = prepare(&mut out, len, "t");
    }
}

#[test]
fn lld_abi_zero_opd_stays_data_while_gnu_infers_descriptors() {
    for (lld, abi, flags, count) in [(false, 0u32, 1, 11), (false, 1, 1, 11), (true, 0, 0, 9), (true, 2, 2, 9)] {
        for code_aliases in [false, true] {
            let mut out = object();
            Le::put_at::<u32>(&mut out, 48, abi);
            let ehdr: Ehdr = read(&out, 0).unwrap();
            let bound = growth_bound(&headers(&out), ehdr.e_shstrndx.into(), &out);
            let len = out.len();
            out.resize(len + bound, 0);
            let len = prepare_for(&mut out, len, "t", code_aliases, lld).unwrap();
            out.truncate(len);
            let ehdr: Ehdr = read(&out, 0).unwrap();
            // A final LLD-mode link marks it ELFv1, to be refused.
            let flags = if lld && abi == 0 && code_aliases { 1 } else { flags };
            assert_eq!({ ehdr.e_flags }, flags);
            let sections = headers(&out);
            assert_eq!(sections.len(), count);
            let syms: Vec<Sym> = table(&out, &sections[6], "t").unwrap();
            let aliases = syms
                .iter()
                .filter(|s| {
                    matches!(c_str(&out, (sections[7].sh_offset + u64::from(s.st_name)) as usize), b".f" | b".g")
                })
                .count();
            assert_eq!(aliases, if count == 11 && code_aliases { 2 } else { 0 });
            if count == 9 {
                assert_eq!({ sections[2].sh_size }, 48);
                assert_eq!((syms[4].st_shndx, syms[4].st_value), (2, 24));
                let relocs: Vec<Rela> = table(&out, &sections[5], "t").unwrap();
                assert_eq!((relocs[0].sym(), relocs[0].r_addend), (2, 24));
            }
        }
    }
}

#[test]
fn other_objects_are_left_alone() {
    let mut out = object();
    Le::put_at::<u16>(&mut out, 18, EM_S390);
    Le::put_at(&mut out, 48, 2u32);
    let before = out.clone();
    run(&mut out);
    assert_eq!(out, before, "a non-PPC64 object is not rewritten");
}

/// A CREL table with explicit addends and full-width offsets.
fn compact(rows: &[Rela]) -> Vec<u8> {
    let leb = |out: &mut Vec<u8>, mut value: i64| {
        loop {
            let byte = value as u8 & 0x7f;
            value >>= 7;
            let done = value == if byte & 0x40 == 0 { 0 } else { -1 };
            out.push(byte | u8::from(!done) << 7);
            if done {
                return;
            }
        }
    };
    let mut out = vec![(rows.len() << 3 | 4) as u8];
    let (mut offset, mut symbol, mut kind, mut addend) = (0u64, 0, 0, 0);
    for row in rows {
        let delta = row.r_offset.wrapping_sub(offset);
        out.push(0x87 | (delta as u8 & 0xf) << 3);
        let mut rest = delta >> 4;
        while rest > 0x7f {
            out.push(rest as u8 | 0x80);
            rest >>= 7;
        }
        out.push(rest as u8);
        leb(&mut out, i64::from(row.sym()) - symbol);
        leb(&mut out, i64::from(row.rtype()) - kind);
        leb(&mut out, row.r_addend - addend);
        (offset, symbol, kind, addend) = (row.r_offset, row.sym().into(), row.rtype().into(), row.r_addend);
    }
    out
}

#[test]
fn compact_relocation_tables_are_rewritten_like_full_ones() {
    let mut full = object();
    let mut small = full.clone();
    let shoff = read::<Ehdr>(&small, 0).unwrap().e_shoff as usize;
    for section in [3, 5] {
        let mut header = headers(&small)[section];
        let mut rows: Vec<Rela> = table(&small, &header, "t").unwrap();
        rows.sort_by_key(|r| r.r_offset);
        let bytes = compact(&rows);
        assert!(bytes.len() <= header.sh_size as usize);
        let at = header.sh_offset as usize;
        small[at..at + bytes.len()].copy_from_slice(&bytes);
        (header.sh_type, header.sh_size, header.sh_entsize) = (SHT_CREL, bytes.len() as u64, 1);
        store(&mut small, shoff + section * 64, &[header]);
    }
    run(&mut full);
    run(&mut small);
    let (a, b) = (headers(&full), headers(&small));
    assert_eq!(a.len(), b.len());
    for (a, b) in a.iter().zip(&b).filter(|(a, _)| a.sh_type == SHT_RELA) {
        let rows = |image: &[u8], header| {
            let rows: Vec<Rela> = table(image, header, "t").unwrap();
            rows.iter().map(|r| (r.r_offset, r.sym(), r.rtype(), r.r_addend)).collect::<Vec<_>>()
        };
        assert_eq!(({ b.sh_type }, { b.sh_info }), (SHT_RELA, { a.sh_info }));
        assert_eq!(rows(&full, a), rows(&small, b));
    }
}
