//! Transcoding an object mapped from its file splices its verbatim
//! sections in place (`bald_input_splice`); the image must say exactly what
//! the copied image says, at other offsets.
#![cfg(target_os = "linux")]

use bald_input_storage::LinkStorage;
use std::io::Write;

const TEXT: usize = 300 << 10;

/// An object of `class` (1 = 32-bit, 2 = 64-bit) and byte order `msb`:
/// a large `.text`, a symbol table, a relocation table, a string table and
/// a COMDAT group.
fn object(class: u8, msb: bool, machine: u16, rel: bool) -> Vec<u8> {
    let wide = class == 2;
    let (ehdr, shdr, sym) = if wide { (64, 64, 24) } else { (52, 40, 16) };
    let word = if wide { 8 } else { 4 };
    let put = |d: &mut Vec<u8>, at: usize, width: usize, v: u64| {
        let bytes = if msb { v.to_be_bytes()[8 - width..].to_vec() } else { v.to_le_bytes()[..width].to_vec() };
        d[at..at + width].copy_from_slice(&bytes);
    };
    let mut d = vec![0u8; ehdr];
    d[..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', class, if msb { 2 } else { 1 }, 1]);
    put(&mut d, 16, 2, 1); // ET_REL
    put(&mut d, 18, 2, u64::from(machine));
    put(&mut d, 20, 4, 1);
    let text = d.len();
    d.extend((0..TEXT).map(|i| (i * 13 % 251) as u8));
    let symtab = d.len();
    d.resize(symtab + 2 * sym, 0);
    put(&mut d, symtab + sym, 4, 1);
    if wide {
        d[symtab + sym + 4] = 0x12;
        put(&mut d, symtab + sym + 6, 2, 1);
        put(&mut d, symtab + sym + 8, 8, 16);
    } else {
        put(&mut d, symtab + sym + 4, 4, 16);
        d[symtab + sym + 12] = 0x12;
        put(&mut d, symtab + sym + 14, 2, 1);
    }
    let relocs = d.len();
    let entry = if wide {
        24
    } else if rel {
        8
    } else {
        12
    };
    d.resize(relocs + entry, 0);
    put(&mut d, relocs, word, 8);
    if wide {
        put(&mut d, relocs + 8, 8, (1 << 32) | 1);
    } else {
        put(&mut d, relocs + 4, 4, (1 << 8) | 1);
    }
    let strtab = d.len();
    d.extend_from_slice(b"\0f\0");
    let group = d.len().next_multiple_of(4);
    d.resize(group + 8, 0);
    put(&mut d, group, 4, 1);
    put(&mut d, group + 4, 4, 1);
    let shoff = d.len().next_multiple_of(8);
    d.resize(shoff + 6 * shdr, 0);
    let header = |d: &mut Vec<u8>, i: usize, fields: [u64; 10]| {
        let widths = if wide { [4, 4, 8, 8, 8, 8, 4, 4, 8, 8] } else { [4; 10] };
        let mut at = shoff + i * shdr;
        for (value, width) in fields.into_iter().zip(widths) {
            put(d, at, width, value);
            at += width;
        }
    };
    let reloc_type = if rel { 9 } else { 4 };
    header(&mut d, 1, [0, 1, 6, 0, text as u64, TEXT as u64, 0, 0, 4, 0]);
    header(&mut d, 2, [0, 2, 0, 0, symtab as u64, 2 * sym as u64, 4, 1, word as u64, sym as u64]);
    header(&mut d, 3, [0, reloc_type, 0x40, 0, relocs as u64, entry as u64, 2, 1, word as u64, entry as u64]);
    header(&mut d, 4, [0, 3, 0, 0, strtab as u64, 3, 0, 0, 1, 0]);
    header(&mut d, 5, [0, 17, 0, 0, group as u64, 8, 2, 1, 4, 4]);
    let (shoff_at, counts) = if wide { (40, 58) } else { (32, 46) };
    put(&mut d, shoff_at, word, shoff as u64);
    put(&mut d, counts, 2, shdr as u64);
    put(&mut d, counts + 2, 2, 6);
    put(&mut d, counts + 4, 2, 4);
    put(&mut d, if wide { 52 } else { 40 }, 2, ehdr as u64);
    d
}

fn sections(image: &[u8]) -> Vec<([u8; 64], &[u8])> {
    let shoff = u64::from_le_bytes(image[40..48].try_into().unwrap()) as usize;
    let count = u16::from_le_bytes(image[60..62].try_into().unwrap()) as usize;
    (0..count)
        .map(|i| {
            let mut header: [u8; 64] = image[shoff + i * 64..shoff + (i + 1) * 64].try_into().unwrap();
            let offset = u64::from_le_bytes(header[24..32].try_into().unwrap()) as usize;
            let size = u64::from_le_bytes(header[32..40].try_into().unwrap()) as usize;
            let ty = u32::from_le_bytes(header[4..8].try_into().unwrap());
            header[24..32].fill(0);
            (header, if ty == 8 || i == 0 { &[][..] } else { &image[offset..offset + size] })
        })
        .collect()
}

#[test]
fn spliced_images_match_copied_ones() {
    for (what, data) in [
        ("i386", object(1, false, 3, true)),
        ("ppc32", object(1, true, 20, false)),
        ("s390x", object(2, true, 22, false)),
    ] {
        let storage = LinkStorage::new();
        let heap = data.clone();
        let copied = bald_test_support_par::par(|par| bald_input_elf32::transcode(par, &storage, what, &heap)).unwrap();
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&data).unwrap();
        // SAFETY: the test owns the temporary file and never changes it.
        let map = unsafe { memmap2::Mmap::map(&file) }.unwrap();
        bald_input_splice::note_shared_mapping(&map);
        let mapped = storage.retain(map);
        let spliced =
            bald_test_support_par::par(|par| bald_input_elf32::transcode(par, &storage, what, mapped)).unwrap();
        let (a, b) = (sections(copied), sections(spliced));
        assert_eq!(a, b, "{what}");
        // The spliced .text sits after a page-aligned prefix, not where the
        // copy laid it out.
        let offset = |image: &[u8]| {
            let shoff = u64::from_le_bytes(image[40..48].try_into().unwrap()) as usize;
            u64::from_le_bytes(image[shoff + 64 + 24..shoff + 64 + 32].try_into().unwrap())
        };
        assert!(offset(spliced) >= 4096 && offset(spliced) != offset(copied), "{what}: not spliced");
        let (mut ha, mut hb) = (copied[..64].to_vec(), spliced[..64].to_vec());
        ha[40..48].fill(0);
        hb[40..48].fill(0);
        assert_eq!(ha, hb, "{what}");
    }
}
