use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::read_u64_le;
use bald_elf_section_table::{EHDR_SIZE, SHDR_SIZE, parse};
use bald_elf_types::SHT_STRTAB;
use bald_output_debug_split::{SectionTail, add_gdb_index_tail, add_section, section};

#[test]
fn malformed_tables_are_errors_not_panics() {
    let mut elf = vec![0u8; EHDR_SIZE];
    elf[..6].copy_from_slice(b"\x7fELF\x02\x01");
    Le::put_at::<u64>(&mut elf, 40, u64::MAX);
    Le::put_at(&mut elf, 58, u16::try_from(SHDR_SIZE).unwrap());
    Le::put_at(&mut elf, 60, 1u16);
    assert!(parse(&elf).is_err());
}

fn minimal_elf(section_alignment: u64, section_link: u32) -> Vec<u8> {
    let shoff = EHDR_SIZE;
    let shstrtab = shoff + SHDR_SIZE * 2;
    let mut elf = vec![0u8; shstrtab + 11];
    elf[..6].copy_from_slice(b"\x7fELF\x02\x01");
    Le::put_at(&mut elf, 40, u64::try_from(shoff).unwrap());
    Le::put_at(&mut elf, 58, u16::try_from(SHDR_SIZE).unwrap());
    Le::put_at(&mut elf, 60, 2u16);
    Le::put_at(&mut elf, 62, 1u16);

    let sh = shoff + SHDR_SIZE;
    Le::put_at(&mut elf, sh, 1u32);
    Le::put_at::<u32>(&mut elf, sh + 4, SHT_STRTAB);
    Le::put_at(&mut elf, sh + 24, u64::try_from(shstrtab).unwrap());
    Le::put_at(&mut elf, sh + 32, 11u64);
    Le::put_at::<u32>(&mut elf, sh + 40, section_link);
    Le::put_at::<u64>(&mut elf, sh + 48, section_alignment);
    elf[shstrtab..].copy_from_slice(b"\0.shstrtab\0");
    elf
}

#[test]
fn rejects_invalid_section_metadata() {
    assert!(parse(&minimal_elf(3, 0)).is_err());
    assert!(parse(&minimal_elf(1, 2)).is_err());
}

#[test]
fn minimal_image_round_trips_through_rewriter() {
    let elf = minimal_elf(1, 0);
    let rewritten = add_section(&elf, &[], b".extra", b"payload").unwrap();
    assert_eq!(section(&rewritten, b".extra").unwrap().map(|(bytes, _)| bytes), Some(&b"payload"[..]));
}

#[test]
fn header_segments_keep_their_file_size() {
    // PT_PHDR maps the program-header table alone, at e_phoff, and no
    // section covers it; the first PT_LOAD maps every header from 0.
    let (phoff, phdrs) = (EHDR_SIZE, 2 * 56);
    let shoff = phoff + phdrs;
    let shstrtab = shoff + SHDR_SIZE * 2;
    let mut elf = vec![0u8; shstrtab + 11];
    elf[..6].copy_from_slice(b"\x7fELF\x02\x01");
    Le::put_at(&mut elf, 32, phoff as u64);
    Le::put_at(&mut elf, 40, shoff as u64);
    Le::put_at(&mut elf, 54, 56u16);
    Le::put_at(&mut elf, 56, 2u16);
    Le::put_at(&mut elf, 58, u16::try_from(SHDR_SIZE).unwrap());
    Le::put_at(&mut elf, 60, 2u16);
    Le::put_at(&mut elf, 62, 1u16);
    for (i, (p_type, offset, size)) in [(6u32, phoff, phdrs), (1, 0, shoff)].into_iter().enumerate() {
        let ph = phoff + i * 56;
        Le::put_at::<u32>(&mut elf, ph, p_type);
        Le::put_at(&mut elf, ph + 8, offset as u64);
        Le::put_at(&mut elf, ph + 32, size as u64);
        Le::put_at(&mut elf, ph + 40, size as u64);
    }
    let sh = shoff + SHDR_SIZE;
    Le::put_at(&mut elf, sh, 1u32);
    Le::put_at::<u32>(&mut elf, sh + 4, SHT_STRTAB);
    Le::put_at(&mut elf, sh + 24, shstrtab as u64);
    Le::put_at(&mut elf, sh + 32, 11u64);
    Le::put_at(&mut elf, sh + 48, 1u64);
    elf[shstrtab..].copy_from_slice(b"\0.shstrtab\0");
    let rewritten = add_section(&elf, &[], b".extra", b"payload").unwrap();
    let sizes: Vec<u64> = parse(&rewritten).unwrap().phdrs.iter().map(|ph| ph.p_filesz).collect();
    assert_eq!(sizes, [phdrs as u64, shoff as u64]);
}

fn apply_tail(mut elf: Vec<u8>, tail: SectionTail, body: &[u8]) -> Vec<u8> {
    assert_eq!(body.len(), tail.body_len);
    let at = usize::try_from(tail.at).unwrap();
    elf.truncate(at);
    elf.extend_from_slice(&tail.head);
    elf.extend_from_slice(body);
    elf.extend_from_slice(&tail.rest);
    Le::put_at::<u64>(&mut elf, 40, tail.section_headers);
    Le::put_at::<u16>(&mut elf, 60, tail.section_count);
    Le::put_at::<u16>(&mut elf, 62, tail.section_names);
    elf
}

#[test]
fn section_tail_reuses_old_headers_and_leaves_indices_stable() {
    // `add_section` produces the normal shape: every section body before
    // the final header table. The tail planner should overwrite that
    // table, hide the named old section with an SHT_NULL hole, and make
    // both the new body and the untouched original string table readable.
    let elf = add_section(&minimal_elf(1, 0), &[], b".old", b"old body").unwrap();
    let old_shoff = read_u64_le(&elf, 40).unwrap();
    let tail = add_gdb_index_tail(&elf, &[b".old"], b"new body".len()).unwrap();
    assert_eq!(tail.at, old_shoff);
    let rewritten = apply_tail(elf, tail, b"new body");
    assert_eq!(section(&rewritten, b".old").unwrap(), None);
    assert_eq!(section(&rewritten, b".gdb_index").unwrap().map(|(bytes, _)| bytes), Some(&b"new body"[..]));
}
