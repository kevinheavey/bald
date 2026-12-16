use bald_elf_replace_elf::Segment;
use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_relr::{relatives, rewrite};
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELR, DT_RELRENT, DT_RELRSZ, PF_R, PF_W, PT_DYNAMIC, PT_LOAD, R_X86_64_RELATIVE as RELATIVE};

// One PT_LOAD and PT_DYNAMIC. The first rewrite moves the table from
// offset 240 to 264. A stale DT_RELR would still name a decodable table.
const BASE: u64 = 0x1000;
const A: u64 = BASE + 288;
const B: u64 = A + 8;
const C: u64 = B + 8;
const DEST: Area = Area::new(BASE + 264, 264, 0, 16).unwrap();

fn fixture(original: i64) -> [u8; 352] {
    let mut data = [0; 352];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    data[16] = 3;
    data[18] = 62;
    data[20] = 1;
    data[32] = 64;
    data[52] = 64;
    data[54] = 56;
    data[56] = 2;
    let load =
        Segment { kind: PT_LOAD, flags: PF_R | PF_W, offset: 0, vaddr: BASE, filesz: 352, memsz: 352, align: 4096 };
    let dynamic = Segment {
        kind: PT_DYNAMIC,
        flags: PF_R | PF_W,
        offset: 176,
        vaddr: BASE + 176,
        filesz: 64,
        memsz: 64,
        align: 8,
    };
    data[64..120].copy_from_slice(&load.encode());
    data[120..176].copy_from_slice(&dynamic.encode());
    data[176..184].copy_from_slice(&DT_RELR.to_le_bytes());
    data[184..192].copy_from_slice(&(BASE + 240).to_le_bytes());
    data[192..200].copy_from_slice(&DT_RELRSZ.to_le_bytes());
    data[200..208].copy_from_slice(&16u64.to_le_bytes());
    data[208..216].copy_from_slice(&DT_RELRENT.to_le_bytes());
    data[216..224].copy_from_slice(&8u64.to_le_bytes());
    data[240..248].copy_from_slice(&A.to_le_bytes());
    data[248..256].copy_from_slice(&3u64.to_le_bytes()); // A, B
    data[288..296].copy_from_slice(&original.to_le_bytes());
    data[296..304].copy_from_slice(&17i64.to_le_bytes());
    data
}

fn relative(offset: u64, addend: i64) -> Rela {
    Rela { offset, addend, kind: RELATIVE, sym: 0 }
}

// Only ordinary byte writes are produced. Apply them in order, then
// rediscover the table through the new image's program headers.
fn apply(data: &mut [u8], state: &State, writes: Writes, expected: &[Rela]) {
    for (offset, bytes) in writes.bytes {
        let start = offset as usize;
        data[start..start + bytes.len()].copy_from_slice(&bytes);
    }
    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
    assert_eq!(word(184), DEST.vaddr());
    assert_eq!(word(200), state.relr.used());
    assert_eq!(word(216), 8);
    if !expected.is_empty() {
        assert_eq!(word(264), expected[0].offset);
        assert_eq!(word(272), 1 | (1 << ((expected[1].offset - expected[0].offset) / 8)));
    }
    let image = Image::parse(data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let actual = relatives(&image, RELATIVE);
    assert_eq!(actual.len(), expected.len());
    for (a, b) in actual.iter().zip(expected) {
        assert!(a == b);
    }
}

fn history(original: i64, first: i64, second: i64, shrink: bool) {
    let mut data = fixture(original);
    let mut state = State { relr: DEST, ..State::default() };
    let mut writes = Writes::default();
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let new = [relative(C, first)];
    let (other, extent) = rewrite(&image, &mut state, &|site| site == B, &new, RELATIVE, true, &mut writes).unwrap();
    assert!(other.is_empty());
    assert_eq!(state.relr.used(), 16);
    assert_eq!(extent, Some((DEST.vaddr(), DEST.offset(), 16)));
    drop(image);
    apply(&mut data, &state, writes, &[relative(A, original), relative(C, first)]);

    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut writes = Writes::default();
    let new = [relative(B, second)];
    let insert = if shrink { &[][..] } else { &new[..] };
    let (other, extent) =
        rewrite(&image, &mut state, &|site| shrink || site == A, insert, RELATIVE, true, &mut writes).unwrap();
    let size = if shrink { 0 } else { 16 };
    assert!(other.is_empty());
    assert_eq!(state.relr.used(), size);
    assert_eq!(extent, Some((DEST.vaddr(), DEST.offset(), size)));
    let expected = [relative(B, second), relative(C, first)];
    drop(image);
    apply(&mut data, &state, writes, if shrink { &[] } else { &expected });
}

#[test]
fn successive_moves_and_removal() {
    history(-7, i64::MIN, i64::MAX, false);
    history(i64::MAX, -1, 0, true);
}

#[test]
fn retained_and_new_sites_overlap_in_both_literal_and_bitmap() {
    let mut data = fixture(4);
    let mut state = State { relr: DEST, ..State::default() };
    let mut writes = Writes::default();
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let new = [relative(B, -7), relative(A, 12)];
    let (other, extent) = rewrite(&image, &mut state, &|_| false, &new, RELATIVE, true, &mut writes).unwrap();
    assert!(other.is_empty());
    assert_eq!(extent, Some((DEST.vaddr(), DEST.offset(), 16)));
    drop(image);
    apply(&mut data, &state, writes, &[new[1], new[0]]);
}

#[test]
fn only_even_symbol_free_relatives_leave_rela() {
    let mut data = fixture(4);
    let mut state = State { relr: DEST, ..State::default() };
    let mut writes = Writes::default();
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let odd = relative(C + 9, -1);
    let symbolic = Rela { sym: 1, ..relative(C + 24, 2) };
    let absolute = Rela { kind: bald_elf_types::R_X86_64_64, ..relative(C + 32, 3) };
    let packed = relative(C, -5);
    let new = [odd, packed, symbolic, absolute];
    let (other, extent) = rewrite(&image, &mut state, &|site| site == A, &new, RELATIVE, true, &mut writes).unwrap();
    assert_eq!(other, [odd, symbolic, absolute]);
    assert_eq!(extent, Some((DEST.vaddr(), DEST.offset(), 16)));
    assert_eq!(writes.bytes.len(), 4);
    drop(image);
    apply(&mut data, &state, writes, &[relative(B, 17), packed]);
}

#[test]
fn capacity_error_does_not_publish_a_table() {
    let data = fixture(4);
    let mut state = State { relr: Area::new(DEST.vaddr(), DEST.offset(), 0, 8).unwrap(), ..State::default() };
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut writes = Writes::default();
    writes.put(9, vec![37]);
    let new = [relative(C, -5)];
    let error = rewrite(&image, &mut state, &|site| site == B, &new, RELATIVE, true, &mut writes).unwrap_err();
    assert_eq!(error, "the packed relocations' room is full");
    assert_eq!(state.relr.used(), 0);
    assert_eq!(writes.bytes, [(9, vec![37])]);
}

#[test]
fn first_packable_record_after_a_long_unpacked_prefix_requires_a_table() {
    let mut data = fixture(4);
    data[176..224].fill(0); // PT_DYNAMIC has no packed relocation tags.
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut state = State { relr: DEST, ..State::default() };
    let mut writes = Writes::default();
    let mut records: Vec<_> = (0..4096).map(|n| relative(A + 1, n)).collect();
    let unchanged = rewrite(&image, &mut state, &|_| false, &records, RELATIVE, true, &mut writes).unwrap();
    assert_eq!(unchanged, (records.clone(), None));
    records.push(relative(A, -1));
    let error = rewrite(&image, &mut state, &|_| false, &records, RELATIVE, true, &mut writes).unwrap_err();
    assert_eq!(error, "a relative relocation needs the packed table the full link had no use for");
    let disabled = rewrite(&image, &mut state, &|_| false, &records, RELATIVE, false, &mut writes).unwrap();
    assert_eq!(disabled, (records, None));
    assert!(writes.bytes.is_empty());
    assert_eq!(state.relr, DEST);
}

#[test]
fn long_rewrites_match_a_fresh_map_after_each_edit() {
    use std::collections::BTreeMap;
    const TABLE: u64 = 352;
    const ROOM: u64 = 64 << 10;
    const DATA: u64 = TABLE + ROOM;
    const SIZE: u64 = DATA + 8192 * 8 + 2;
    let mut data = fixture(-7).to_vec();
    data.resize(SIZE as usize, 0);
    let load =
        Segment { kind: PT_LOAD, flags: PF_R | PF_W, offset: 0, vaddr: BASE, filesz: SIZE, memsz: SIZE, align: 4096 };
    data[64..120].copy_from_slice(&load.encode());
    let mut state = State { relr: Area::new(BASE + TABLE, TABLE, 0, ROOM).unwrap(), ..State::default() };
    let mut expected = BTreeMap::from([(A, -7), (B, 17)]);
    for round in 0..6u64 {
        let gone = |site: u64| (site / 8 + round).is_multiple_of(3);
        expected.retain(|&site, _| !gone(site));
        let mut records = Vec::new();
        let mut unpacked = Vec::new();
        // Descending input, two even residues, dense bitmaps, duplicate
        // addends and sparse replacements that overlap retained sites.
        for i in (0..8192u64).rev() {
            if round != 0 && (i + round) % 5 >= 2 {
                continue;
            }
            let site = BASE + DATA + 8 * i + if i < 4096 { 0 } else { 2 };
            let addend = (i + 8192 * round) as i64;
            if i.is_multiple_of(63) {
                records.push(relative(site, !addend));
            }
            records.push(relative(site, addend));
            expected.insert(site, addend);
            if i.is_multiple_of(17) {
                let other = match i % 3 {
                    0 => relative(site + 1, addend),
                    1 => Rela { sym: 1, ..relative(site, addend) },
                    _ => Rela { kind: bald_elf_types::R_X86_64_64, ..relative(site, addend) },
                };
                records.push(other);
                unpacked.push(other);
            }
        }
        let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let mut writes = Writes::default();
        let (other, extent) = rewrite(&image, &mut state, &gone, &records, RELATIVE, true, &mut writes).unwrap();
        assert_eq!(other, unpacked);
        assert_eq!(extent, Some((BASE + TABLE, TABLE, state.relr.used())));
        drop(image);
        for (at, bytes) in writes.bytes {
            data[at as usize..at as usize + bytes.len()].copy_from_slice(&bytes);
        }
        let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let actual = relatives(&image, RELATIVE);
        let fresh: Vec<_> = expected.iter().map(|(&site, &value)| relative(site, value)).collect();
        assert_eq!(actual, fresh);
    }
}

#[test]
fn failed_mapping_keeps_prior_writes_and_allows_a_retry() {
    let mut data = fixture(4);
    let mut state = State { relr: DEST, ..State::default() };
    let image = Image::parse(&data, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut writes = Writes::default();
    writes.put(300, vec![1, 2]);
    let new = [relative(C, 7), relative(0xffff_ffff, 23), relative(0x9000, 99)];
    let error = rewrite(&image, &mut state, &|site| site == B, &new, RELATIVE, true, &mut writes).unwrap_err();
    assert_eq!(error, "a packed relocation is outside the file");
    assert_eq!(state.relr, DEST);
    assert_eq!(writes.bytes, [(300, vec![1, 2])]);
    let new = [relative(C, -42)];
    let (other, _) = rewrite(&image, &mut state, &|site| site == B, &new, RELATIVE, true, &mut writes).unwrap();
    assert!(other.is_empty());
    drop(image);
    apply(&mut data, &state, writes, &[relative(A, 4), new[0]]);
}
