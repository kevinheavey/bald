use super::{replace_contributions, retire_definitions};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types as types;
use bald_pdb_model::Contribution;
use rustc_hash::FxHashSet;

/// An LF_STRUCTURE2 record: 32-bit properties at 4, field list, derivation
/// list and vtable shape at 8, 12 and 16, then its member count, size and
/// name.
fn structure2(count: &[u8]) -> Vec<u8> {
    let mut record = vec![0, 0, 0x09, 0x16];
    record.extend_from_slice(&0x200u32.to_le_bytes());
    for field in [0x1001u32, 0x1002, 0x1003] {
        record.extend_from_slice(&field.to_le_bytes());
    }
    record.extend_from_slice(count);
    record.extend_from_slice(&8u16.to_le_bytes());
    record.extend_from_slice(b"S\0");
    while record.len() % 4 != 0 {
        record.push(0xf0 | (4 - record.len() % 4) as u8);
    }
    let len = (record.len() - 2) as u16;
    Le::put_at::<u16>(&mut record, 0, len);
    record
}

/// A superseded definition becomes a forward reference with no members,
/// in place, whatever width its member count's numeric leaf has.
#[test]
fn superseded_definitions_with_wide_member_counts_are_retired() {
    for (count, zero) in [
        (vec![3, 0], vec![0, 0]),
        (vec![0x02, 0x80, 0x00, 0x80], vec![0x02, 0x80, 0, 0]),
        (vec![0x04, 0x80, 0x00, 0x00, 0x01, 0x00], vec![0x04, 0x80, 0, 0, 0, 0]),
    ] {
        let record = structure2(&count);
        let mut records = types::Records { offsets: vec![0], bytes: record.clone() };
        let mut hashes = vec![0xff; 4];
        let superseded = FxHashSet::from_iter([types::FIRST]);
        let changed = retire_definitions(&mut records, &mut hashes, &superseded).unwrap();
        assert_eq!(changed, vec![0..record.len()], "{count:?}");
        let retired = &records.bytes;
        assert_eq!(retired.len(), record.len());
        assert_eq!(Le::get_at::<u32>(retired, 4), 0x280);
        assert!(retired[8..20].iter().all(|&b| b == 0), "{count:?}");
        assert_eq!(&retired[20..20 + zero.len()], zero.as_slice(), "{count:?}");
        assert_eq!(retired[20 + zero.len()..], record[20 + count.len()..]);
        assert_ne!(hashes, [0xff; 4]);
    }
}

/// A re-placed module's contributions replace its old ones, and kept
/// modules' contributions the re-sorted exception table moved follow their
/// records, so the array stays sorted.
#[test]
fn replaced_contributions_move_kept_exception_records() {
    let entry = |module, section, offset| Contribution {
        module,
        section,
        offset,
        size: 12,
        characteristics: 0x4000_0040,
        data_crc: 0,
    };
    let old = [entry(0, 1, 0), entry(1, 1, 16), entry(0, 4, 0), entry(1, 4, 12), entry(2, 4, 24)];
    let mut dbi = vec![0u8; 64];
    dbi.extend_from_slice(&0xf12e_ba2du32.to_le_bytes()); // DBI SC version 6.0
    for c in &old {
        dbi.extend_from_slice(&bald_pdb_sections::sections::contribution(c));
    }
    let end = dbi.len();
    dbi.extend_from_slice(b"tail");
    // Module 0 gains a record at 12, which pushes modules 1 and 2 down.
    let new = [entry(0, 1, 0), entry(0, 4, 0), entry(0, 4, 12)];
    let moved = [(12, 24), (24, 36)];
    bald_test_support_par::par(|par| replace_contributions(par, &mut dbi, 64, end, &[(0, &new)], &[(4, &moved[..])]))
        .unwrap();
    assert_eq!(Le::get_at::<u32>(&dbi, 28), 4 + 6 * 28);
    let list: Vec<(u16, u16, u32)> = dbi[68..68 + 6 * 28]
        .chunks(28)
        .map(|e| {
            let at = |i: usize| Le::get_at::<u32>(e, i);
            (u16::from_le_bytes([e[16], e[17]]), u16::from_le_bytes([e[0], e[1]]), at(4))
        })
        .collect();
    assert_eq!(list, [(0, 1, 0), (1, 1, 16), (0, 4, 0), (0, 4, 12), (1, 4, 24), (2, 4, 36)]);
    assert!(dbi.ends_with(b"tail"));
}

/// The serial merge: kept entries, then new and moved ones, stably sorted.
fn reference(old: &[[u8; 28]], modules: &[(usize, &[Contribution])], moved: Option<(u16, &[(u32, u32)])>) -> Vec<u8> {
    let replaced: FxHashSet<usize> = modules.iter().map(|m| m.0).collect();
    let mut added: Vec<[u8; 28]> =
        modules.iter().flat_map(|(_, list)| list.iter().map(bald_pdb_sections::sections::contribution)).collect();
    let mut all = Vec::new();
    for e in old.iter().filter(|e| !replaced.contains(&usize::from(u16::from_le_bytes([e[16], e[17]])))) {
        let (section, list) = moved.unwrap();
        match list.binary_search_by_key(&u32::from_le_bytes([e[4], e[5], e[6], e[7]]), |m| m.0) {
            Ok(at) if u16::from_le_bytes([e[0], e[1]]) == section => {
                let mut e = *e;
                Le::put_at::<u32>(&mut e, 4, list[at].1);
                added.push(e);
            }
            _ => all.push(*e),
        }
    }
    all.extend(added);
    all.sort_by_key(super::contribution_key);
    all.concat()
}

/// Lists past one parallel part, with repeated keys, replaced modules and
/// moved entries, merge as the serial merge did, sorted or not.
#[test]
fn parallel_contribution_merge_matches_the_serial_one() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = move |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % n
    };
    for (count, sorted) in [(50_000usize, true), (50_000, false), (3, true), (0, true)] {
        let entry = |module: u16, section: u16, offset: u32| Contribution {
            module,
            section,
            offset,
            size: 4,
            characteristics: 0x6000_0020,
            data_crc: 0,
        };
        let mut old: Vec<Contribution> =
            (0..count).map(|_| entry(random(40) as u16, 1 + random(3) as u16, random(4000) as u32 * 4)).collect();
        if sorted {
            old.sort_by_key(|c| (c.section, c.offset, c.module));
        }
        let new: Vec<Contribution> =
            (0..300).map(|_| entry(7, 1 + random(3) as u16, random(4000) as u32 * 4)).collect();
        let mut moved: Vec<(u32, u32)> = (0..500).map(|_| (random(4000) as u32 * 4, random(4000) as u32 * 4)).collect();
        moved.sort_unstable_by_key(|m| m.0);
        moved.dedup_by_key(|m| m.0);
        let old_bytes: Vec<[u8; 28]> = old.iter().map(bald_pdb_sections::sections::contribution).collect();
        let mut dbi = vec![0u8; 64];
        dbi.extend_from_slice(&0xf12e_ba2du32.to_le_bytes());
        dbi.extend(old_bytes.iter().flatten());
        let end = dbi.len();
        dbi.extend_from_slice(b"tail");
        let modules: [(usize, &[Contribution]); 2] = [(7, &new), (11, &[])];
        bald_test_support_par::par(|par| replace_contributions(par, &mut dbi, 64, end, &modules, &[(2, &moved[..])]))
            .unwrap();
        let expected = reference(&old_bytes, &modules, Some((2, &moved)));
        assert_eq!(&dbi[68..dbi.len() - 4], expected.as_slice(), "{count} sorted={sorted}");
        assert!(dbi.ends_with(b"tail"));
    }
}
