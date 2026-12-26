use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_incremental_edits::edits::replace_contributions;
use bald_pdb_model::Contribution;
use bald_pdb_sections::sections::contribution;
use rustc_hash::FxHashSet;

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
fn reference(old: &[[u8; 28]], modules: &[(usize, &[Contribution])], (section, list): (u16, &[(u32, u32)])) -> Vec<u8> {
    let replaced: FxHashSet<usize> = modules.iter().map(|m| m.0).collect();
    let mut added: Vec<[u8; 28]> =
        modules.iter().flat_map(|(_, list)| list.iter().map(bald_pdb_sections::sections::contribution)).collect();
    let mut all = Vec::new();
    for e in old.iter().filter(|e| !replaced.contains(&usize::from(u16::from_le_bytes([e[16], e[17]])))) {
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
    all.sort_by_key(|row| {
        (
            Le::get_at::<u16>(row, 0),
            Le::get_at::<u32>(row, 4),
            Le::get_at::<u32>(row, 8) != 0,
            Le::get_at::<u16>(row, 16),
        )
    });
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
        let expected = reference(&old_bytes, &modules, (2, &moved));
        assert_eq!(&dbi[68..dbi.len() - 4], expected.as_slice(), "{count} sorted={sorted}");
        assert!(dbi.ends_with(b"tail"));
    }
}

const MODULE_END: usize = 96;

fn entry(module: u16, offset: u32, size: u32) -> Contribution {
    Contribution { module, section: 2, offset, size, characteristics: 0x40, data_crc: 17 }
}

fn dbi(rows: &[Contribution]) -> Vec<u8> {
    let mut bytes = vec![0x34; MODULE_END + 4];
    Le::put_at(&mut bytes, 28, (4 + rows.len() * 28) as u32);
    for row in rows {
        bytes.extend_from_slice(&contribution(row));
    }
    bytes.extend_from_slice(b"trailing streams");
    bytes
}

// Compare the complete DBI, including the version, size and trailing streams,
// with a fresh stable sort of the kept and replacement rows.
fn check(old: &[Contribution], new: &[Contribution], shifted: &[(u32, u32)], same_slots: bool) {
    let mut actual = dbi(old);
    let at = actual.as_ptr();
    let old_bytes: Vec<_> = old.iter().map(contribution).collect();
    let sorted = reference(&old_bytes, &[(3, new)], (2, shifted));
    let mut expected = dbi(&[]);
    Le::put_at(&mut expected, 28, (4 + sorted.len()) as u32);
    expected.splice(MODULE_END + 4..MODULE_END + 4, sorted);
    let end = MODULE_END + 4 + 28 * old.len();
    bald_test_support_par::par(|par| {
        replace_contributions(par, &mut actual, MODULE_END, end, &[(3, new)], &[(2, shifted)]).unwrap();
    });
    if same_slots {
        assert_eq!(at, actual.as_ptr());
    }
    assert!(actual == expected);
}

#[test]
fn unchanged_sort_keys_preserve_repeated_and_empty_slots_in_place() {
    let old = [entry(3, 10, 0), entry(3, 10, 1), entry(3, 10, 2), entry(4, 10, 1), entry(3, 15, 4)];
    let mut new = [entry(3, 15, 7), entry(3, 10, 8), entry(3, 10, 0), entry(3, 10, 9)];
    new[1].data_crc = 42;
    new[2].characteristics = 0x77;
    check(&old, &new, &[], true);
    check(&old, &new[..3], &[], false);
    check(&old, &new, &[(10, 32)], false);
    new[0].offset = 1;
    check(&old, &new, &[], false);
}

#[test]
fn a_disordered_boundary_needs_a_full_merge_even_when_replaced_slots_match() {
    let mut old: Vec<_> = (0..33_000).map(|i| entry(7, i, 1)).collect();
    let mut new = Vec::new();
    for i in [3, 19_999, 32_999] {
        old[i] = entry(3, i as u32, 1);
        new.push(entry(3, i as u32, 3));
    }
    check(&old, &new, &[], true);
    old.swap(16_383, 16_384);
    check(&old, &new, &[], false);
}
