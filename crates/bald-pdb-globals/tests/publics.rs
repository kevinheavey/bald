//! Publics replaced in a publics stream.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{u16_at, u32_at};
use bald_pdb_globals::globals::{replace_publics, replace_publics_after};
use bald_pdb_index::index::{Entry, hash_stream, name, named_record_size};
use bald_pdb_index::records::Runs;
use bald_pdb_model::push32;

fn public(name: &str, section: u16, offset: u32) -> Vec<u8> {
    let size = named_record_size(name.as_bytes());
    let mut record = vec![0; size];
    Le::put_at(&mut record, 0, (size - 2) as u16);
    Le::put_at::<u16>(&mut record, 2, 0x110eu16);
    Le::put_at::<u32>(&mut record, 8, offset);
    Le::put_at::<u16>(&mut record, 12, section);
    record[14..14 + name.len()].copy_from_slice(name.as_bytes());
    record
}

/// A publics stream as a full link writes it: the hash, then the
/// address map sorted by (section, offset, name, record).
fn publics_stream(entries: &[(String, u32)], global: &[u8]) -> Vec<u8> {
    let list: Vec<Entry<'_>> =
        entries.iter().map(|(name, offset)| Entry { name: name.as_bytes(), offset: *offset }).collect();
    let hash = bald_test_support_par::par(|par| hash_stream(par, &list)).unwrap();
    let mut map: Vec<u32> = entries.iter().map(|e| e.1).collect();
    map.sort_by_key(|&offset| {
        let record = &global[offset as usize..];
        let at = (u16_at(record, 12).unwrap(), u32_at(record, 8).unwrap());
        (at, name(record, 14).unwrap().to_vec(), offset)
    });
    let mut out = vec![0u8; 28];
    Le::put_at(&mut out, 0, hash.len() as u32);
    Le::put_at::<u32>(&mut out, 4, map.len() as u32 * 4);
    out.extend_from_slice(&hash);
    for offset in map {
        push32(&mut out, offset);
    }
    out
}

#[test]
fn public_edits_match_a_full_rebuild() {
    let mut global = Vec::new();
    let mut entries = Vec::new();
    for i in 0..3000u32 {
        let name = format!("public_{i}");
        let offset = global.len() as u32;
        global.extend(public(&name, 1 + (i % 3) as u16, i * 7919 % 5000));
        entries.push((name, offset));
    }
    let original = publics_stream(&entries, &global);
    let end = global.len() as u32;
    let changed = [
        bald_pdb_model::PublicSymbol { name: b"public_5", section: 2, offset: 17, function: false },
        bald_pdb_model::PublicSymbol { name: b"fresh", section: 1, offset: 3, function: false },
    ];
    let old = global.clone();
    let mut rewritten = Vec::new();
    let retired = |name: &[u8]| name == b"public_9";
    let replaced = bald_test_support_par::par(|par| {
        replace_publics(par, &original, &mut global, &changed, Some(&retired), &mut false, &mut rewritten)
    })
    .unwrap();
    // Both the replaced and the retired public straddle run boundaries.
    // The address map and hash must use offsets in the combined stream.
    let a = entries[5].1 as usize + 1;
    let b = entries[9].1 as usize + 16;
    let ranges = [(0, a), (a, b - a), (b, end as usize - b)];
    let runs = Runs::new(&old, &ranges).unwrap();
    for mut ascii in [true, false] {
        let mut tail = Vec::new();
        let patched = bald_test_support_par::par(|par| {
            replace_publics_after(
                par,
                &original,
                Some(&runs),
                &mut tail,
                &changed,
                Some(&|name| name == b"public_9"),
                &mut ascii,
                &mut Vec::new(),
            )
        })
        .unwrap();
        // Nothing before the added records changes: both are appended.
        let mut entries = entries.clone();
        entries.retain(|(name, _)| name != "public_5" && name != "public_9");
        entries.push(("public_5".into(), end));
        entries.push(("fresh".into(), end + named_record_size(b"public_5") as u32));
        let mut whole = old.clone();
        whole.extend(tail);
        assert_eq!(patched, publics_stream(&entries, &whole));
    }
    // The changed public's record takes the place of the old one.
    entries.retain(|(name, _)| name != "public_9");
    entries.push(("fresh".into(), end));
    let at = entries[5].1 as usize;
    assert_eq!(rewritten.len(), 1);
    assert_eq!(rewritten[0], at..at + named_record_size(b"public_5"));
    assert_eq!(global.len(), end as usize + named_record_size(b"fresh"));
    assert_eq!(replaced, publics_stream(&entries, &global));
}

/// Edits that define the same names again leave the records as many as they
/// were: names twice, in both cases, too long for a record, and not ASCII.
#[test]
fn publics_replaced_again_and_again_do_not_grow() {
    let long = "l".repeat(bald_pdb_index::index::MAX_RECORD_NAME);
    let mut names: Vec<String> = (0..200).map(|i| format!("{}_{}", ["name", "Name"][i % 2], i / 2)).collect();
    names.extend(["name_7".into(), "name_7".into(), "λ".into(), format!("{long}a"), format!("{long}b"), long]);
    let mut state = 1u32;
    let mut random = |below: u32| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) % below
    };
    bald_test_support_par::par(|par| {
        let empty = publics_stream(&[], &[]);
        let (mut psi, mut global, mut size) = (empty.clone(), Vec::new(), 0);
        for edit in 0..12 {
            let publics: Vec<_> = (names.iter())
                .map(|name| bald_pdb_model::PublicSymbol {
                    name: name.as_bytes(),
                    section: 1 + random(2) as u16,
                    offset: random(40),
                    function: random(2) == 0,
                })
                .collect();
            let (before, mut rewritten) = (global.clone(), Vec::new());
            psi = replace_publics(par, &psi, &mut global, &publics, None, &mut false, &mut rewritten).unwrap();
            // The same publics laid out by a link that has no old ones.
            let mut alone = Vec::new();
            let fresh = replace_publics(par, &empty, &mut alone, &publics, None, &mut false, &mut Vec::new()).unwrap();
            assert_eq!(global.len(), alone.len());
            if edit == 0 {
                size = global.len();
                assert!(rewritten.is_empty());
            } else {
                assert_eq!(global.len(), size);
                // What `rewritten` leaves out is as it was.
                let mut expected = before;
                for range in rewritten {
                    expected[range.clone()].copy_from_slice(&global[range]);
                }
                assert!(expected == global);
            }
            assert!(listed(&psi, &global) == listed(&fresh, &alone), "edit {edit}");
        }
    });
}

/// The records a publics stream's hash names, bucket by bucket, and those
/// its address map does, whatever their offsets.
fn listed(psi: &[u8], global: &[u8]) -> [Vec<Vec<u8>>; 2] {
    let record = |offset: usize| {
        let len = usize::from(u16_at(global, offset).unwrap()) + 2;
        global[offset..offset + len].to_vec()
    };
    let hash = u32_at(psi, 0).unwrap() as usize;
    let count = u32_at(psi, 28 + 8).unwrap() as usize / 8;
    let mut hashed: Vec<_> = (0..count).map(|i| record(u32_at(psi, 28 + 16 + i * 8).unwrap() as usize - 1)).collect();
    // Records of one name follow their offsets, which differ.
    for same in hashed.chunk_by_mut(|a, b| a[14..] == b[14..]) {
        same.sort_unstable();
    }
    let mapped = psi[28 + hash..].as_chunks::<4>().0.iter().map(|b| record(u32::from_le_bytes(*b) as usize));
    let mut mapped: Vec<_> = mapped.collect();
    for same in mapped.chunk_by_mut(|a, b| a[8..] == b[8..]) {
        same.sort_unstable();
    }
    [hashed, mapped]
}
