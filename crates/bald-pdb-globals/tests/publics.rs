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
    let replaced = bald_test_support_par::par(|par| {
        replace_publics(par, &original, &mut global, &changed, Some(&|name: &[u8]| name == b"public_9"), &mut false)
    })
    .unwrap();
    // Both the replaced and the retired public straddle run boundaries.
    // The address map and hash must use offsets in the combined stream.
    let a = entries[5].1 as usize + 1;
    let b = entries[9].1 as usize + 16;
    let ranges = [(0, a), (a, b - a), (b, end as usize - b)];
    let runs = Runs::new(&global[..end as usize], &ranges).unwrap();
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
            )
        })
        .unwrap();
        assert_eq!(tail, global[end as usize..]);
        assert_eq!(patched, replaced);
    }
    entries.retain(|(name, _)| name != "public_5" && name != "public_9");
    entries.push(("public_5".into(), end));
    let fresh = end + named_record_size(b"public_5") as u32;
    entries.push(("fresh".into(), fresh));
    assert_eq!(replaced, publics_stream(&entries, &global));
}
