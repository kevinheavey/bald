//! Procedure references found through the globals hash.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::u32_at;
use bald_pdb_globals::globals::{
    GlobalsHash, patch_procedure_references, replace_global_references, replace_procedures, unchanged_procedures,
};
use bald_pdb_index::index::{
    Entry, MAX_RECORD_NAME, ProcedurePatches, hash_stream, named_record_size, procedure_patches, record_name,
};
use bald_pdb_index::records::Runs;

fn procref(name: &str, module: u16) -> Vec<u8> {
    let size = named_record_size(name.as_bytes());
    let mut record = vec![0; size];
    Le::put_at(&mut record, 0, (size - 2) as u16);
    Le::put_at::<u16>(&mut record, 2, 0x1125u16);
    Le::put_at::<u16>(&mut record, 12, module);
    record[14..14 + name.len()].copy_from_slice(name.as_bytes());
    record
}

#[test]
fn retaining_procedures_requires_unique_matching_offsets() {
    let mut record = procref("kept", 1);
    Le::put_at::<u32>(&mut record, 8, 7);
    let file = [record.clone(), record.clone()].concat();
    let runs = Runs::new(&file, &[(0, 1), (1, record.len() + 10), (record.len() + 11, record.len() - 11)]).unwrap();
    bald_test_support_par::par(|par| {
        for count in 0..=2 {
            let entries: Vec<_> =
                (0..count).map(|i| Entry { name: b"kept", offset: (i * record.len()) as u32 }).collect();
            let mut hash = GlobalsHash::parse(&hash_stream(par, &entries).unwrap()).unwrap();
            for trusted in [false, true] {
                hash.trust_ascii(trusted);
                for (module, old, new) in [(0, 7, 7), (0, 7, 8), (0, 8, 8), (1, 7, 7)] {
                    let mut patches = ProcedurePatches::default();
                    patches.insert(old, (new, b"kept", 0x1110));
                    assert_eq!(
                        unchanged_procedures(par, &runs, &[(module, patches)], &hash),
                        count == 1 && module == 0 && old == 7 && new == 7
                    );
                }
            }
        }
    });
}

/// A module stream of one procedure named `name`, behind a record no
/// global names when `moved`, which moves the procedure.
fn module(name: &[u8], moved: bool) -> Vec<u8> {
    let record = |kind: u16, prefix: usize, name: &[u8]| {
        let size = (4 + prefix + name.len() + usize::from(!name.is_empty())).next_multiple_of(4);
        let mut record = vec![0; size];
        Le::put_at(&mut record, 0, (size - 2) as u16);
        Le::put_at::<u16>(&mut record, 2, kind);
        record[4 + prefix..4 + prefix + name.len()].copy_from_slice(name);
        record
    };
    let filler = if moved { record(0x1101, 4, b"object") } else { Vec::new() };
    [4u32.to_le_bytes().as_slice(), &filler, &record(0x1110, 35, name), &record(0x0006, 0, b"")].concat()
}

/// Procedure references are found by name in the hash, each module's
/// patched or, when one does not match, left as it was.
#[test]
fn procedure_references_patch_by_name_or_stay() {
    let long = "p".repeat(MAX_RECORD_NAME + 100);
    let (old_a, new_a) = (module(long.as_bytes(), false), module(long.as_bytes(), true));
    let (old_b, new_b) = (module(b"b", false), module(b"b", true));
    let size = |s: &[u8]| s.len() as u32;
    let patches = [
        (0, procedure_patches(&old_a, size(&old_a), &new_a, size(&new_a)).unwrap()),
        (1, procedure_patches(&old_b, size(&old_b), &new_b, size(&new_b)).unwrap()),
    ];
    // S_PROCREF holds a long name cut short; module 1's reference names
    // another procedure, so module 1 stays as it was.
    let cut = String::from_utf8(record_name(long.as_bytes()).to_vec()).unwrap();
    let (first, second) = (procref(&cut, 1), procref("c", 2));
    let mut global = [first.as_slice(), &second].concat();
    // Both reference their module's procedure at offset 4.
    Le::put_at::<u32>(&mut global, 8, 4);
    Le::put_at::<u32>(&mut global, first.len() + 8, 4);
    let entries = [Entry { name: long.as_bytes(), offset: 0 }, Entry { name: b"c", offset: first.len() as u32 }];
    let hash = GlobalsHash::parse(&bald_test_support_par::par(|par| hash_stream(par, &entries)).unwrap()).unwrap();
    assert_eq!(
        bald_test_support_par::par(|par| patch_procedure_references(par, &mut global, &patches, &hash)),
        [true, false]
    );
    let moved = 4 + module(b"", true).len() as u32 - module(b"", false).len() as u32;
    assert_eq!(u32_at(&global, 8).unwrap(), moved);
    assert_eq!(u32_at(&global, first.len() + 8).unwrap(), 4);
}

#[test]
fn procedure_sizes_can_grow_and_shrink_inside_identical_padded_buffers() {
    let (mut small, mut large) = (module(b"hook", false), module(b"hook", true));
    let (a, b) = (small.len() as u32, large.len() as u32);
    small.resize(128, 0xff);
    large.resize(128, 0xff);
    assert!(procedure_patches(&small, a, &large, b).is_ok());
    assert!(procedure_patches(&large, b, &small, a).is_ok());
    assert!(procedure_patches(&small, b, &large, a).is_err());
}

/// Another module's identical data record (an inline variable's
/// S_GDATA32) keeps its entry when a re-placed module drops its own.
#[test]
fn dropped_data_records_leave_other_modules_copies() {
    let mut gdata = vec![0u8; 16];
    Le::put_at(&mut gdata, 0, 14u16);
    Le::put_at::<u16>(&mut gdata, 2, 0x110du16);
    gdata[14..16].copy_from_slice(b"v\0");
    let global = [gdata.clone(), gdata.clone()].concat();
    let entries = [(b"v".as_slice(), 0u32), (b"v".as_slice(), 16)].map(|(name, offset)| Entry { name, offset });
    let mut hash = GlobalsHash::parse(&bald_test_support_par::par(|par| hash_stream(par, &entries)).unwrap()).unwrap();
    let old = [4u32.to_le_bytes().as_slice(), &gdata].concat();
    let new = 4u32.to_le_bytes().to_vec();
    let mut patched = global.clone();
    bald_test_support_par::par(|par| {
        replace_procedures(par, &old, old.len() as u32, &new, 4, 0, &mut patched, &mut hash, &mut Vec::new())
    })
    .unwrap();
    assert_eq!(patched, global);
    let kept = [Entry { name: b"v", offset: 16 }];
    assert_eq!(hash.encode().unwrap(), bald_test_support_par::par(|par| hash_stream(par, &kept)).unwrap());
}

/// A module whose procedures change again and again: references to those
/// it still has are written over the old ones, whatever their order.
#[test]
fn replaced_procedure_references_take_the_old_places() {
    let modules: Vec<Vec<u8>> = (0..6)
        .map(|edit| {
            let mut records = module(b"static", edit % 2 == 0);
            // One name each edit has alone, and one it has twice.
            for name in ["b".into(), "static".into(), format!("only_{edit}")] {
                records.extend_from_slice(&module(name.as_bytes(), edit % 3 == 0)[4..]);
            }
            records
        })
        .collect();
    let empty = bald_test_support_par::par(|par| hash_stream(par, &[])).unwrap();
    let (mut hash, mut global) = (GlobalsHash::parse(&empty).unwrap(), Vec::new());
    let none = 4u32.to_le_bytes();
    let mut old = none.to_vec();
    for (edit, new) in modules.iter().enumerate() {
        let mut fresh = Vec::new();
        bald_test_support_par::par(|par| {
            let sizes = (old.len() as u32, new.len() as u32);
            replace_procedures(par, &old, sizes.0, new, sizes.1, 3, &mut global, &mut hash, &mut Vec::new())?;
            let mut hash = GlobalsHash::parse(&empty)?;
            replace_procedures(par, &none, 4, new, sizes.1, 3, &mut fresh, &mut hash, &mut Vec::new())
        })
        .unwrap();
        // Only the edits' own names were added.
        let only = named_record_size(b"only_0");
        assert_eq!(global.len(), fresh.len() + edit * only);
        let records = |global: &[u8]| {
            let mut records = Vec::new();
            let mut at = 0;
            while at < global.len() {
                let end = at + 2 + usize::from(u16::from_le_bytes([global[at], global[at + 1]]));
                records.push(global[at..end].to_vec());
                at = end;
            }
            records.sort_unstable();
            records
        };
        let now = records(&global);
        assert!(records(&fresh).iter().all(|record| now.contains(record)), "edit {edit}");
        old.clone_from(new);
    }
}

/// Overloads share a name: each reference is still found by its kind,
/// module and offset, and each constant by its bytes, as by reading every
/// record; also when names differ only in case, records repeat, and some
/// are missing.
#[test]
fn records_sharing_a_name_are_found_as_by_a_full_scan() {
    let mut state = 1u32;
    let mut random = |below: u32| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) % below
    };
    let constant = |value: u16, name: &str| {
        let mut record =
            [&[0, 0, 7, 0x11, 0x74, 0, 0, 0], &value.min(0x7fff).to_le_bytes()[..], name.as_bytes()].concat();
        record.push(0);
        record.resize(record.len().next_multiple_of(4), 0);
        let size = record.len() as u16 - 2;
        Le::put_at(&mut record, 0, size);
        record
    };
    for (count, range) in [(20, 20), (200, 30), (400, 3000), (60_000, 0x7fff)] {
        for names in [&["name"][..], &["name", "Name", "other", "NAME"]] {
            let mut global = Vec::new();
            let mut offsets = Vec::new();
            for i in 0..count {
                let name = names[random(names.len() as u32) as usize];
                offsets.push((name, global.len() as u32));
                if i % 2 == 0 {
                    let mut record = procref(name, 1 + random(3) as u16);
                    Le::put_at::<u16>(&mut record, 2, if random(2) == 0 { 0x1125 } else { 0x1127 });
                    Le::put_at::<u32>(&mut record, 8, random(range) * 4);
                    global.extend(record);
                } else {
                    global.extend(constant(random(range) as u16, name));
                }
            }
            let entries: Vec<_> =
                offsets.iter().map(|&(name, offset)| Entry { name: name.as_bytes(), offset }).collect();
            let stream = bald_test_support_par::par(|par| hash_stream(par, &entries)).unwrap();
            let record = |offset: u32| {
                let at = offset as usize;
                &global[at..at + 2 + usize::from(u16::from_le_bytes([global[at], global[at + 1]]))]
            };

            // Where each reference is, and how often.
            let mut places = std::collections::HashMap::<_, (u32, u32)>::new();
            for &(name, offset) in offsets.iter().step_by(2) {
                let r = record(offset);
                places.entry((name, r[2], r[12], u32_at(r, 8).unwrap())).or_insert((offset, 0)).1 += 1;
            }
            let mut patches: Vec<_> = (0..3).map(|module| (module, ProcedurePatches::default())).collect();
            let mut wanted = vec![Vec::new(); 3];
            for (&(name, kind, module, old), &(offset, copies)) in &places {
                let module = usize::from(module) - 1;
                // The third module may ask for a repeated or a missing one.
                if (copies == 1 || module == 2) && !patches[module].1.contains_key(&old) {
                    let procedure = if kind == 0x27 { 0x110f } else { 0x1110 };
                    patches[module].1.insert(old, (old + 1, name.as_bytes(), procedure));
                    wanted[module].push((offset, old + 1, copies == 1));
                }
            }
            if count == 400 {
                patches[2].1.insert(1, (2, b"name", 0x1110));
                wanted[2].push((0, 0, false));
            }
            let good: Vec<bool> = wanted.iter().map(|wanted| wanted.iter().all(|w| w.2)).collect();
            let mut expected = global.clone();
            for &(offset, new, _) in wanted.iter().zip(&good).filter(|(_, good)| **good).flat_map(|(wanted, _)| wanted)
            {
                Le::put_at::<u32>(&mut expected, offset as usize + 8, new);
            }

            let mut first = std::collections::HashMap::new();
            for &(_, offset) in &offsets {
                first.entry(record(offset).to_vec()).or_insert(offset);
            }
            let records: Vec<Vec<u8>> =
                (0..count).map(|i| constant(random(range + 1) as u16, names[i % names.len()])).collect();
            let mut end = global.len() as u32;
            let mut list = (count as u32 * 4).to_le_bytes().to_vec();
            for record in &records {
                let offset = *first.entry(record.clone()).or_insert_with(|| {
                    end += record.len() as u32;
                    end - record.len() as u32
                });
                list.extend_from_slice(&offset.to_le_bytes());
            }
            for trusted in [true, false] {
                let mut hash = GlobalsHash::parse(&stream).unwrap();
                hash.trust_ascii(trusted);
                let mut patched = global.clone();
                let found =
                    bald_test_support_par::par(|par| patch_procedure_references(par, &mut patched, &patches, &hash));
                assert_eq!(found, good);
                assert!(patched == expected);
                let mut grown = global.clone();
                let replaced = bald_test_support_par::par(|par| {
                    replace_global_references(par, &records.concat(), &[], &mut grown, &mut hash, None)
                });
                assert!(replaced.unwrap() == list);
            }
        }
    }
}
