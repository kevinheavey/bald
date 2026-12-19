//! One fixed-layout transition, starting from an independently recorded cache
//! and relocated image. Its postcondition supplies the next edit's precondition.
mod cache;
mod object;

use self::object::Edit;
use bald_input_cache_notes::DecodedCacheNotes;
use bald_input_cache_patch::{PatchCandidate, PatchPlan};
use bald_input_fingerprint::probe_hash;
use bald_input_name::NameHashContext;
use bald_input_storage::LinkStorage;
use bald_output_io::{OutputMode, OutputTransaction};
use std::path::Path;

fn apply(par: &bald_par::Par, cache_path: &Path, path: &Path, data: Vec<u8>) -> bool {
    let image = std::fs::read(path).unwrap();
    let hash = probe_hash(&data);
    let time = cache::time(&data);
    let file = {
        let storage = LinkStorage::new();
        let loaded = bald_input_cache_format::load(&storage, cache_path).unwrap();
        let note = DecodedCacheNotes::decode(loaded.notes, loaded.notes_off).unwrap().cursor.next_note().unwrap();
        let candidate = PatchCandidate {
            cache_path: note.path,
            path: note.path,
            renamed: false,
            size: note.size,
            mtime_ns: note.mtime_ns,
            chash: note.content_hash,
            fields: (&note).try_into().unwrap(),
            path_field_off: note.path_field_offset,
        };
        let Some(file) = bald_test_support_par::par(|par| {
            bald_elf_archive_patch::build(par, &loaded, &image, &candidate, data.into(), hash, Some(time))
        }) else {
            return false;
        };
        file
    };
    let plan = PatchPlan {
        lld: false,
        metadata: None,
        originals: vec![],
        repairs: vec![],
        code_rewrites: vec![],
        files: vec![file],
        build_id: None,
    };
    let tx = OutputTransaction::default();
    if bald_output_patch::patch_output_mode(par, path, &plan, &tx, OutputMode::Regular).is_err() {
        return false;
    }
    bald_test_support_par::par(|par| tx.commit(par)).unwrap();
    let cache_file = std::fs::OpenOptions::new().read(true).write(true).open(cache_path).unwrap();
    assert!(super::write_patch_fields(&plan, &mut |offset, bytes| super::write_exact_at(&cache_file, bytes, offset)));
    assert!(super::reseal_notes(&cache_file));
    true
}

fn transition(old: Edit, new: Edit, incremental: bool, dir: &Path, names: &NameHashContext) {
    let path = dir.join("image");
    let cache_path = dir.join("cache");
    std::fs::write(&path, old.image()).unwrap();
    std::fs::write(&cache_path, cache::recorded(&old.object(), incremental, names)).unwrap();
    let accepted = bald_test_support_par::par(|par| apply(par, &cache_path, &path, new.object()));
    assert_eq!(accepted, old.symbol == new.symbol && old.addend == new.addend, "{old:?} -> {new:?}");
    let expected = if accepted { new } else { old };
    assert_eq!(std::fs::read(path).unwrap(), expected.image());
    assert!(
        std::fs::read(cache_path).unwrap() == cache::recorded(&expected.object(), incremental, names),
        "cache differs for {old:?} -> {new:?}, incremental={incremental}"
    );
}

#[test]
fn every_transition_in_the_edit_sequence_preserves_the_next_starting_state() {
    let edits: Vec<_> =
        (0..16).map(|i| Edit { code: i & 1, data: (i >> 1) & 1, symbol: i & 4 != 0, addend: i & 8 != 0 }).collect();
    let dir = tempfile::tempdir().unwrap();
    let names = NameHashContext::default();
    for &old in &edits {
        for &new in &edits {
            for incremental in [true, false] {
                transition(old, new, incremental, dir.path(), &names);
            }
        }
    }
}

// Keep the on-disk image and cache from the first commit. In particular,
// a failed second edit must leave that pair usable for another attempt.
#[test]
fn second_edit_uses_the_published_image_and_cache() {
    let dir = tempfile::tempdir().unwrap();
    let names = NameHashContext::default();
    let path = dir.path().join("image");
    let cache_path = dir.path().join("cache");
    for incremental in [true, false] {
        let old = Edit { code: 0, data: 0, symbol: false, addend: false };
        std::fs::write(&path, old.image()).unwrap();
        std::fs::write(&cache_path, cache::recorded(&old.object(), incremental, &names)).unwrap();
        let first = Edit { code: 1, data: 1, ..old };
        for (next, expected, accepted) in [
            (first, first, true),
            (Edit { symbol: true, ..old }, first, false),
            (Edit { addend: true, ..old }, first, false),
            (old, old, true),
        ] {
            assert_eq!(bald_test_support_par::par(|par| apply(par, &cache_path, &path, next.object())), accepted);
            assert_eq!(std::fs::read(&path).unwrap(), expected.image());
            assert!(std::fs::read(&cache_path).unwrap() == cache::recorded(&expected.object(), incremental, &names));
        }
    }
}

// A reverse-order commit must still reproduce the encoder's bytes for
// both records, even with different path lengths and archive sizes.
#[test]
fn thin_archive_patches_commit_their_own_note_fields() {
    use bald_cache_output_identity::CacheOutputIdentity;
    use bald_input_cache_format::{CacheEntryRecord, CacheHeader, seal_notes};
    use bald_input_cache_notes::{CacheNoteRecord, cache_notes_encoded_len, encode_cache_notes};
    use bald_input_name::NoteTime;

    let storage = LinkStorage::new();
    let paths = ["lib.a", "other/long-name.a"];
    let archive = |i: usize, edit: u32| {
        let header = format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}\x60\n", "m.o/", edit, 0, 0, "644", 8);
        format!("!<thin>\n{}", header.repeat(i + 1)).into_bytes()
    };
    let time =
        |i: usize, edit: u32| NoteTime { mtime_ns: 31 + i as u64 + u64::from(edit), stamp: 40 + i as u32 + edit };
    let recorded = |edit| {
        let empty = std::iter::empty::<&str>;
        let mut path_offset = CacheHeader::data_offset(paths.len()).unwrap();
        let notes_offset = (path_offset + paths.iter().map(|p| p.len()).sum::<usize>()).next_multiple_of(8);
        let notes_len = cache_notes_encoded_len(paths.into_iter(), empty(), empty()).unwrap();
        let mut patch_offset = notes_offset + notes_len;
        let mut bytes = vec![0; patch_offset];
        let mut notes = Vec::new();
        for (i, path) in paths.into_iter().enumerate() {
            let data = archive(i, edit);
            let patch = bald_elf_archive_patch::archive_blob(path, &data, |_| false).unwrap();
            let size = data.len() as u64;
            let time = time(i, edit);
            notes.push(CacheNoteRecord { path, size, time, content_hash: probe_hash(&data) });
            bytes[path_offset..path_offset + path.len()].copy_from_slice(path.as_bytes());
            bytes.extend_from_slice(&patch);
            CacheEntryRecord {
                path_offset,
                path_len: path.len(),
                size,
                mtime_ns: time.mtime_ns,
                stamp: time.stamp,
                patch_offset,
                patch_len: patch.len(),
                ..Default::default()
            }
            .encode_at(&mut bytes, i)
            .unwrap();
            path_offset += path.len();
            patch_offset += patch.len();
        }
        CacheHeader {
            generation: bald_input_cache_format::Generation([19; 16]),
            code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
            elf_state: None,
            entry_count: paths.len(),
            args_hash: 1,
            rename_args_hash: 2,
            strict_churn: Default::default(),
            output: CacheOutputIdentity::default(),
            notes_offset,
            notes_len,
            build_id_offset: 0,
            build_id_len: 0,
            build_id_kind: 0,
            incremental: true,
            recent_relink: false,
            size_relocations: false,
        }
        .encode_into(storage.name_hash().keys(), &mut bytes);
        encode_cache_notes(notes.into_iter(), empty(), empty(), &mut bytes[notes_offset..notes_offset + notes_len])
            .unwrap();
        for i in 0..paths.len() {
            CacheEntryRecord::seal_at(&mut bytes, i, None).unwrap();
        }
        seal_notes(&mut bytes).unwrap();
        bytes
    };

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("cache");
    let mut bytes = recorded(0);
    std::fs::write(&path, &bytes).unwrap();
    let loaded = bald_input_cache_format::load(&storage, &path).unwrap();
    let mut cursor = DecodedCacheNotes::decode(loaded.notes, loaded.notes_off).unwrap().cursor;
    let mut files = Vec::new();
    for i in 0..paths.len() {
        let note = cursor.next_note().unwrap();
        let candidate = PatchCandidate {
            cache_path: note.path,
            path: note.path,
            renamed: false,
            size: note.size,
            mtime_ns: note.mtime_ns,
            chash: note.content_hash,
            fields: (&note).try_into().unwrap(),
            path_field_off: note.path_field_offset,
        };
        let data = archive(i, 3);
        let hash = probe_hash(&data);
        let file = bald_test_support_par::par(|par| {
            bald_elf_archive_patch::build(par, &loaded, &[], &candidate, data.into(), hash, Some(time(i, 3)))
        })
        .unwrap();
        assert_eq!(file.note.size(), note.size_field_offset);
        assert_eq!(file.note.mtime(), note.mtime_field_offset);
        assert_eq!(file.note.hash(), note.content_hash_field_offset);
        files.push(file);
    }
    files.reverse();
    let plan = PatchPlan {
        lld: false,
        metadata: None,
        originals: vec![],
        repairs: vec![],
        code_rewrites: vec![],
        files,
        build_id: None,
    };
    assert!(super::write_patch_fields(&plan, &mut |at, value| {
        bytes[at..at + value.len()].copy_from_slice(value);
        true
    }));
    seal_notes(&mut bytes).unwrap();
    assert_eq!(bytes, recorded(3));
}
