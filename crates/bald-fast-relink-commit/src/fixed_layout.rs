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
            size_field_off: note.size_field_offset,
            mtime_field_off: note.mtime_field_offset,
            chash_field_off: note.content_hash_field_offset,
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

include!("../tests/fixed_layout/sequence.rs");
