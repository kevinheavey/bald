//! One fixed-layout transition, starting from an image and section cache
//! produced independently for the previous input. The same postcondition is
//! the precondition for the next edit.
mod object;
use self::object::Edit;
use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan};
use bald_input_cache_patch::{CachedPatch, PatchCandidate, PatchPlan, build_patch_file};
use bald_input_cache_types::SectionCopyRecord;
use bald_input_fingerprint::{fingerprint_for_cache, probe_hash};
use bald_input_types::SectionId;
use bald_output_patch_validate::{ValidatedPatchOperation, validate_patch_plan};
use bald_output_patch_windows::copy_window;

const BLOB: usize = 256;
const SIZE: usize = 0;
const HASH: usize = 8;
const ENTRY_TIME: usize = 64;

fn checksum_field() -> std::ops::Range<usize> {
    let at = bald_input_cache_format::CacheEntryRecord::patch_check_field_offset(ENTRY_TIME);
    at..at + 4
}

fn recorded(data: &[u8]) -> Vec<u8> {
    let fingerprint = fingerprint_for_cache(data, true, &|i| matches!(i, 1 | 2), &[]).unwrap();
    let jobs = [
        SectionCopyRecord::new(SectionId::from_usize_unchecked(1), 4, 6),
        SectionCopyRecord::new(SectionId::from_usize_unchecked(2), 16, 16),
    ];
    let encoding = PatchBlobPlan::new(PatchBlobInputs {
        fingerprint: &fingerprint,
        jobs: &jobs,
        deletions: &[],
        symtab_slots: &[],
        dynsym_slots: &[],
        fde_slots: &[],
        incremental: true,
        data,
        has_dynsym: false,
        symtab_off: 0,
        dynsym_off: 0,
    })
    .unwrap();
    let mut cache = vec![0; BLOB + encoding.encoded_len()];
    encoding.encode_into(&mut cache[BLOB..]).unwrap();
    let check = bald_input_cache_check::blob_check(&cache[BLOB..]);
    cache[checksum_field()].copy_from_slice(&check.to_le_bytes());
    cache[SIZE..SIZE + 8].copy_from_slice(&(data.len() as u64).to_le_bytes());
    cache[HASH..HASH + 8].copy_from_slice(&probe_hash(data).to_le_bytes());
    cache
}

fn apply(cache: &mut [u8], image: &mut [u8], data: Vec<u8>) -> bool {
    let hash = probe_hash(&data);
    let cached =
        CachedPatch { patch: &cache[BLOB..], patch_file_off: BLOB, entry_mtime_off: ENTRY_TIME, incremental: true };
    let candidate = PatchCandidate {
        cache_path: "edit.o",
        path: "edit.o",
        renamed: false,
        size: data.len() as u64,
        mtime_ns: 0,
        chash: u64::from_le_bytes(cache[HASH..HASH + 8].try_into().unwrap()),
        size_field_off: SIZE,
        mtime_field_off: 24,
        chash_field_off: HASH,
        path_field_off: 0,
    };
    let Some(mut file) = build_patch_file(Some(cached), &candidate, data.into(), hash, None, image) else {
        return false;
    };
    let previous_check = u32::from_le_bytes(cache[checksum_field()].try_into().unwrap());
    file.new_patch_check =
        bald_elf_archive_patch::updated_patch_check(&file, &cache[BLOB..], BLOB, previous_check).unwrap();
    let plan = PatchPlan {
        lld: false,
        metadata: None,
        originals: vec![],
        repairs: vec![],
        code_rewrites: vec![],
        files: vec![file],
        build_id: None,
    };
    let Ok(validated) = validate_patch_plan(image, &plan) else { return false };
    for op in validated.into_parts().0 {
        let ValidatedPatchOperation::Window(patch) = op else { panic!("unexpected operation on a fixed slot") };
        copy_window(&mut image[patch.output().as_range()], &patch);
    }
    assert!(super::write_patch_fields(&plan, &mut |offset, bytes| {
        cache[offset..offset + bytes.len()].copy_from_slice(bytes);
        true
    }));
    true
}

fn transition(old: Edit, new: Edit) {
    let mut image = old.image();
    let mut cache = recorded(&old.object());
    let object = new.object();
    let accepted = apply(&mut cache, &mut image, object);
    assert_eq!(accepted, old.symbol == new.symbol && old.addend == new.addend);
    let expected = if accepted { new } else { old };
    assert_eq!(image, expected.image());
    assert_eq!(cache, recorded(&expected.object()));
}

#[test]
fn every_transition_in_the_edit_sequence_preserves_the_next_starting_state() {
    let edits: Vec<_> =
        (0..16).map(|i| Edit { code: i & 1, data: (i >> 1) & 1, symbol: i & 4 != 0, addend: i & 8 != 0 }).collect();
    for &old in &edits {
        for &new in &edits {
            transition(old, new);
        }
    }
}
