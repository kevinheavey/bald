//! A one-input cache in the production wire format, with reproducible
//! generation and file times so the whole cache can serve as an oracle.
use super::object;
use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan};
use bald_input_cache_format::{CacheEntryRecord, CacheHeader, seal_notes};
use bald_input_cache_notes::{CacheNoteRecord, cache_notes_encoded_len, encode_cache_notes};
use bald_input_cache_types::SectionCopyRecord;
use bald_input_fingerprint::{fingerprint_for_cache, probe_hash};
use bald_input_name::{NameHashContext, NoteTime};
use bald_input_types::SectionId;

pub(super) const NAME: &str = "edit.o";

pub(super) fn time(data: &[u8]) -> NoteTime {
    NoteTime { mtime_ns: 100 + u64::from(data[object::TEXT + 1]), stamp: 33 + u32::from(data[object::DATA + 8]) }
}

pub(super) fn recorded(data: &[u8], incremental: bool, names: &NameHashContext) -> Vec<u8> {
    let fingerprint = fingerprint_for_cache(data, incremental, &|i| matches!(i, 1 | 2), &[]).unwrap();
    let jobs = [
        SectionCopyRecord::new(SectionId::from_usize_unchecked(1), object::TEXT as u64, 11),
        SectionCopyRecord::new(SectionId::from_usize_unchecked(2), object::DATA as u64, 32),
    ];
    let encoding = PatchBlobPlan::new(PatchBlobInputs {
        fingerprint: &fingerprint,
        jobs: &jobs,
        deletions: &[],
        symtab_slots: &[],
        dynsym_slots: &[],
        fde_slots: &[],
        incremental,
        data,
        has_dynsym: false,
        symtab_off: 0,
        dynsym_off: 0,
        opaque: false,
    })
    .unwrap();
    let path_offset = CacheHeader::data_offset(1).unwrap();
    let notes_offset = (path_offset + NAME.len()).next_multiple_of(8);
    let empty = std::iter::empty::<&str>;
    let notes_len = cache_notes_encoded_len([NAME].into_iter(), empty(), [NAME].into_iter()).unwrap();
    let patch_offset = notes_offset + notes_len;
    let mut cache = vec![0; patch_offset + encoding.encoded_len()];
    CacheHeader {
        generation: bald_input_cache_format::Generation([19; 16]),
        code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
        elf_state: None,
        entry_count: 1,
        args_hash: 1,
        rename_args_hash: 2,
        strict_churn: Default::default(),
        output: CacheOutputIdentity::default(),
        notes_offset,
        notes_len,
        build_id_offset: 0,
        build_id_len: 0,
        build_id_kind: 0,
        incremental,
        recent_relink: false,
        size_relocations: false,
    }
    .encode_into(names.keys(), &mut cache);
    let time = time(data);
    let size = data.len() as u64;
    cache[path_offset..path_offset + NAME.len()].copy_from_slice(NAME.as_bytes());
    let note = CacheNoteRecord { path: NAME, size, time, content_hash: probe_hash(data) };
    encode_cache_notes([note].into_iter(), empty(), [NAME].into_iter(), &mut cache[notes_offset..patch_offset])
        .unwrap();
    encoding.encode_into(&mut cache[patch_offset..]).unwrap();
    CacheEntryRecord {
        path_offset,
        path_len: NAME.len(),
        size,
        mtime_ns: time.mtime_ns,
        stamp: time.stamp,
        patch_offset,
        patch_len: encoding.encoded_len(),
        ..Default::default()
    }
    .encode_at(&mut cache, 0)
    .unwrap();
    CacheEntryRecord::seal_at(&mut cache, 0, None).unwrap();
    seal_notes(&mut cache).unwrap();
    cache
}
