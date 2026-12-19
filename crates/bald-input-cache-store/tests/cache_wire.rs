//! Carry real persisted bytes through the mmap loader, output restoration
//! and the ELF fast path. Each attempt starts a new link and maps anew.
#![cfg(target_os = "linux")]

use bald_cache_output_identity::{CacheOutputIdentity, OutputDigest};
use bald_env::CacheMode;
use bald_fast_relink_plan::{FastRelinkMiss as Miss, FastVerdict};
use bald_input_cache_format::{CacheEntryRecord, CacheHeader, Key, seal_notes};
use bald_input_cache_state::{
    CacheHandles, CacheRead, finish_recording, note_input, open_for_output, output_digests, output_restored,
};
use bald_input_cache_store::{gcpre, lookup, mergescan, persist_best_effort};
use bald_input_storage::LinkStorage;
use bald_test_support_par::par;
use std::fs;
use std::path::PathBuf;

const OUTPUT: &[u8] = b"complete output";

struct Link {
    cache: PathBuf,
    out: PathBuf,
    _dir: tempfile::TempDir,
}

impl Link {
    fn record() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        let cache = dir.path().join("cache");
        let input = dir.path().join("input.o");
        fs::write(&out, OUTPUT).unwrap();
        fs::write(&input, b"source").unwrap();
        let mode = CacheMode::Path(cache.clone());
        let storage = LinkStorage::new();
        let session = open_for_output(&storage, &mode, &out, 7, 8, 0, false).unwrap();
        let handles = CacheHandles::new(Some(&session));
        output_digests(handles.commit().read()).unwrap().require();
        let time = bald_input_generation_note::path_note(&input, &fs::metadata(&input).unwrap());
        note_input::<false>(handles.recorder(), input.to_str().unwrap(), b"source", time);
        let pending = finish_recording(handles.commit(), Vec::new()).unwrap();
        par(|p| persist_best_effort(p, pending, true));
        let link = Self { cache, out, _dir: dir };
        assert!(link.header().output.digest().is_some());
        assert_eq!(link.verdict(), (Ok(()), false));
        link
    }

    fn header(&self) -> CacheHeader {
        CacheHeader::decode(&fs::read(&self.cache).unwrap()).unwrap()
    }

    fn reopen<T>(&self, check: impl FnOnce(CacheRead<'_>) -> T) -> T {
        let storage = LinkStorage::new();
        let mode = CacheMode::Path(self.cache.clone());
        let session = open_for_output(&storage, &mode, &self.out, 7, 8, 0, false).unwrap();
        check(CacheHandles::new(Some(&session)).commit().read())
    }

    fn verdict(&self) -> (Result<(), Miss>, bool) {
        self.reopen(|read| {
            let result = match par(|p| bald_fast_relink_cache::fast_relink(p, read, &Vec::new)) {
                FastVerdict::Full(miss) => Err(miss),
                FastVerdict::Null(_) => Ok(()),
                FastVerdict::Patch(_) => panic!("unchanged input requested a patch"),
            };
            (result, output_restored(read, &self.out))
        })
    }

    // Build the stamp independently of the Linux writer. Its inode
    // and ctime belong to the retained copy.
    fn keep(&self, contents: &[u8]) -> PathBuf {
        let kept = self.cache.with_extension("output");
        fs::write(&kept, contents).unwrap();
        let mtime = fs::metadata(&self.out).unwrap().modified().unwrap();
        fs::File::open(&kept).unwrap().set_modified(mtime).unwrap();
        let stat = bald_output_stat::stat_output(&kept).unwrap();
        let id = stat.identity;
        let stamp = kept.with_extension("output.stamp");
        let words = [id.size, id.mtime_ns, id.inode, id.device, stat.change_ns];
        fs::write(&stamp, words.map(u64::to_le_bytes).as_flattened()).unwrap();
        fs::remove_file(&self.out).unwrap();
        stamp
    }
}

fn each_flip(bytes: &mut [u8], range: std::ops::Range<usize>, mut check: impl FnMut(&[u8], usize)) {
    for at in range {
        for bit in 0..8 {
            bytes[at] ^= 1 << bit;
            check(bytes, at);
            bytes[at] ^= 1 << bit;
        }
    }
}

#[test]
fn restoration_requires_the_whole_stamp_and_a_matching_seal() {
    let link = Link::record();
    let stamp = link.keep(OUTPUT);
    let mut bytes = fs::read(&stamp).unwrap();
    for len in 0..40 {
        fs::write(&stamp, &bytes[..len]).unwrap();
        assert_eq!(link.verdict(), (Err(Miss::OutputChanged), false));
        assert!(!link.out.exists());
    }
    each_flip(&mut bytes, 0..40, |bad, _at| {
        fs::write(&stamp, bad).unwrap();
        assert_eq!(link.verdict(), (Err(Miss::OutputChanged), false), "stamp byte {_at}");
        assert!(!link.out.exists());
    });
    fs::write(&stamp, bytes).unwrap();
    assert_eq!(link.verdict(), (Ok(()), true));
    assert_eq!(fs::read(&link.out).unwrap(), OUTPUT);
}

#[test]
fn output_identity_patches_cannot_reauthorize_stale_copies() {
    let link = Link::record();
    let header = link.header();
    let mut bytes = fs::read(&link.cache).unwrap();
    let mut update = |identity| {
        let patch = CacheHeader::output_identity_patch(identity);
        bytes[patch.offset()..patch.offset() + patch.bytes().len()].copy_from_slice(patch.bytes());
        assert_eq!(CacheHeader::decode(&bytes), Some(CacheHeader { output: identity, ..header }));
        fs::write(&link.cache, &bytes).unwrap();
    };
    let id = header.output.identity();
    let coarse = CacheOutputIdentity::new(id, 0);
    let seal = header.output.digest();
    let original = fs::File::open(&link.out).unwrap();
    link.keep(OUTPUT);
    for identity in [
        header.output.disowned(),
        CacheOutputIdentity::new(bald_input_name::MetadataIdentity { mtime_ns: id.mtime_ns ^ 1, ..id }, 0)
            .with_digest(seal),
    ] {
        update(identity);
        assert_eq!(link.verdict(), (Err(Miss::OutputChanged), false));
        assert!(!link.out.exists());
    }
    // A preexisting file blocks restoration, even with a valid retained
    // copy and an exact content match on disk.
    update(header.output);
    fs::write(&link.out, OUTPUT).unwrap();
    assert_eq!(link.verdict(), (Err(Miss::OutputChanged), false));
    drop(original);
    fs::remove_file(&link.out).unwrap();

    // With a coarse recorded clock, even an intact copy needs a seal.
    update(coarse);
    assert_eq!(link.verdict(), (Err(Miss::OutputChanged), true));
    link.keep(OUTPUT);
    update(coarse.with_digest(seal));
    assert_eq!(link.verdict(), (Ok(()), true));
    // Same length, mtime and a valid stamp for unrelated bytes. The
    // manifest-only seal still applies on a fine clock.
    link.keep(b"obsolete output");
    update(CacheOutputIdentity::new(id, 1).with_digest(seal));
    assert_eq!(link.verdict(), (Err(Miss::OutputChanged), true));
    assert_eq!(fs::read(&link.out).unwrap(), b"obsolete output");
}

#[test]
fn headers_and_notes_reject_damage_before_restoring() {
    let mut link = Link::record();
    let header = link.header();
    let mut bytes = fs::read(&link.cache).unwrap();
    link.keep(OUTPUT);
    for end in 0..bytes.len() {
        assert!(CacheHeader::decode(&bytes[..end]).is_none());
    }
    // Every immutable header byte, its checksum and the complemented
    // revision field. Mutable command keys are withdrawn separately.
    for range in [0..32, 60..102, 103..112, 216..248] {
        each_flip(&mut bytes, range, |bad, _at| {
            assert!(CacheHeader::decode(bad).is_none(), "header byte {_at}");
        });
    }
    for range in [40..44, header.notes_offset..header.notes_offset + header.notes_len] {
        each_flip(&mut bytes, range, |bad, _at| {
            fs::write(&link.cache, bad).unwrap();
            assert_eq!(link.verdict(), (Err(Miss::ManifestMissing), false), "note byte {_at}");
        });
    }
    let mut damaged = bytes.clone();
    damaged[header.notes_offset..header.notes_offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    seal_notes(&mut damaged).unwrap();
    fs::write(&link.cache, damaged).unwrap();
    assert_eq!(link.verdict(), (Err(Miss::ManifestRejected), false));

    let mut withdrawn = bytes.clone();
    for patch in [CacheHeader::withdraw_rename_patch(), CacheHeader::withdraw_strict_patch()] {
        withdrawn[patch.offset()..patch.offset() + 8].copy_from_slice(patch.bytes());
    }
    fs::write(&link.cache, withdrawn).unwrap();
    assert_eq!(link.verdict(), (Err(Miss::NullVetoed), false));
    let elsewhere = link.cache.with_extension("copy");
    fs::write(&elsewhere, &bytes).unwrap();
    let original = std::mem::replace(&mut link.cache, elsewhere);
    assert_eq!(link.verdict(), (Err(Miss::CommandChanged), false));
    link.cache = original;
    fs::write(&link.cache, bytes).unwrap();
    assert_eq!(link.verdict(), (Ok(()), true));
}

#[test]
fn header_and_installed_keys_round_trip() {
    let link = Link::record();
    let storage = LinkStorage::new();
    let words = std::array::from_fn(|i| u64::MAX - i as u64);
    assert!(storage.name_hash().install(&words));
    let base = link.header();
    let mut bytes = fs::read(&link.cache).unwrap();
    for flags in 0..64 {
        for digest in [None, Some(OutputDigest::new(None, [42; 20])), Some(OutputDigest::new(Some(9), [87; 20]))] {
            let header = CacheHeader {
                args_hash: if flags & 1 == 0 { 0 } else { u64::MAX },
                rename_args_hash: if flags & 2 == 0 { 0 } else { base.rename_args_hash },
                incremental: flags & 4 != 0,
                recent_relink: flags & 8 != 0,
                size_relocations: flags & 16 != 0,
                elf_state: std::num::NonZeroU128::new(if flags & 32 == 0 { 0 } else { u128::MAX }),
                output: base.output.with_digest(digest),
                ..base
            };
            header.encode_into(storage.name_hash().keys(), &mut bytes);
            assert_eq!(CacheHeader::decode(&bytes), Some(header));
            assert_eq!(CacheHeader::decode_name_hash_keys(&bytes), Some(words));
        }
    }
    fs::write(&link.cache, bytes).unwrap();
    let other = LinkStorage::new();
    assert!(other.name_hash().install(&[0; bald_input_name::NH_KEY_WORDS]));
    assert!(bald_input_cache_format::load(&other, &link.cache).is_none());
    assert!(bald_input_cache_format::load(&storage, &link.cache).is_some());
}

#[test]
fn loaded_entries_keep_table_and_patch_validation_separate() {
    let link = Link::record();
    let start = CacheHeader::data_offset(1).unwrap();
    let header = CacheHeader { entry_count: 1, notes_offset: 0, notes_len: 0, ..link.header() };
    let mut bytes = vec![0; start + 88];
    let storage = LinkStorage::new();
    header.encode_into(storage.name_hash().keys(), &mut bytes);
    let row = CacheEntryRecord {
        path_offset: start,
        path_len: 3,
        size: 7,
        mtime_ns: 11,
        stamp: 13,
        symbol_count: 2,
        first_global: 1,
        string_table_len: 5,
        symbol_table_hash: 17,
        metadata_offset: start + 8,
        metadata_count: 1,
        signature_offset: start + 32,
        signature_count: 1,
        section_lengths_offset: start + 56,
        section_lengths_count: 2,
        gc_precompute_offset: start + 64,
        gc_precompute_len: 8,
        merge_scan_offset: start + 72,
        merge_scan_len: 8,
        patch_offset: start + 80,
        patch_len: 8,
    };
    let off = row.encode_at(&mut bytes, 0).unwrap();
    bytes[start..start + 3].copy_from_slice(b"x.o");
    bytes[start + 8..start + 12].copy_from_slice(&1u32.to_le_bytes());
    bytes[start + 32..start + 36].copy_from_slice(&2u32.to_le_bytes());
    bytes[start + 56..start + 60].copy_from_slice(&4u32.to_le_bytes());
    bytes[start + 64..].copy_from_slice(b"GC tablemerges  patch   ");
    CacheEntryRecord::seal_at(&mut bytes, 0, None).unwrap();

    let key = Key { path: "x.o", racy: false, mtime_ns: 11, stamp: 13 };
    let inspect = |data: &[u8]| {
        fs::write(&link.cache, data).unwrap();
        link.reopen(|read| {
            let entry = read.loaded()?.index.get("x.o")?;
            assert!(gcpre(read, "x.o").is_none() && mergescan(read, "x.o").is_none());
            let tables = lookup(read, key, 7, &[0, 1], 1, (5, |n| *n), 17);
            if let Some(tables) = tables {
                assert_eq!(tables.globals[0].len, 1);
                assert_eq!(tables.comdat_signatures[0].len, 2);
                assert_eq!(tables.section_name_lengths[0].get(), Some(3));
                assert_eq!(gcpre(read, "x.o").unwrap(), b"GC table");
                assert_eq!(mergescan(read, "x.o").unwrap(), b"merges  ");
            } else {
                assert!(gcpre(read, "x.o").is_none() && mergescan(read, "x.o").is_none());
            }
            Some((tables.is_some(), entry.patch_intact()))
        })
    };
    assert_eq!(inspect(&bytes), Some((true, true)));
    // Mutable time fields bypass the descriptor seal but have to match
    // the caller. The patch checksum protects only the patch blob.
    for range in [off..start, start..start + 3, start + 8..start + 88] {
        each_flip(&mut bytes, range, |bad, at| {
            let expected = if (off + 84..off + 88).contains(&at) || at >= start + 80 {
                Some((true, false))
            } else if (off + 12..off + 16).contains(&at) || (off + 24..off + 32).contains(&at) || at >= start + 8 {
                Some((false, true))
            } else {
                None
            };
            assert_eq!(inspect(bad), expected, "cache byte {at}");
        });
    }
    // Independently reseal a descriptor whose region is in bounds but
    // misaligned. A valid checksum cannot make this an aligned mmap view.
    CacheEntryRecord { gc_precompute_offset: start + 65, ..row }.encode_at(&mut bytes, 0).unwrap();
    CacheEntryRecord::seal_at(&mut bytes, 0, None).unwrap();
    fs::write(&link.cache, bytes).unwrap();
    link.reopen(|read| assert!(read.loaded().is_none()));
}
