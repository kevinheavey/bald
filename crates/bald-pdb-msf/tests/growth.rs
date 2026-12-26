use bald_binary_read::endian::{ByteOrder, Le};
mod support;

use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_file::write::build_msf_with_block_size;
use std::collections::BTreeMap;
use support::word;

#[test]
fn growth_preserves_absent_empty_and_unchanged_streams_when_adding_gaps() {
    bald_test_support_par::par(|par| {
        for block in [512, 4096, 32768] {
            let initial = vec![vec![7; block + 19], vec![], vec![]];
            let mut file = build_msf_with_block_size(par, &initial, block).unwrap();
            let map = word(&file, 52) * block;
            let directory = word(&file, map) * block;
            // Stream 1 becomes absent, stream 2 remains present but empty. Neither
            // has pages, so replacing this size field preserves directory bounds.
            Le::put_at::<u32>(&mut file, directory + 8, u32::MAX);
            let reader = Reader::new(&file).unwrap();
            let updates = BTreeMap::from([(0, vec![3; block * 3 + 17]), (5, vec![9; block + 1])]);
            let (patch, length) = reader.grow_streams(par, &updates, None).unwrap().unwrap();
            // Preparing growth must leave the retained reader usable as it was.
            assert_eq!(reader.stream(par, 0).unwrap().unwrap(), initial[0]);
            assert!(reader.stream(par, 1).unwrap().is_none());
            assert_eq!(reader.stream(par, 2).unwrap(), Some(vec![]));
            let mut patched = file.clone();
            patched.resize(length, 0);
            for (at, bytes) in patch.writes {
                patched[at..at + bytes.len()].copy_from_slice(&bytes);
            }
            let grown = Reader::new(&patched).unwrap();
            grown.unaliased().unwrap();
            assert_eq!(grown.stream_count(), 6);
            assert_eq!(grown.stream(par, 0).unwrap().unwrap(), updates[&0]);
            assert!(grown.stream(par, 1).unwrap().is_none());
            for stream in [2, 3, 4] {
                assert_eq!(grown.stream(par, stream).unwrap(), Some(vec![]));
            }
            assert_eq!(grown.stream(par, 5).unwrap().unwrap(), updates[&5]);
            let invalid = BTreeMap::from([(0, vec![4; block * 4]), (1, vec![1; block])]);
            assert_eq!(
                reader.grow_streams(par, &invalid, None).err().unwrap().to_string(),
                "missing replacement stream"
            );
            assert_eq!(reader.stream(par, 0).unwrap().unwrap(), initial[0]);
        }
    })
}

#[test]
fn grown_streams_read_back_and_keep_the_others() {
    bald_test_support_par::par(|par| {
        let streams: Vec<Vec<u8>> = (0..6u8).map(|i| vec![i; 3000 + usize::from(i) * 700]).collect();
        let mut file = build_msf_with_block_size(par, &streams, 512).unwrap();
        for round in 0..3u8 {
            let reader = Reader::new(&file).unwrap();
            let mut updates = BTreeMap::new();
            // Grow one stream across many pages and an FPM interval, shrink another.
            updates.insert(2usize, vec![0x40 + round; 300_000 + usize::from(round) * 50_000]);
            updates.insert(4usize, vec![0x60 + round; 100]);
            let (patch, len) = reader.grow_streams(par, &updates, None).unwrap().unwrap();
            let mut next = file.clone();
            next.resize(len.max(next.len()), 0);
            for (at, bytes) in patch.writes {
                next[at..at + bytes.len()].copy_from_slice(&bytes);
            }
            next.truncate(len);
            let reader = Reader::new(&next).unwrap();
            for (i, stream) in streams.iter().enumerate().take(6) {
                let expected = updates.get(&i).unwrap_or(stream).clone();
                assert_eq!(reader.stream(par, i).unwrap().unwrap(), expected, "round {round} stream {i}");
            }
            file = next;
        }
    })
}

/// A grown file's header is written last, alone, so a write cut short
/// before it leaves the old header naming the old directory, intact.
#[test]
fn growth_switches_the_header_last() {
    bald_test_support_par::par(|par| {
        let streams: Vec<Vec<u8>> = (0..6u8).map(|i| vec![i; 3000]).collect();
        let file = build_msf_with_block_size(par, &streams, 512).unwrap();
        let reader = Reader::new(&file).unwrap();
        let updates = BTreeMap::from([(2usize, vec![9; 20_000])]);
        let (patch, len) = reader.grow_streams(par, &updates, None).unwrap().unwrap();
        let (last, rest) = patch.writes.split_last().unwrap();
        assert_eq!((last.0, last.1.len()), (0, 512));
        assert!(rest.iter().all(|(at, _)| *at >= 512));
        let mut cut = file.clone();
        cut.resize(len.max(cut.len()), 0);
        for (at, bytes) in rest {
            cut[*at..*at + bytes.len()].copy_from_slice(bytes);
        }
        cut.truncate(file.len());
        let reader = Reader::new(&cut).unwrap();
        for i in [0, 1, 3, 4, 5] {
            assert_eq!(reader.stream(par, i).unwrap().unwrap(), streams[i], "stream {i}");
        }
    })
}
