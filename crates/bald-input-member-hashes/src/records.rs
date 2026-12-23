//! What a full link read of each archive and member, for the next full
//! link to carry unchanged members' patch records
//! (`<cache>.member-records`).
//!
//! Scoped to the cache's generation alone, which null links and patches
//! keep: what they rewrite of a member's record changes the record's
//! checksum, which is kept here with it. An archive is noted by its file
//! identity, a member by its hash and its record's checksum.
use super::{take, word};
use bald_input_fingerprint::probe_hash;
use std::io::Write as _;
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDMREC";

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".member-records")
}

/// An archive's identity when it was read: size, mtime and stamp.
pub type Identity = (u64, u64, u32);

/// A link's records: each archive's identity and each member's hash and
/// record checksum, by their cache keys.
#[derive(Debug, Default, PartialEq)]
pub struct Records {
    pub archives: std::collections::HashMap<String, Identity>,
    pub members: std::collections::HashMap<String, (u64, u32)>,
}

fn encode(generation: &[u8; 16], archives: &[(&str, Identity)], members: &[(&str, u64, u32)]) -> Vec<u8> {
    let mut data = MAGIC.to_vec();
    data.extend_from_slice(generation);
    let key = |data: &mut Vec<u8>, key: &str| {
        data.extend_from_slice(&(key.len() as u64).to_le_bytes());
        data.extend_from_slice(key.as_bytes());
    };
    data.extend_from_slice(&(archives.len() as u64).to_le_bytes());
    for (path, (size, mtime, stamp)) in archives {
        key(&mut data, path);
        data.extend_from_slice(&size.to_le_bytes());
        data.extend_from_slice(&mtime.to_le_bytes());
        data.extend_from_slice(&u64::from(*stamp).to_le_bytes());
    }
    data.extend_from_slice(&(members.len() as u64).to_le_bytes());
    for (path, hash, check) in members {
        key(&mut data, path);
        data.extend_from_slice(&hash.to_le_bytes());
        data.extend_from_slice(&u64::from(*check).to_le_bytes());
    }
    data.extend_from_slice(&probe_hash(&data).to_le_bytes());
    data
}

fn decode(data: &[u8], generation: &[u8; 16]) -> Option<Records> {
    let (payload, check) = data.split_at(data.len().checked_sub(8)?);
    if probe_hash(payload).to_le_bytes() != check {
        return None;
    }
    let mut rest = payload.strip_prefix(MAGIC)?.strip_prefix(generation)?;
    let key = |rest: &mut &[u8]| -> Option<String> {
        let length = usize::try_from(word(rest)?).ok()?;
        String::from_utf8(take(rest, length)?.to_vec()).ok()
    };
    let mut records = Records::default();
    for _ in 0..word(&mut rest)? {
        let path = key(&mut rest)?;
        let identity = (word(&mut rest)?, word(&mut rest)?, u32::try_from(word(&mut rest)?).ok()?);
        records.archives.insert(path, identity);
    }
    for _ in 0..word(&mut rest)? {
        let path = key(&mut rest)?;
        let (hash, check) = (word(&mut rest)?, u32::try_from(word(&mut rest)?).ok()?);
        records.members.insert(path, (hash, check));
    }
    rest.is_empty().then_some(records)
}

/// Record what a full link of `generation` read: the identities of the
/// archives of `notes` that were settled when read (another identity later
/// is another archive), and `members`' hashes and record checksums. Best
/// effort: a file that is not written is not read.
pub fn save(cache: &Path, generation: &[u8; 16], notes: &[bald_input_note::Note<'_>], members: &[(&str, u64, u32)]) {
    let archives: Vec<(&str, Identity)> = (notes.iter())
        .filter(|n| !n.racy && n.data.starts_with(b"!<arch>\n"))
        .map(|n| (n.path.as_str(), (n.size, n.time.mtime_ns, n.time.stamp)))
        .collect();
    let data = encode(generation, &archives, members);
    let _ = bald_atomic_write::replace_with(&path(cache), |file| file.write_all(&data));
}

/// What the full link of `generation` read, if it is recorded.
pub fn load(cache: &Path, generation: &[u8; 16]) -> Option<Records> {
    let file = bald_input_cache_io::open_regular::<false>(&path(cache)).ok()?;
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() || metadata.len() > super::LIMIT {
        return None;
    }
    decode(&std::fs::read(path(cache)).ok()?, generation)
}

#[test]
fn records_are_read_only_for_their_generation_and_whole() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("out.bald-cache");
    assert!(load(&cache, &[1; 16]).is_none());
    let data = encode(&[1; 16], &[("lib.a", (10, 20, 30))], &[("lib.a(one.o)", 1, 7), ("lib.a(two.o)", 2, 8)]);
    std::fs::write(path(&cache), data).unwrap();
    let records = load(&cache, &[1; 16]).unwrap();
    assert_eq!(records.archives["lib.a"], (10, 20, 30));
    assert_eq!(records.members["lib.a(two.o)"], (2, 8));
    assert!(load(&cache, &[2; 16]).is_none());
    let data = std::fs::read(path(&cache)).unwrap();
    for i in 0..data.len() {
        let mut damaged = data.clone();
        damaged[i] ^= 1;
        assert!(decode(&damaged, &[1; 16]).is_none());
        assert!(decode(&data[..i], &[1; 16]).is_none());
    }
}
