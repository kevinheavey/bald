//! The hashes of the archive members a full `--incremental` link read,
//! kept beside its cache (`<cache>.member-hashes`).
//!
//! A build rewrites archives whose members did not change: cargo, every
//! library that depends on the one edited. The first patch after a full
//! link had only the cache's structural record of each member to tell a
//! changed one by, a proof that reads the whole member and the image's
//! bytes for it: most of a second for a Rust program's libraries. With
//! the hash of what the link read, a member that hashes the same is the
//! one the image has.
//!
//! The file names its scope, which its writer and its reader make alike
//! of the cache's generation and the output's identity: what a later
//! link or patch writes of either leaves the hashes unread.
pub mod records;

use bald_input_fingerprint::probe_hash;
use std::io::Write as _;
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDMHSH";
/// More than any link's members need; a larger file is not read.
const LIMIT: u64 = 256 << 20;

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".member-hashes")
}

fn encode(scope: &[u8], members: &[(&str, u64)]) -> Vec<u8> {
    let mut data = MAGIC.to_vec();
    data.extend_from_slice(&(scope.len() as u64).to_le_bytes());
    data.extend_from_slice(scope);
    data.extend_from_slice(&(members.len() as u64).to_le_bytes());
    for (key, hash) in members {
        data.extend_from_slice(&(key.len() as u64).to_le_bytes());
        data.extend_from_slice(key.as_bytes());
        data.extend_from_slice(&hash.to_le_bytes());
    }
    data.extend_from_slice(&probe_hash(&data).to_le_bytes());
    data
}

fn take<'a>(rest: &mut &'a [u8], length: usize) -> Option<&'a [u8]> {
    let (head, tail) = rest.split_at_checked(length)?;
    *rest = tail;
    Some(head)
}

fn word(rest: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take(rest, 8)?.try_into().ok()?))
}

fn decode(data: &[u8], scope: &[u8]) -> Option<Vec<(String, u64)>> {
    let (payload, check) = data.split_at(data.len().checked_sub(8)?);
    if probe_hash(payload).to_le_bytes() != check {
        return None;
    }
    let mut rest = payload.strip_prefix(MAGIC)?;
    let length = usize::try_from(word(&mut rest)?).ok()?;
    if take(&mut rest, length)? != scope {
        return None;
    }
    let count = word(&mut rest)?;
    let mut members = Vec::new();
    for _ in 0..count {
        let length = usize::try_from(word(&mut rest)?).ok()?;
        let key = String::from_utf8(take(&mut rest, length)?.to_vec()).ok()?;
        members.push((key, word(&mut rest)?));
    }
    Some(members)
}

/// Record the members' hashes, each with its cache key. Best effort: a
/// file that is not written is not read.
pub fn save(cache: &Path, scope: &[u8], members: &[(&str, u64)]) {
    let data = encode(scope, members);
    let _ = bald_atomic_write::replace_with(&path(cache), |file| file.write_all(&data));
}

/// The members a link of this scope recorded, or none.
/// [`load`]'s members by the key `tell` gives each, in key order: a key
/// whose members all hash alike is kept once, with that hash, and one whose
/// members differ is dropped. Told and sorted on the link's pool: 75,000
/// keys took one thread 40 ms.
pub fn load_agreed(cache: &Path, scope: &[u8], tell: impl Fn(&str) -> String + Sync) -> Vec<(String, u64)> {
    use rayon::prelude::ParallelIterator as _;
    let noted = load(cache, scope);
    let noted: Vec<(String, u64)> = bald_par::temp_root(|par| {
        let mut noted: Vec<(String, u64)> = par.into_iter(noted).map(|(key, hash)| (tell(&key), hash)).collect();
        par.sort_unstable(&mut noted);
        noted
    });
    let mut kept: Vec<(String, u64)> = Vec::with_capacity(noted.len());
    let mut differs = false;
    for (key, hash) in noted {
        match kept.last() {
            Some((last, known)) if *last == key => differs |= *known != hash,
            _ => {
                if std::mem::take(&mut differs) {
                    kept.pop();
                }
                kept.push((key, hash));
            }
        }
    }
    if differs {
        kept.pop();
    }
    kept
}

pub fn load(cache: &Path, scope: &[u8]) -> Vec<(String, u64)> {
    let read = || {
        let file = std::fs::File::open(path(cache)).ok()?;
        let metadata = file.metadata().ok()?;
        if !metadata.is_file() || metadata.len() > LIMIT {
            return None;
        }
        decode(&std::fs::read(path(cache)).ok()?, scope)
    };
    read().unwrap_or_default()
}

#[test]
fn hashes_are_read_only_in_their_scope_and_whole() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("out.bald-cache");
    assert!(load(&cache, b"scope").is_empty());
    save(&cache, b"scope", &[("lib.a(one.o)", 1), ("lib.a(two.o)", 2)]);
    assert_eq!(load(&cache, b"scope"), [("lib.a(one.o)".to_string(), 1), ("lib.a(two.o)".to_string(), 2)]);
    assert!(load(&cache, b"other").is_empty());
    let data = std::fs::read(path(&cache)).unwrap();
    for i in 0..data.len() {
        let mut damaged = data.clone();
        damaged[i] ^= 1;
        assert!(decode(&damaged, b"scope").is_none());
        assert!(decode(&data[..i], b"scope").is_none());
    }
}

#[test]
fn members_told_alike_are_kept_only_where_their_hashes_agree() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("out.bald-cache");
    // Told by the name before `#`: two of `b` agree, two of `c` do not.
    let members = [("c#1.o", 5), ("b#1.o", 3), ("a.o", 1), ("b#2.o", 3), ("c#2.o", 6), ("d.o", 9)];
    save(&cache, b"scope", &members);
    let tell = |key: &str| key.split('#').next().unwrap_or(key).to_string();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let agreed = bald_test_support_par::install(&pool, |_| load_agreed(&cache, b"scope", tell));
    assert_eq!(agreed, [("a.o".to_string(), 1), ("b".to_string(), 3), ("d.o".to_string(), 9)]);
}
