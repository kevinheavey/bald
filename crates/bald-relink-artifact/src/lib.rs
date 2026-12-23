//! Retain a layout-derived map for null or strictly in-place relinks. The
//! shared output proof runs first; this sealed record binds the map to that
//! exact output generation. Resizing/re-placement must regenerate the map.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_cache_output_identity::OUTPUT_DIGEST_LEN;
use bald_fast_relink_plan::{FastRelinkMiss, ForeignVerdict};
use bald_input_cache_state::CacheRead;
use rayon::prelude::*;
use std::path::{Path, PathBuf};

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".relink-map")
}

/// A map also depends on input names and symbol metadata that a stripped
/// output may omit. Bind those source bytes, not merely the output's inode.
/// Full links take this before recording consumes the notes; fast links read
/// the committed note hashes. Unknown hashes decline reuse conservatively.
pub fn input_manifest(par: &bald_par::Par, cache: CacheRead<'_>) -> Option<u64> {
    let mut inputs = std::collections::BTreeMap::new();
    let notes = cache.recorded_inputs();
    if notes.is_empty() {
        if bald_input_cache_state::cache_stale(cache) {
            return None;
        }
        let loaded = cache.loaded()?;
        let mut notes = loaded.decode_notes()?;
        for _ in 0..notes.counts.notes {
            let note = notes.cursor.next_note()?;
            if note.content_hash == 0 {
                return None;
            }
            inputs.insert(note.path.to_owned(), (note.size, note.content_hash));
        }
    } else {
        // A full load in this process records its inputs without content
        // hashes. An input the committed notes name with the same identity
        // keeps the hash they recorded, as a patch's unchanged inputs do:
        // hashing every input again cost a PE relink that selects archive
        // members again 0.3 s on Clang's 3.4 GB of archives.
        let known = (cache.loaded())
            .and_then(|loaded| bald_input_cache_notes::retained::RetainedNotes::decode(loaded.notes, loaded.notes_off));
        inputs = (par.into_iter(notes))
            .map(|note| {
                let hash = note.content_hash.unwrap_or_else(|| {
                    (known.as_ref().filter(|_| !note.racy))
                        .and_then(|known| known.content_hash(&note.path, note.size, note.time))
                        .filter(|&hash| hash != 0)
                        .unwrap_or_else(|| bald_input_fingerprint::probe_hash(note.data))
                });
                (note.path, (note.size, hash))
            })
            .collect();
    }
    let mut bytes = Vec::new();
    for (name, (size, hash)) in inputs {
        bytes.extend_from_slice(&(name.len() as u64).to_le_bytes());
        bytes.extend_from_slice(name.as_bytes());
        bytes.extend_from_slice(&size.to_le_bytes());
        bytes.extend_from_slice(&hash.to_le_bytes());
    }
    Some(bald_input_fingerprint::probe_hash(&bytes))
}

/// Before any full link, retire the old layout's artifact. A failed retire
/// vetoes cache reuse, rather than certifying an old map with a new output.
pub fn forget(context: &bald_input_load::InputContext<'_>) {
    if let Some(cache) = context.cache_read().cache_path() {
        let path = path(cache);
        if std::fs::remove_file(&path).is_err() && path.exists() {
            bald_input_cache_state::veto_null(context.cache_recorder());
        }
    }
}

/// A larger map is not kept.
const PAYLOAD_LIMIT: u64 = (64 << 20) - 56;

/// The cached map after the shared cache has proved its output generation.
pub fn load(par: &bald_par::Par, cache: CacheRead<'_>) -> Option<Vec<u8>> {
    cache.loaded()?;
    let path = path(cache.cache_path()?);
    let size = std::fs::metadata(&path).ok()?.len();
    if size > 64 << 20 {
        return None;
    }
    let bytes = bald_input_cache_io::read_regular(&path).ok()?;
    if bytes.get(..8)? != b"BRLMAPAR" {
        return None;
    }
    let stored = Le::read::<u64>(&bytes, 8)?;
    if stored != bald_input_fingerprint::probe_hash(bytes.get(16..)?) {
        return None;
    }
    let digest = output_digest(par, cache.output_path()?)?;
    if bytes.get(16..36)? != digest {
        return None;
    }
    if bytes.get(36..44)? != input_manifest(par, cache)?.to_le_bytes() {
        return None;
    }
    Some(bytes.get(44..)?.to_vec())
}

/// Links in full where a renamed input leaves something the old link made
/// stale. `map` is whether the link map asked for, if any, was retained: it
/// names each input. And an input renamed to the path of another that `-l`
/// or an autolink option found is that input again, which some options and
/// archives load once.
pub fn judge_renames(cache: CacheRead<'_>, verdict: ForeignVerdict, map: Option<bool>) -> ForeignVerdict {
    let rename = match &verdict {
        ForeignVerdict::Null(plan) => plan.rename.as_ref(),
        ForeignVerdict::Changed(changes) => changes.cache.rename.as_ref(),
        ForeignVerdict::Full(_) => return verdict,
    };
    if map == Some(false) || map.is_some() && rename.is_some() {
        return ForeignVerdict::Full(FastRelinkMiss::MapNeedsRebuild);
    }
    if rename.is_some_and(|rename| joins_another(cache, &rename.renamed).unwrap_or(true)) {
        return ForeignVerdict::Full(FastRelinkMiss::InputProofFailed);
    }
    verdict
}

/// Whether an input took the path of one that keeps it.
fn joins_another(cache: CacheRead<'_>, renamed: &[(String, String)]) -> Option<bool> {
    let mut taken: std::collections::HashSet<&str> = renamed.iter().map(|(_, new)| new.as_str()).collect();
    for (old, _) in renamed {
        taken.remove(old.as_str());
    }
    let mut notes = cache.loaded()?.decode_notes()?;
    for _ in 0..notes.counts.notes {
        if taken.contains(notes.cursor.next_note()?.path) {
            return Some(true);
        }
    }
    Some(false)
}

/// Retain a bounded artifact payload, sealed to image and input generation.
/// The caller encodes any artifact paths or formats needed for replay.
pub fn save_payload(par: &bald_par::Par, cache: &Path, output: &Path, payload: &[u8], manifest: u64) -> Option<()> {
    let record = || -> Option<()> {
        if payload.len() as u64 > PAYLOAD_LIMIT {
            return None;
        }
        let mut bytes = b"BRLMAPAR".to_vec();
        let mut sealed = bald_input_cache_io::output_digest::take(par, output, None, None)?.bytes().to_vec();
        sealed.extend_from_slice(&manifest.to_le_bytes());
        sealed.extend_from_slice(payload);
        bytes.extend_from_slice(&bald_input_fingerprint::probe_hash(&sealed).to_le_bytes());
        bytes.extend(sealed);
        bald_atomic_write::replace(&path(cache), &bytes).ok()
    };
    let result = record();
    if result.is_none() {
        let _ = std::fs::remove_file(path(cache));
    }
    result
}

/// Recreate the map of a link in which nothing changed, no input's name
/// either. The record `load`
/// read it from still describes that output and those inputs, so unlike
/// [`replay`] this does not write the record again.
pub fn replay_unchanged(
    par: &bald_par::Par,
    map: &Path,
    bytes: &[u8],
    transaction: &bald_output_io::OutputTransaction,
) -> anyhow::Result<()> {
    bald_output_io::write_artifact(par, map, bytes, transaction)
}

/// Recreate the map even if a build system deleted or edited its old copy.
pub fn replay(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    output: &Path,
    map: &Path,
    bytes: &[u8],
    transaction: &bald_output_io::OutputTransaction,
) -> anyhow::Result<()> {
    bald_output_io::write_artifact(par, map, bytes, transaction)?;
    after_publish(par, cache, output, map, transaction);
    Ok(())
}

/// The digest `load` last took, with the output's path and identity.
type Taken = (PathBuf, bald_input_name::MetadataIdentity, [u8; OUTPUT_DIGEST_LEN]);
static TAKEN: bald_par::Mutex<Option<Taken>> = bald_par::Mutex::new(None);

/// The output's digest, hashed whole only if its identity changed since
/// `load` last hashed it: a relink loads the retained map for its proof and
/// again for its commit, before it writes, and the commit trusts the same
/// identity before writing.
fn output_digest(par: &bald_par::Par, output: &Path) -> Option<[u8; OUTPUT_DIGEST_LEN]> {
    let (_, before) = bald_input_cache_io::stat_path(output)?;
    let hit = TAKEN.with(|taken| match taken {
        Some((path, identity, digest)) if path == output && *identity == before => Some(*digest),
        _ => None,
    });
    if hit.is_some() {
        return hit;
    }
    let digest = bald_input_cache_io::output_digest::take(par, output, None, None)?.bytes();
    if bald_input_cache_io::stat_path(output).is_some_and(|(_, after)| after == before) {
        TAKEN.with(|taken| *taken = Some((output.to_owned(), before, digest)));
    }
    Some(digest)
}

/// Record only a published output and published map, never their working files.
pub fn save(par: &bald_par::Par, cache: &Path, output: &Path, map: &Path, manifest: u64) {
    let record = || -> Option<()> {
        if std::fs::metadata(map).ok()?.len() > PAYLOAD_LIMIT {
            return None;
        }
        let bytes = bald_input_cache_io::read_regular(map).ok()?;
        save_payload(par, cache, output, &bytes, manifest)
    };
    if record().is_none() {
        let _ = std::fs::remove_file(path(cache));
    }
}

/// Map and input bytes up to which a full link keeps its map before the
/// build's release: about a millisecond's work, where a relink right after
/// it may not wait for what is left to do (`bald-teardown-marker`).
const AT_ONCE: u64 = 4 << 20;

/// Keep a copy of a full link's map once its outputs are published, or, if
/// that takes long, once the build is released: hashing every input for the
/// manifest took Debug clang's link 0.3 s. A map changed since the link
/// wrote it is not this link's, and is not kept.
pub fn after_link(
    par: &bald_par::Par,
    context: &bald_input_load::InputContext<'_>,
    output: &Path,
    map: &Path,
    transaction: &bald_output_io::OutputTransaction,
) {
    let identity = |path: &Path| bald_input_cache_io::stat_path(path).map(|(_, identity)| identity);
    // Neither a map too large to keep nor one of a link whose cache no
    // later link may reuse is worth the manifest.
    let written = identity(&transaction.resolve(map)).filter(|written| written.size <= PAYLOAD_LIMIT);
    let Some(written) = written.filter(|_| bald_input_cache_state::null_allowed(context.cache_read())) else {
        return;
    };
    let unhashed = |notes: &[bald_input_note::Note<'_>]| -> u64 {
        notes.iter().filter(|note| note.content_hash.is_none()).map(|note| note.data.len() as u64).sum()
    };
    if written.size + context.cache_read().with_recorded_inputs(unhashed) <= AT_ONCE {
        return after_publish(par, context.cache_read(), output, map, transaction);
    }
    let (output, map) = (output.to_owned(), map.to_owned());
    // Before the cache consumes the notes the manifest is made of, and so
    // that a link which finds the cache finds the map.
    context.defer_before_cache(move |par, context| {
        let cache = context.cache_read();
        if let Some(path) = cache.cache_path()
            && identity(&map) == Some(written)
            && let Some(manifest) = input_manifest(par, cache)
        {
            save(par, path, &output, &map, manifest);
        }
    });
}

/// Keep a copy of the map once it and the output are published.
pub fn after_publish(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    output: &Path,
    map: &Path,
    transaction: &bald_output_io::OutputTransaction,
) {
    let cache_read = cache;
    if let Some(cache) = cache.cache_path() {
        let (cache, output, map) = (cache.to_owned(), output.to_owned(), map.to_owned());
        // The manifest hashes every input. That is wasted on a map too large
        // to keep, or on a link whose cache no later link may reuse.
        let keep = bald_input_cache_state::null_allowed(cache_read)
            && std::fs::metadata(transaction.resolve(&map)).is_ok_and(|map| map.len() <= PAYLOAD_LIMIT);
        let manifest = if keep { input_manifest(par, cache_read) } else { None };
        let retract = path(&cache);
        transaction.after_publish(
            move |par| {
                if let Some(manifest) = manifest {
                    save(par, &cache, &output, &map, manifest);
                } else {
                    let _ = std::fs::remove_file(path(&cache));
                }
            },
            move || {
                let _ = std::fs::remove_file(retract);
            },
        );
    }
}
