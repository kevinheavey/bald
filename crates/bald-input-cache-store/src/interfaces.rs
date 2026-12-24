//! The interfaces of the shared libraries that a link read, for the cache it writes.
use super::{parallel_map, source_path, time_now};
use bald_dso_interface::Detail;
use bald_dso_interface_record::{is_shared_object, is_system, record};
use bald_input_cache_state::CacheRead;
use bald_input_fingerprint::{UNKNOWN_CONTENT_HASH, probe_hash};
use bald_input_note::Note;

/// A record for each library of the build's own whose bytes, as the link read them, are still the
/// file's. One without a record can only lead to a full link.
pub(super) fn records(
    threads: usize,
    read: CacheRead<'_>,
    detail: Detail,
    notes: &[Note<'_>],
    hashes: &[u64],
) -> std::io::Result<Vec<String>> {
    let libraries: Vec<_> = notes
        .iter()
        .zip(hashes)
        .filter(|(note, _)| {
            note.data.len() as u64 == note.size && is_shared_object(note.data) && !is_system(&note.path)
        })
        .collect();
    let recorded = parallel_map(
        threads,
        &libraries,
        |(note, _)| note.data.len(),
        |&(note, &hash)| {
            let interface = bald_dso_interface::hash(note.data, detail)?;
            // A mapping shows what is in the file now. A file written just before the link could have
            // been written again without a change of its times, so its hash tells.
            let current = note.stable
                || time_now(source_path(read, &note.path), note.size) == Some(note.time)
                    && (!note.racy || hash != UNKNOWN_CONTENT_HASH && probe_hash(note.data) == hash);
            current.then(|| record(&note.path, detail, interface))
        },
    )?;
    Ok(recorded.into_iter().flatten().collect())
}
