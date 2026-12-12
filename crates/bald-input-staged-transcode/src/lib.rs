//! Big-endian 64-bit objects staged in the link's arena, transcoded there.
use bald_input_storage::LinkStorage;

/// Transcode a staged BE object in the arena, preserving its original digest.
/// The digest is taken only when `hash` asks for one.
pub fn transcode_staged<'link>(
    par: &bald_par::Par,
    storage: &LinkStorage,
    hash: bool,
    arena: &mut bald_input_storage::LinkArena<'_, 'link>,
    buf: &'link mut [u8],
) -> (&'link [u8], Option<u64>) {
    let Some(job) = bald_input_be64::InPlace::new(par, buf) else {
        return (buf, None);
    };
    let hash = hash.then(|| bald_input_fingerprint::probe_hash(buf));
    let len = buf.len();
    if job.room() == 0 {
        job.apply_for(par, buf, len, !storage.relocatable_output(), storage.lld_input_validation());
        return (buf, hash);
    }
    // SAFETY: buf is the complete latest allocation; the decoder has no
    // surviving borrows into it and writes only the returned used prefix.
    match unsafe { arena.grow_last(buf, len + job.room()) } {
        Ok(buf) => {
            let used = job.apply_for(par, buf, len, !storage.relocatable_output(), storage.lld_input_validation());
            (unsafe { arena.shrink_last(buf, used, used) }, hash)
        }
        Err(buf) => (buf, None),
    }
}
