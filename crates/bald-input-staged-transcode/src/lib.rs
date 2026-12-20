#![forbid(unsafe_code)]

//! Big-endian 64-bit objects staged in the link's arena, transcoded there.
use bald_input_storage::LinkStorage;

/// Transcode a staged BE object in the arena, preserving its original digest.
/// The digest is taken only when `hash` asks for one.
#[inline]
pub fn transcode_staged<'link>(
    par: &bald_par::Par,
    storage: &LinkStorage,
    hash: bool,
    mut image: bald_input_storage::ArenaBuffer<'_, 'link>,
) -> (&'link [u8], Option<u64>) {
    let Some(job) = bald_input_be64::InPlace::new(par, image.bytes()) else {
        return (image.into_bytes(), None);
    };
    transcode_object(par, storage, hash, image, job)
}

// Leave the conversion and its working space out of the ordinary file-read path.
fn transcode_object<'link>(
    par: &bald_par::Par,
    storage: &LinkStorage,
    hash: bool,
    mut image: bald_input_storage::ArenaBuffer<'_, 'link>,
    job: bald_input_be64::InPlace,
) -> (&'link [u8], Option<u64>) {
    let hash = hash.then(|| bald_input_fingerprint::probe_hash(image.bytes()));
    let len = image.len();
    if job.room() != 0 && !image.grow(len + job.room()) {
        return (image.into_bytes(), None);
    }
    let used = job.apply_image(par, &mut image, len, !storage.relocatable_output(), storage.lld_input_validation());
    (image.finish(used), hash)
}
