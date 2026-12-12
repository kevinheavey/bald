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
    if bytes.get(36..44)? != input_manifest(cache)?.to_le_bytes() {
        return None;
    }
    Some(bytes.get(44..)?.to_vec())
}

/// Retain a bounded artifact payload, sealed to image and input generation.
/// The caller encodes any artifact paths or formats needed for replay.
pub fn save_payload(par: &bald_par::Par, cache: &Path, output: &Path, payload: &[u8], manifest: u64) -> Option<()> {
    let record = || -> Option<()> {
        if payload.len() > (64 << 20) - 56 {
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
    after_publish(cache, output, map, transaction);
    Ok(())
}
