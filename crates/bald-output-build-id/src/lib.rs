//! The finished ELF output's build ID, and the digests the link's cache
//! keeps of it.
use bald_args_elf::BuildId;
use bald_input_cache_io::output_digest::OutputDigests;
use bald_input_cache_state as cache;
use bald_output_digest::{
    DIGEST_CHUNK, DIGEST_LEN, DigestPartial, build_id_digest, digest_finish, digest_partials, digest_rewritten,
};

pub struct BuildIdRequest<'a, 'link> {
    pub cache: cache::CacheRecorder<'link>,
    pub out: &'a mut [u8],
    pub build_id: Option<(usize, &'a BuildId)>,
    pub content_partials: &'a Option<Vec<DigestPartial>>,
    pub tail_partials: &'a Option<Vec<DigestPartial>>,
    pub boundary_chunk: usize,
    pub tail_chunk: usize,
    /// The chunks that are room a full link leaves as zeros.
    pub zero_chunks: &'a [usize],
    pub retain: Option<&'a bald_par::Once<bald_output_patch::RetainedBuildId>>,
    /// Where the cache needs the finished output's digest (see `digests`).
    pub digests: Option<&'a OutputDigests>,
    pub snapshot: bool,
}

/// Write the build ID, and note the finished output's digest in `digests`
/// unless a 20-byte content-hash ID, which is that digest, stands for it.
pub fn write_build_id(par: &bald_par::Par, request: BuildIdRequest<'_, '_>) {
    let BuildIdRequest {
        cache,
        out,
        build_id,
        content_partials,
        tail_partials,
        boundary_chunk,
        tail_chunk,
        zero_chunks,
        retain,
        digests,
        snapshot,
    } = request;
    let whole = |out: &[u8]| {
        if let Some(digests) = digests {
            digests.record_written(out.len() as u64, build_id_digest(par, out));
        }
    };
    let Some((descriptor, build_id)) = build_id else {
        return whole(out);
    };
    let kind = match build_id {
        BuildId::Hash(_) => bald_cache_metadata_types::BuildIdKind::Hash,
        BuildId::Hex(_) | BuildId::Uuid(_) => bald_cache_metadata_types::BuildIdKind::Hex,
    };
    let sha256 = build_id.verbatim().is_none() && build_id.len() > bald_layout_types::BUILD_ID_LEN;
    let descriptor_len = if sha256 { build_id.len() } else { build_id.len().min(bald_layout_types::BUILD_ID_LEN) };
    cache::record_build_id(
        cache,
        bald_cache_metadata_types::BuildIdRecord::new(descriptor as u64, descriptor_len as u32, kind),
    );
    match build_id.verbatim() {
        Some(bytes) => {
            out[descriptor..descriptor + bytes.len()].copy_from_slice(bytes);
            whole(out);
        }
        // SHA-256 is a pass of its own over the finished image.
        None if sha256 => {
            let digest = bald_output_patch::build_id_bytes(par, out, descriptor_len);
            if let Some(retain) = retain {
                let _ = retain.set(bald_output_patch::RetainedBuildId {
                    partials: Vec::new(),
                    descriptor,
                    len: descriptor_len,
                });
            }
            out[descriptor..descriptor + descriptor_len].copy_from_slice(&digest);
            whole(out);
        }
        None => {
            let chunks = out.len().div_ceil(DIGEST_CHUNK);
            let mut partials = match (content_partials, tail_partials) {
                (Some(content), Some(tail)) => {
                    let mut partials = Vec::with_capacity(chunks);
                    partials.extend_from_slice(content);
                    partials.extend(digest_partials(par, out, boundary_chunk, tail_chunk));
                    partials.extend_from_slice(tail);
                    debug_assert_eq!(partials.len(), chunks);
                    partials
                }
                _ => bald_output_digest::digest_partials_but(par, out, zero_chunks),
            };
            let digest = digest_finish(&partials, out.len());
            // A later step that rewrites the image settles its own ID.
            if let Some(path) = cache.read().cache_path().filter(|_| retain.is_none()) {
                bald_build_id_ledger::save(path, out.len(), &partials);
            }
            out[descriptor..descriptor + descriptor_len].copy_from_slice(&digest[..descriptor_len]);
            if snapshot && let Some(digests) = cache::output_digests(cache.read()) {
                digests.record_retained(out.len() as u64, descriptor as u64, digest);
            }
            if let Some(digests) = digests.filter(|d| descriptor_len != DIGEST_LEN || d.required()) {
                let id = descriptor..descriptor + descriptor_len;
                let written = digest_rewritten(&mut partials, out, id);
                digests.record_written(out.len() as u64, written);
            }
            if let Some(retain) = retain {
                let len = descriptor_len;
                let _ = retain.set(bald_output_patch::RetainedBuildId { partials, descriptor, len });
            }
        }
    }
}
