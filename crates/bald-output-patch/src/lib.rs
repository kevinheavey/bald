pub mod preview;

use anyhow::{Context, Result};
use rayon::prelude::*;

use bald_elf_types::Arch;
use bald_output_digest::{
    DIGEST_CHUNK, DIGEST_LEN, DigestPartial, build_id_digest, digest_chunk_partial, digest_finish,
};
use bald_output_patch_validate::{ValidatedPatchOperation, ValidatedWrite, patched_exec_ranges, validate_patch_plan};

/// Incremental stage 2: apply a shape-preserving patch to the existing
/// output (see bald_input_cache's fingerprint section). For each drifted
/// section: copy new input bytes between the relocation windows into the
/// recorded slot, leaving the previously APPLIED window bytes in place. With
/// link-visible state byte-identical, a full relink produces those same windows.
/// A content-hash build-id is then recomputed over the whole file
/// with the descriptor zeroed, replicating the full link's hash-then-write
/// order.
pub fn patch_output_mode(
    par: &bald_par::Par,
    path: &std::path::Path,
    plan: &bald_input_cache_patch::PatchPlan,
    output_transaction: &bald_output_io::OutputTransaction,
    mode: bald_output_io::OutputMode,
) -> Result<Vec<std::ops::Range<usize>>> {
    patch_output_beside(par, path, plan, output_transaction, mode, None, &|_| true)
}

/// [`patch_output_mode`] for the output `cache` describes: a content-hash
/// build ID is then brought up to date from the chunk digests kept beside
/// the cache, rather than by hashing the whole file again. `proved` says
/// whether the staged file is still the image the plan was made for.
pub fn patch_output_beside(
    par: &bald_par::Par,
    path: &std::path::Path,
    plan: &bald_input_cache_patch::PatchPlan,
    output_transaction: &bald_output_io::OutputTransaction,
    mode: bald_output_io::OutputMode,
    cache: Option<&std::path::Path>,
    proved: &dyn Fn(&std::fs::File) -> bool,
) -> Result<Vec<std::ops::Range<usize>>> {
    PatchImage::open(path, plan)?.commit(par, output_transaction, mode, cache, proved)
}

/// A validated patch belongs to the mapping that supplied its section
/// headers and original bytes. Even resize operations stay within its slots.
struct PatchImage<'a> {
    path: &'a std::path::Path,
    file: std::fs::File,
    map: memmap2::MmapMut,
    arch: Arch,
    exec_ranges: Vec<(usize, usize)>,
    validated: bald_output_patch_validate::ValidatedPatchPlan<'a>,
    lld: bool,
}

impl<'a> PatchImage<'a> {
    fn open(path: &'a std::path::Path, plan: &'a bald_input_cache_patch::PatchPlan) -> Result<Self> {
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .with_context(|| format!("cannot reopen output file {} to patch it", path.display()))?;
        let map = unsafe { memmap2::MmapMut::map_mut(&file)? };
        // Slack left behind by a section that shrank is filled the way a
        // from-scratch link fills it — no-ops inside executable sections, zero
        // elsewhere — or a patched output would stop matching the link it is
        // supposed to be identical to. The output's own section headers say
        // which ranges are executable.
        let (arch, exec_ranges) = patched_exec_ranges(&map)?;
        let validated = validate_patch_plan(&map, plan)?;
        Ok(Self { path, file, map, arch, exec_ranges, validated, lld: plan.lld })
    }

    fn commit(
        self,
        par: &bald_par::Par,
        output_transaction: &bald_output_io::OutputTransaction,
        mode: bald_output_io::OutputMode,
        cache: Option<&std::path::Path>,
        proved: &dyn Fn(&std::fs::File) -> bool,
    ) -> Result<Vec<std::ops::Range<usize>>> {
        let Self { path, file, mut map, arch, exec_ranges, validated, lld } = self;
        let (operations, build_id_range) = validated.into_parts();
        if operations.is_empty() && build_id_range.is_none() {
            return Ok(Vec::new());
        }
        // Validation failure falls back to a full link without touching the old
        // output. Stage it only once this path is committed to mutation.
        #[cfg(target_os = "linux")]
        if let Some(cache) = cache {
            bald_output_spare::release(path, cache);
        }
        bald_output_io::stage_for_patch(path, &file, output_transaction, mode)?;
        anyhow::ensure!(proved(&file), "output file {} changed since the relink proof", path.display());
        #[cfg(target_os = "linux")]
        bald_output_patch_write::populate_writes::<{ bald_input_patch_bytes::MAP_ABOVE_BYTES }>(
            par,
            &map,
            operations.iter().filter_map(|op| match op {
                ValidatedPatchOperation::Window(patch) => Some(patch.output().as_range()),
                ValidatedPatchOperation::CodeRewrites(_)
                | ValidatedPatchOperation::Gaps(_)
                | ValidatedPatchOperation::FieldWrite(_)
                | ValidatedPatchOperation::Resize(_) => None,
            }),
        );
        let refill = |map: &mut [u8], from: usize, to: usize| {
            if to <= from {
                return;
            }
            if exec_ranges.iter().any(|&(a, b)| from >= a && to <= b) {
                bald_elf_code_fill::code_fill_for(arch, lld, &mut map[from..to], from as u64);
            } else {
                map[from..to].fill(0);
            }
        };
        let parallel = bald_output_patch_windows::parallel_windows(par, &mut map, &operations);
        let mut dirty = Vec::with_capacity(operations.len() * 2 + 1);
        for operation in &operations {
            match operation {
                ValidatedPatchOperation::CodeRewrites(rewrite) => {
                    rewrite.observe(&map).context("code transformation was already observed or exceeded the output")?;
                }
                ValidatedPatchOperation::Window(patch) => {
                    if parallel {
                        dirty.extend([patch.output().as_range(), patch.slot().as_range()]);
                        continue;
                    }
                    bald_output_patch_windows::copy_window(&mut map[patch.output().as_range()], patch);
                    refill(&mut map, patch.output().end(), patch.slot().end());
                    dirty.extend([patch.output().as_range(), patch.slot().as_range()]);
                }
                ValidatedPatchOperation::Gaps(patch) => {
                    for copy in patch.copies() {
                        bald_output_bytes::copy_streaming(&mut map[copy.output().as_range()], copy.input());
                        dirty.push(copy.output().as_range());
                    }
                    refill(&mut map, patch.output().end(), patch.slot().end());
                    dirty.extend([patch.output().as_range(), patch.slot().as_range()]);
                }
                ValidatedPatchOperation::FieldWrite(write) => {
                    apply_validated_write(&mut map, write);
                    dirty.push(write.output().as_range());
                }
                ValidatedPatchOperation::Resize(patch) => {
                    bald_output_bytes::copy_streaming(&mut map[patch.output().as_range()], patch.input());
                    refill(&mut map, patch.output().end(), patch.slot().end());
                    dirty.extend([patch.output().as_range(), patch.slot().as_range()]);
                    for write in patch.writes() {
                        apply_validated_write(&mut map, write);
                        dirty.push(write.output().as_range());
                    }
                }
            }
        }
        for operation in &operations {
            if let ValidatedPatchOperation::CodeRewrites(rewrite) = operation {
                rewrite.apply_observed(&mut map).context("landing-pad observations were unavailable")?;
                dirty.extend(rewrite.sites().iter().map(|&(at, _)| at as usize..at as usize + 4));
            }
        }
        if let Some(range) = build_id_range {
            let old = map[range.as_range()].to_vec();
            map[range.as_range()].fill(0);
            let digest = match cache.filter(|_| bald_build_id_ledger::covers(range.len())) {
                Some(cache) => {
                    bald_build_id_ledger::patched(par, cache, &map, (map.len(), &old), range.as_range(), &dirty)
                }
                None => build_id_bytes(par, &map, range.len()),
            };
            map[range.as_range()].copy_from_slice(&digest);
            dirty.push(range.as_range());
        }
        // No flush: the page cache is coherent for any subsequent reader and
        // the kernel writes dirty pages back on its own — the same policy as
        // the full link's write path (an msync here measured 400 ms of
        // synchronous writeback on a 47 MB output).
        drop(map);
        // Match a full link's observable result: the file was written to.
        file.set_times(std::fs::FileTimes::new().set_modified(std::time::SystemTime::now()))
            .with_context(|| format!("cannot update patched output timestamp for {}", path.display()))?;
        Ok(dirty)
    }
}

#[inline]
fn apply_validated_write(map: &mut [u8], write: &ValidatedWrite) {
    map[write.output().as_range()].copy_from_slice(write.bytes());
}

const _: () = core::assert!(DIGEST_LEN == bald_layout_types::BUILD_ID_LEN);

/// A full link's build-ID hash state, kept when a later step rewrites the
/// ELF header and tail (in-place `--gdb-index`). Rehashing only what that
/// step changed gives the ID of the finished file, which is also what a
/// patch computes.
pub struct RetainedBuildId {
    pub partials: Vec<DigestPartial>,
    pub descriptor: usize,
    pub len: usize,
}

impl RetainedBuildId {
    /// The build ID of `file`, whose bytes changed only in chunk 0 and from
    /// `tail_at` on, hashed with the descriptor zeroed: `len` bytes.
    pub fn redigest(mut self, par: &bald_par::Par, file: &[u8], tail_at: usize) -> Vec<u8> {
        let descriptor = self.descriptor..self.descriptor + self.len;
        if self.len > bald_layout_types::BUILD_ID_LEN {
            // SHA-256 keeps no partial state: hash the file again.
            let mut owned = file.to_vec();
            owned[descriptor].fill(0);
            return build_id_bytes(par, &owned, self.len);
        }
        let chunk = |k: usize| {
            let range = k * DIGEST_CHUNK..((k + 1) * DIGEST_CHUNK).min(file.len());
            if range.start < descriptor.end && descriptor.start < range.end {
                let mut owned = file[range.clone()].to_vec();
                let zero = descriptor.start.max(range.start) - range.start..descriptor.end.min(range.end) - range.start;
                owned[zero].fill(0);
                digest_chunk_partial(k, &owned)
            } else {
                digest_chunk_partial(k, &file[range])
            }
        };
        let keep = (tail_at / DIGEST_CHUNK).min(self.partials.len());
        self.partials.truncate(keep);
        if keep > 0 {
            self.partials[0] = chunk(0);
        }
        let chunks = file.len().div_ceil(DIGEST_CHUNK);
        par.extend(&mut self.partials, par.into_iter(keep..chunks).map(chunk));
        digest_finish(&self.partials, file.len())[..self.len].to_vec()
    }
}

/// SHA-256 needs the complete image. Shorter content IDs accept pieces.
pub fn supports_build_id_parts(len: usize) -> bool {
    len <= bald_layout_types::BUILD_ID_LEN
}

/// Hash the image including pending tables in file order. Zero the descriptor first.
pub fn build_id_replacing(par: &bald_par::Par, data: &[u8], len: usize, tables: &[(usize, &[u8])]) -> Result<Vec<u8>> {
    if tables.is_empty() {
        return Ok(build_id_bytes(par, data, len));
    }
    anyhow::ensure!(supports_build_id_parts(len), "unsupported split build ID");
    let digest =
        bald_output_digest::digest_replacing(par, data, tables).context("invalid deferred relocation table range")?;
    Ok(digest[..len].to_vec())
}

/// The `len`-byte build ID of `data`, whose descriptor is zero: bald's own
/// digest, or for `--build-id=sha256`'s 32 bytes a SHA-256.
pub fn build_id_bytes(par: &bald_par::Par, data: &[u8], len: usize) -> Vec<u8> {
    if !supports_build_id_parts(len) {
        bald_output_digest::sha256_build_id(par, data)[..len].to_vec()
    } else {
        build_id_digest(par, data)[..len].to_vec()
    }
}
