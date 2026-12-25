pub mod transaction;

use bald_cache_output_identity::{CacheOutputIdentity, OUTPUT_DIGEST_LEN};
use bald_fast_relink_plan::{CacheRenamePlan, CacheUpdatePlan, FastPatchPlan, ForeignChanges, NullUpdatePlan};
use bald_input_cache_format::{CacheEntryRecord, CacheHeader, CacheHeaderPatch};
use bald_input_cache_io::output_digest::seal;
use bald_input_cache_io::{touch_modified, write_at};
use bald_input_cache_notes::note_stamp_field_offset;
use bald_input_cache_patch::{BuildIdDescriptor, PatchMode, PatchPlan};
use bald_input_cache_state::{CacheCommit, mark_fast_relink_committed, output_digests};
use bald_input_cache_store::settle_output_best_effort;
use bald_input_name::NoteTime;
use transaction::Transaction;

/// Commit null bookkeeping and touch the output. Plans that can change code require a patch commit.
/// ```compile_fail,E0308
/// let _: fn(&bald_par::Par, bald_input_cache_state::CacheCommit<'_>, &bald_fast_relink_plan::CacheUpdatePlan)
///     -> std::io::Result<()> = bald_fast_relink_commit::commit_null;
/// ```
pub fn commit_null(par: &bald_par::Par, cache: CacheCommit<'_>, plan: &NullUpdatePlan) -> std::io::Result<()> {
    let prepared = Transaction::open(cache).and_then(|tx| tx.prepare_null(plan));
    if let Some(out) = cache.output_path() {
        touch_modified(out)?;
        if let Some(prepared) = prepared {
            prepared.publish(par, out, plan.output_restored);
        }
    }
    if let Some(completion) = cache.fast_completion() {
        completion.mark_null();
    }
    Ok(())
}

/// Commit cache metadata after the caller successfully patched the output.
pub fn commit_patch(par: &bald_par::Par, cache: CacheCommit<'_>, plan: &FastPatchPlan) {
    mark_fast_relink_committed(cache);
    let Some(out) = cache.output_path() else {
        return;
    };
    let Some(tx) = Transaction::open(cache).and_then(|tx| tx.prepare_patch(plan)) else {
        return;
    };
    settle_output_best_effort(cache);
    // The output identity is the final commit marker. A failed write
    // leaves the cache disowned or naming the old output: a safe miss.
    tx.seal(par, out, plan.output.build_id);
}

/// Commit cache metadata after a format patched its own output from a
/// [`ForeignChanges`] proof, rewriting the byte ranges `dirty` of it. The
/// output identity is written last, so a torn update can only force a later
/// full link.
pub fn commit_foreign(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    plan: &ForeignChanges,
    dirty: &[std::ops::Range<usize>],
) {
    commit_foreign_state(par, cache, plan, dirty, None);
}

pub fn commit_foreign_state(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    plan: &ForeignChanges,
    dirty: &[std::ops::Range<usize>],
    revision: Option<std::num::NonZeroU128>,
) {
    mark_fast_relink_committed(cache);
    let Some(out) = cache.output_path() else {
        return;
    };
    let Some(tx) = Transaction::open(cache).and_then(|tx| tx.prepare_foreign(plan, revision)) else {
        return;
    };
    if let Some(digests) = output_digests(cache.read()) {
        digests.note_patched(par, out, dirty);
    }
    settle_output_best_effort(cache);
    tx.seal(par, out, None);
}

/// The patched output's identity, with the digest a coarse filesystem's
/// times need (see `output_digest::seal`): the build ID the patch rewrote,
/// if it is one, or else the digest noted as it patched, or a hash of the
/// output.
pub fn patched_identity(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    out: &std::path::Path,
    build_id: Option<BuildIdDescriptor>,
) -> Option<CacheOutputIdentity> {
    let stat = bald_output_stat::stat_output(out)?;
    // A patch keeps the output's inode here: another one at its name is a
    // file renamed over it since, which this cache does not describe.
    if cfg!(target_os = "linux")
        && !bald_input_cache_state::output_restored(cache.read(), out)
        && let Some(loaded) = cache.read().loaded()
        && (stat.identity.device, stat.identity.inode) != (loaded.out_dev, loaded.out_ino)
    {
        return None;
    }
    // Nor does it describe what another link has since written there.
    if output_digests(cache.read()).is_some_and(|digests| !digests.is_written(stat.identity)) {
        return None;
    }
    let build_id_at = build_id.filter(|id| id.len as usize == OUTPUT_DIGEST_LEN).map(|id| id.output_offset);
    Some(seal(par, stat.cache_identity(), out, build_id_at, output_digests(cache.read())))
}

/// Write a note's mtime and the stamp beside it.
fn write_note_time(write: &mut impl FnMut(usize, &[u8]) -> bool, note_mtime_off: usize, time: NoteTime) -> bool {
    write(note_mtime_off, &time.mtime_ns.to_le_bytes())
        & write(note_stamp_field_offset(note_mtime_off), &time.stamp.to_le_bytes())
}

fn write_entry_time(write: &mut impl FnMut(usize, &[u8]) -> bool, entry_mtime_off: usize, time: NoteTime) -> bool {
    write(entry_mtime_off, &time.mtime_ns.to_le_bytes())
        & write(CacheEntryRecord::stamp_field_offset(entry_mtime_off), &time.stamp.to_le_bytes())
}

/// Write each repaired input timestamp through `write(offset, bytes)`.
fn write_repair_fields(plan: &CacheUpdatePlan, write: &mut impl FnMut(usize, &[u8]) -> bool) -> bool {
    // A torn repair can only leave an old timestamp, which re-runs the content
    // proof on the next invocation; it cannot produce an incorrect fast hit.
    let mut valid = true;
    for repair in &plan.repairs {
        let Some(time) = repair.verified_time else {
            continue;
        };
        valid &= write_note_time(write, repair.note_mtime_off, time);
        if let Some(offset) = repair.entry_mtime_off {
            valid &= write_entry_time(write, offset, time);
        }
    }
    valid
}

fn write_cache_rename_fields(write: &mut impl FnMut(usize, &[u8]) -> bool, plan: &CacheRenamePlan) -> bool {
    // Invalidate the only route which could interpret a partly-renamed
    // manifest. The strict hash still names the OLD command until every path
    // field is in place, and the relaxed hash is restored as the final marker.
    write_hash_header(write, CacheHeader::withdraw_rename_patch())
        && plan.writes.iter().all(|(offset, path)| write(*offset, path.as_bytes()))
        && plan.key_checks.iter().all(|&(offset, check)| write(offset, &check.to_le_bytes()))
        && write_hash_header(write, CacheHeader::args_hash_patch(plan.args_hash))
        && write_hash_header(write, CacheHeader::rename_args_hash_patch(plan.rename_args_hash))
}

fn write_hash_header(write: &mut impl FnMut(usize, &[u8]) -> bool, patch: CacheHeaderPatch<8>) -> bool {
    write(patch.offset(), patch.bytes())
}

/// Write each patched input's cache fields through `write(offset, bytes)`.
fn write_patch_fields(plan: &PatchPlan, write: &mut impl FnMut(usize, &[u8]) -> bool) -> bool {
    let mut valid = true;
    for patch_file in &plan.files {
        if let Some(time) = patch_file.verified_time {
            valid &= write_note_time(write, patch_file.note.mtime(), time);
            valid &= write_entry_time(write, patch_file.entry_mtime_off, time);
        }
        valid &= write(patch_file.note.hash(), &patch_file.new_chash.to_le_bytes());
        valid &= write(
            CacheEntryRecord::patch_check_field_offset(patch_file.entry_mtime_off),
            &patch_file.new_patch_check.to_le_bytes(),
        );
        valid &= write(patch_file.note.size(), &patch_file.input_size.to_le_bytes());
        for (offset, check) in &patch_file.additional_checks {
            valid &= write(*offset, &check.to_le_bytes());
        }
        for (offset, key) in &patch_file.key_renames {
            valid &= write(*offset, key);
        }
        for commit in &patch_file.symsize_commits {
            valid &= write(commit.cache_offset, &commit.size.to_le_bytes());
        }
        for section in &patch_file.secs {
            if let Some(update) = &section.section_hash {
                let offset = update.offset;
                valid &= write(offset, &update.value.to_le_bytes());
            }
            if let Some(update) = &section.window_hash {
                let offset = update.offset;
                valid &= write(offset, &update.value.to_le_bytes());
            }
            if let Some(output) = &section.output
                && let PatchMode::Resize { snapshot_file_off, new_rela, .. } = &output.mode
            {
                // The snapshot must describe the current relocation offsets
                // so the next drift transplants from the right places.
                valid &= write(*snapshot_file_off, new_rela);
            }
        }
    }
    valid
}

fn write_exact_at(file: &std::fs::File, bytes: &[u8], offset: usize) -> bool {
    write_at(file, bytes, offset as u64).ok() == Some(bytes.len())
}

/// Abort here when a test asks (`bald_env::commit_crash`): everything but
/// the commit marker is written, the riskiest point for a crash.
fn crash_point() {
    if bald_env::commit_crash() {
        #[cfg(target_os = "linux")]
        {
            // The recovery test needs SIGABRT. Dump handlers can stall the parent waiting on it.
            let _ = nix::sys::prctl::set_dumpable(false);
        }
        std::process::abort();
    }
}

/// Rewrite the notes check after note fields changed in `file`, a cache
/// opened for in-place updates; false leaves the cache to fail its check.
fn reseal_notes(file: &std::fs::File) -> bool {
    let read = |offset: usize, len: usize| {
        let mut bytes = vec![0u8; len];
        bald_input_cache_io::read_exact_at(file, &mut bytes, offset as u64).ok().map(|()| bytes)
    };
    let Some((offset, len)) = read(0, CacheHeader::PREFIX_LEN).as_deref().and_then(CacheHeader::notes_span) else {
        return false;
    };
    read(offset, len).is_some_and(|notes| {
        let patch = CacheHeader::notes_check_patch(&notes);
        write_exact_at(file, patch.bytes(), patch.offset())
    })
}

fn write_code_root(plan: &CacheUpdatePlan, write: &mut impl FnMut(usize, &[u8]) -> bool) -> bool {
    plan.code_root.is_none_or(|root| {
        let patch = CacheHeader::code_root_patch(bald_input_cache_format::CodeRoot::state_map(root));
        write(patch.offset(), patch.bytes())
    })
}

#[cfg(test)]
mod fixed_layout;
