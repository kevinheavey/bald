//! A patch of objects where an earlier patch put them.
//!
//! An object a patch laid out again is not where the full link's records
//! say, so no patch in place is made of it; and laying it out once more
//! asks everything of the image that the first time did. An edit that
//! only changes bytes of its code and data
//! ([`bald_elf_replace_quiet::signature`]) asks nothing: the object's
//! sections are where the state says, as large as they were, and what a
//! link writes of them is those bytes with the same fields relocated to
//! the same values. So the new bytes are written between the fields, and
//! the image is otherwise the one it was. Its debug sections too: they are
//! where that patch appended them (the state's `debug` contributions).
pub mod schedule;
use bald_elf_replace_image::Image;
use bald_elf_replace_old::Input;
use bald_elf_replace_state::State;
use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_state::CacheCommit;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// The writes of such a patch, and the state after it.
pub struct Plan<'a> {
    /// Each run of bytes, by its place in the file.
    writes: Vec<(usize, &'a [u8])>,
    /// What of the file changes: those runs.
    dirty: Vec<std::ops::Range<usize>>,
    /// The objects' new hashes, by their places in the state.
    hashes: Vec<(usize, u64)>,
    /// The image's length and build ID before the patch, and where the ID is.
    identity: Option<(usize, Vec<u8>, std::ops::Range<usize>)>,
}

/// A staged patch still belongs to this attempt until the image and any
/// required archive ledger are both published. A declined attempt gives
/// the transaction's output path back to the full linker.
#[must_use]
pub struct ProvisionalImage<'a> {
    output: &'a std::path::Path,
    transaction: &'a bald_output_io::OutputTransaction,
    pending: bool,
}

impl Drop for ProvisionalImage<'_> {
    fn drop(&mut self) {
        if self.pending {
            let _ = self.transaction.discard(self.output);
        }
    }
}

impl<'a> ProvisionalImage<'a> {
    pub fn stage(
        output: &'a std::path::Path,
        file: &std::fs::File,
        transaction: &'a bald_output_io::OutputTransaction,
    ) -> Result<Self, String> {
        bald_output_io::stage_for_patch(output, file, transaction, bald_output_io::OutputMode::Executable)
            .map_err(|error| error.to_string())?;
        Ok(Self { output, transaction, pending: true })
    }

    /// Only a completed publication may be certified by the input cache.
    pub fn write_and_publish(
        mut self,
        par: &bald_par::Par,
        state: &State,
        cache_path: &std::path::Path,
        parallel: bool,
        cache: CacheCommit<'_>,
        write: impl FnOnce() -> std::io::Result<()>,
    ) -> Result<Option<bald_elf_replace_state::Saved>, String> {
        let (written, staged) = if parallel {
            std::thread::scope(|scope| {
                let staging = bald_execution::threads::spawn_scoped(scope, || state.stage_image(cache_path));
                (write(), staging.join().unwrap_or(None))
            })
        } else {
            (write(), state.stage_image(cache_path))
        };
        let required = state.selected_members.is_some();
        bald_input_cache_store::settle_written(cache, self.transaction.resolve(self.output));
        if written.is_err() || (required && staged.is_none()) || self.transaction.publish(par).is_err() {
            state.publish_stage(cache_path, false);
            return Err("the patched output or its state could not be written".into());
        }
        let saved = state.publish_stage(cache_path, staged.is_some());
        if required && !saved {
            return Err("cannot publish the selected archive members".into());
        }
        self.pending = false;
        // The image is published either way: without its state, the cache
        // records an identity no state has.
        Ok(Some(staged.filter(|_| saved).unwrap_or(bald_elf_replace_state::UNPUBLISHED)))
    }
}

/// The patch of `inputs`, if each is an object the `state` records as laid
/// out again whose edit is a quiet one. `folded` says the link folds
/// identical code, which bytes decide.
pub fn plan<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: Option<&State>,
    inputs: &[Input<'a>],
    folded: bool,
    precomputed: Option<schedule::QuietInput>,
) -> Option<Plan<'a>> {
    // (After a name changed objects, what each object's storage is takes
    // the proof a patch that lays out makes.)
    let state = state.filter(|state| !folded && !inputs.is_empty() && !state.shared_ownership)?;
    let (mut writes, mut dirty) = (Vec::new(), Vec::new());
    let mut hashes = Vec::new();
    // (A signature is of all an object's bytes: each on a core of its own.)
    let records: FxHashMap<&str, usize> =
        state.objects.iter().enumerate().map(|(at, object)| (object.key.as_str(), at)).collect();
    let quiet = |input: &Input<'a>, known: Option<schedule::QuietInput>| {
        let at = *records.get(input.key.as_str())?;
        let record = &state.objects[at];
        let signature = match known.filter(|k| k.matches(input.data)) {
            Some(known) => known.signature(),
            None => bald_elf_replace_quiet::signature(input.data)?,
        };
        // (Which copy of an inline function the link keeps can turn on its bytes.)
        let settled = record.ahead.is_empty() && !bald_elf_replace_old::behind(state, &record.key);
        (record.present.is_none() && settled && signature.hash == record.quiet).then_some((at, signature))
    };
    let signatures: Option<Vec<_>> = match inputs {
        [input] => Some(vec![quiet(input, precomputed)?]),
        many => par.iter(many).map(|input| quiet(input, None)).collect(),
    };
    for (input, (at, signature)) in inputs.iter().zip(signatures?) {
        let record = &state.objects[at];
        let elf = bald_elf_replace_elf::Elf::parse(input.data)?;
        let mut placed = placements(&record.placed, signature.sections.len());
        for (index, windows) in signature.sections {
            let bytes: &'a [u8] = elf.bytes(index)?;
            let offset = if elf.sections.get(index)?.flags & bald_elf_types::SHF_ALLOC == 0 {
                // A debug section: where the patch that laid the object out
                // appended it, which the state must record.
                match debug_offset(state, record, &elf, index)? {
                    DebugPlacement::Empty => continue,
                    DebugPlacement::Placed(offset) => offset,
                }
            } else {
                // A section the image does not have (one nothing uses, or
                // another object's copy of an inline function) is not written.
                let Some(address) = placed(index) else { continue };
                let Some(last) = bytes.len().checked_sub(1) else { continue };
                // One a patch placed is within the file's loaded bytes.
                let offset = usize::try_from(image.elf.offset_of(address)?).ok()?;
                if image.elf.offset_of(address.checked_add(last as u64)?)? != (offset + last) as u64 {
                    return None;
                }
                offset
            };
            let ends = windows.iter().map(|&(start, _)| start).chain([bytes.len()]);
            let starts = std::iter::once(0).chain(windows.iter().map(|&(_, end)| end));
            // Only the runs whose bytes differ are written: each megabyte the
            // patch touches is digested again for the build ID, and an edit
            // of a constant leaves most of an object's sections as they are.
            for (start, end) in starts.zip(ends).filter(|(start, end)| start < end) {
                let run = bytes.get(start..end)?;
                if image.elf.data.get(offset + start..offset + end)? != run {
                    writes.push((offset + start, run));
                    dirty.push(offset + start..offset + end);
                }
            }
        }
        hashes.push((at, input.hash));
    }
    let identity = image.elf.find(b".note.gnu.build-id").and_then(|index| {
        let note = usize::try_from(image.elf.sections[index].offset).ok()?;
        let (name, len) = (
            bald_elf_replace_elf::u32_at(image.elf.data, note)?,
            bald_elf_replace_elf::u32_at(image.elf.data, note + 4)?,
        );
        let at = note + 12 + name.div_ceil(4) as usize * 4;
        Some((image.elf.data.len(), image.elf.data.get(at..at + len as usize)?.to_vec(), at..at + len as usize))
    });
    Some(Plan { writes, dirty, hashes, identity })
}

enum DebugPlacement {
    Empty,
    Placed(usize),
}

/// Unknown placement declines a quiet edit. Empty sections need no write.
/// Sections of one name are recorded in the object's order.
fn debug_offset(
    state: &State,
    record: &bald_elf_replace_state::Object,
    elf: &bald_elf_replace_elf::Elf<'_>,
    index: usize,
) -> Option<DebugPlacement> {
    let section = elf.sections.get(index)?;
    if section.size == 0 {
        return Some(DebugPlacement::Empty);
    }
    let name = elf.section_name(index)?;
    // Which of the object's non-empty sections of this name it is.
    let nth = (0..index)
        .map(|i| (i, elf.sections[i]))
        .filter(|(_, s)| {
            s.size != 0 && s.kind != bald_elf_types::SHT_NOBITS && s.flags & bald_elf_types::SHF_ALLOC == 0
        })
        .map(|(i, _)| i)
        .filter(|&i| elf.section_name(i) == Some(name))
        .count();
    let &(_, at, size) = record.debug.iter().filter(|(recorded, _, _)| recorded.as_slice() == name).nth(nth)?;
    let region = state.regions.iter().find(|region| region.name.as_slice() == name)?;
    if size != section.size || at.checked_add(size)? > region.size {
        return None;
    }
    Some(DebugPlacement::Placed(usize::try_from(region.offset.checked_add(at)?).ok()?))
}

impl Plan<'_> {
    /// Write the patch to the output `file` at `output` and commit it, as
    /// a re-placing patch is, with `state` (the one the plan was made of)
    /// as it then is: the output's mapping is the caller's to have dropped.
    /// An error leaves the link to run in full.
    pub fn apply(
        self,
        par: &bald_par::Par,
        mut state: State,
        (file, output, transaction): (&std::fs::File, &std::path::Path, &bald_output_io::OutputTransaction),
        (cache, changes): (CacheCommit<'_>, &ForeignChanges),
        parallel: bool,
        timer: &mut bald_timing::Timer,
    ) -> Result<(), String> {
        timer.phase("replace-plan");
        let read = cache.read();
        let (loaded, cache_path) = read.loaded().zip(read.cache_path()).ok_or("the cache is unreadable")?;
        #[cfg(target_os = "linux")]
        bald_output_spare::release(output, cache_path);
        let provisional = ProvisionalImage::stage(output, file, transaction)?;
        if !bald_input_cache_state::holds_loaded_output(cache.read(), file) {
            return Err("the output changed since the relink proof".into());
        }
        let mut dirty = self.dirty;
        let write = || -> std::io::Result<()> {
            // SAFETY: the staged output this process alone writes.
            let mut map = unsafe { memmap2::MmapMut::map_mut(file) }?;
            for &(at, bytes) in &self.writes {
                map.get_mut(at..at + bytes.len()).ok_or(std::io::ErrorKind::UnexpectedEof)?.copy_from_slice(bytes);
            }
            let Some((size, id, field)) = self.identity.as_ref().filter(|_| loaded.bid_kind != 2) else {
                return Ok(());
            };
            map[field.clone()].fill(0);
            let digest = match bald_build_id_ledger::covers(field.len()) {
                true => bald_build_id_ledger::patched(par, cache_path, &map, (*size, id), field.clone(), &dirty),
                false => bald_output_patch::build_id_bytes(par, &map, field.len()),
            };
            map[field.clone()].copy_from_slice(&digest);
            dirty.push(field.clone());
            Ok(())
        };
        for &(at, hash) in &self.hashes {
            state.objects[at].hash = hash;
        }
        let saved = provisional.write_and_publish(par, &state, cache_path, parallel, cache, write)?;
        timer.phase("replace-write");
        bald_fast_relink_commit::commit_foreign_state(
            par,
            cache,
            changes,
            &dirty,
            saved.and_then(|record| record.revision),
        );
        bald_input_cache_state::set_recent_fast_relink_best_effort(cache, true);
        timer.phase("replace-link");
        Ok(())
    }
}

// Signatures visit sections in input order. Walk the recorded placements
// alongside them, retaining first-match semantics for older unordered rows.
fn placements(rows: &[(u32, u64)], queries: usize) -> impl FnMut(usize) -> Option<u64> {
    let ordered = queries > 1 && rows.is_sorted_by_key(|row| row.0);
    let mut remaining = rows;
    move |index| {
        if !ordered {
            return rows.iter().find(|row| row.0 as usize == index).map(|row| row.1);
        }
        while remaining.first().is_some_and(|row| (row.0 as usize) < index) {
            remaining = &remaining[1..];
        }
        remaining.first().filter(|row| row.0 as usize == index).map(|row| row.1)
    }
}

#[test]
fn sparse_placements_keep_the_first_address() {
    for rows in [[(1, 10), (1, 11), (4, 40), (5, 50)], [(5, 50), (1, 10), (4, 40), (1, 11)]] {
        assert_eq!(placements(&rows, 1)(1), Some(10));
        let mut lookup = placements(&rows, 5);
        assert_eq!([0, 1, 3, 5, 6].map(&mut lookup), [None, Some(10), None, Some(50), None]);
    }
    assert_eq!(placements(&[], 1)(1), None);
}
