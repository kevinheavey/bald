//! An in-place patch of an image that re-placing patches have changed.
//!
//! The in-place patch's records are of the image its full link wrote. A
//! re-placing patch moves the objects it lays out again, and the tables
//! that describe them: the symbol table, the unwind records, the debug
//! sections. What it leaves where the link put it is every other object's
//! loaded sections, but for initializers in an array it laid out again.
//! So an edit of such an object that only changes bytes
//! of those, each section the size it was and its relocations the ones it
//! had, is still patched where the object is; any other is re-placed.
use bald_fast_relink_plan::FastPatchPlan;
use bald_fast_relink_plan::input::FileCheck;
use bald_input_cache_patch::PatchMode;
use bald_input_cache_state::CacheRead;

/// The most bytes of changed inputs such a patch is looked for in: the
/// proof of one fingerprints them all, which for a rebuilt library is
/// every member, and it is an object or two that an edit of this kind changes.
pub(crate) const MOST: u64 = 8 << 20;

/// The largest re-placing state [`Replaced::declines`] reads: the re-placing
/// patch reads a larger one on a thread of its own (`State::fetch_for_image`,
/// whose bound this is), and reading it here as well, in the foreground,
/// could cost more than the patch it spares.
const DECLINES_STATE_BYTES: u64 = 256 << 10;

/// A re-placing state as `State::read_for_image` reads it.
type Read = Result<Option<bald_elf_replace_state::State>, String>;

/// The objects re-placing patches laid out again, by their stable names: the state, read once, when first asked.
pub(crate) struct Replaced<'c> {
    cache: CacheRead<'c>,
    /// `None` inside where there is no cache to read one beside.
    state: bald_par::Once<Option<Read>>,
    small: bald_par::Once<bool>,
}

impl<'c> Replaced<'c> {
    pub(crate) fn new(cache: CacheRead<'c>) -> Self {
        Self { cache, state: bald_par::Once::new(), small: bald_par::Once::new() }
    }

    fn small(&self) -> bool {
        let small = || {
            let state = self.state().and_then(|state| state.metadata().ok());
            state.is_some_and(|state| state.len() <= DECLINES_STATE_BYTES)
        };
        *self.small.get_or_init(small)
    }

    fn state(&self) -> Option<std::path::PathBuf> {
        self.cache.cache_path().map(bald_elf_replace_state::beside)
    }

    /// The state, if there is one.
    fn read(&self) -> Option<&bald_elf_replace_state::State> {
        let read = || {
            let (loaded, state) = self.cache.loaded().zip(self.state())?;
            let identity = (&loaded.generation, loaded.out_size, loaded.elf_state);
            Some(bald_elf_replace_state::State::read_for_image(&state, identity.0, identity.1, identity.2))
        };
        self.state.get_or_init(read).as_ref()?.as_ref().ok()?.as_ref()
    }

    /// Whether the state records the object of the stable name `key`, or
    /// copies of it an earlier object has too; `None` if there is no state.
    fn records(&self, key: &str) -> Option<bool> {
        let state = self.read()?;
        Some(state.objects.iter().any(|object| object.key == key) || bald_elf_replace_old::behind(state, key))
    }

    /// Whether the `size` bytes at `offset` of the output are in an array
    /// of initializers whose entries may have moved.
    fn moved(&self, offset: u64, size: u64) -> bool {
        let mut arrays = self.read().into_iter().flat_map(|state| &state.arrays);
        arrays.any(|array| {
            let start = array.area.offset();
            array.contributions.is_some() && offset < start + array.area.capacity() && start < offset + size
        })
    }

    /// Whether the changed input `check`, of `data`, is an object one laid
    /// out again: [`holds`] refuses its patch whatever the patch is, so
    /// none is built.
    pub(crate) fn declines(&self, check: &FileCheck<'_>, data: &[u8]) -> bool {
        data.starts_with(b"\x7fELF")
            && self.small()
            && self.records(&bald_elf_replace_old::stable(check.path)) == Some(true)
    }
}

/// Whether `plan` writes only what no re-placing patch has moved.
pub(crate) fn holds(replaced: &Replaced<'_>, plan: &FastPatchPlan) -> bool {
    let output = &plan.output;
    let plain = output.metadata.is_none()
        && output.originals.is_empty()
        && output.repairs.is_empty()
        && output.code_rewrites.is_empty()
        && plan.cache.rename.is_none()
        && !plan.cache.output_restored
        && !output.changes_debug_sections();
    let bytes_only = |file: &bald_input_cache_patch::PatchFile| {
        file.protected_tails.is_empty()
            && file.route_changes.is_empty()
            && file.member_drifts.is_none()
            && file.key_renames.is_empty()
            && file.symsize_commits.is_empty()
            && !file.branches_changed
            && !file.symbol_sizes_changed
            && file.outputs().all(|section| matches!(section.mode, PatchMode::Window { .. } | PatchMode::Gaps { .. }))
    };
    let stays = |file: &bald_input_cache_patch::PatchFile| {
        file.outputs().all(|section| section.out_off.is_none_or(|offset| !replaced.moved(offset, section.size)))
    };
    if !plain || !output.files.iter().all(|file| bytes_only(file) && stays(file)) {
        return false;
    }
    // None of the objects is one a patch laid out again, or added to.
    output.files.iter().all(|file| replaced.records(&bald_elf_replace_old::stable(&file.path)) == Some(false))
}
