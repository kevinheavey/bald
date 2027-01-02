//! Finished SHF_MERGE maps and the inputs that supply their bytes.
use bald_failure::Failure::{self, DoesNotFit};
use bald_input_storage::LinkStorage;
use bald_input_types::InputSectionId;
use bald_layout_merge_types::{FragMap, MergeFrag, MergeMapId, OutputSectionId};
use bald_par::Par;
use rayon::prelude::*;

/// Own both columns in placement order. Read-only map indexing needs no
/// input loads, and writers cannot independently reorder either column.
///
/// ```compile_fail,E0596
/// fn swap(rows: &mut bald_layout_placement::merge::MergeRows<'_>) {
///     rows.swap(0, 1);
/// }
/// ```
#[derive(Default)]
pub struct MergeRows<'link> {
    inputs: Vec<InputSectionId>,
    maps: Vec<FragMap<'link>>,
}

impl<'link> MergeRows<'link> {
    /// Build and place each map in the order of the original scan, reusing
    /// the scan's input allocation. The slot is shared with its placement.
    pub fn finish(
        inputs: Vec<InputSectionId>,
        placements: &mut [crate::Placements],
        mut build: impl FnMut(usize) -> FragMap<'link>,
    ) -> Self {
        let mut maps = Vec::with_capacity(inputs.len());
        for (index, section) in inputs.iter().enumerate() {
            let row = &mut placements[section.file().index()];
            let i = section.section().index();
            debug_assert!(row.target(i) == crate::MERGE_SEC);
            row.set_offset(i, u64::from(MergeMapId::from_usize_unchecked(index).get()));
            maps.push(build(index));
        }
        Self { inputs, maps }
    }

    /// Binning already assigned map IDs in scan order. Do not touch the
    /// per-file placements a second time when building their fragment maps.
    pub fn from_assigned(
        inputs: Vec<InputSectionId>,
        placements: &[crate::Placements],
        build: impl FnMut(usize) -> FragMap<'link>,
    ) -> Self {
        debug_assert!(inputs.iter().enumerate().all(|(i, s)| {
            placements[s.file().index()].at(s.section().index()).checked_merge_map().is_some_and(|id| id.index() == i)
        }));
        let maps = (0..inputs.len()).map(build).collect();
        Self { inputs, maps }
    }

    /// The script planner has already assigned these slots in member order.
    pub fn push_script(
        &mut self,
        section: InputSectionId,
        storage: &'link LinkStorage,
        output: OutputSectionId,
        fragments: &'link [MergeFrag],
    ) {
        self.maps.push(FragMap::new(storage, output, fragments, false));
        self.inputs.push(section);
    }

    #[inline]
    pub fn rows(&self) -> impl ExactSizeIterator<Item = (&InputSectionId, &FragMap<'link>)> {
        self.inputs.iter().zip(&self.maps)
    }

    #[inline]
    pub fn par_rows(&self, par: &Par) -> impl IndexedParallelIterator<Item = (&InputSectionId, &FragMap<'link>)> {
        par.iter(&self.inputs).zip(par.iter(&self.maps))
    }

    pub fn duplicate(&self, par: &Par, storage: &'link LinkStorage) -> Self {
        let maps = par.iter(&self.maps).map(|map| map.duplicate(storage)).collect();
        Self { inputs: self.inputs.clone(), maps }
    }

    /// Update only the output section and offsets. Preserve the input and
    /// whole-section alias status, rebuilding the lazy radix on first use.
    pub fn rebase(
        &mut self,
        storage: &'link LinkStorage,
        index: usize,
        output: OutputSectionId,
        (old, new): (u32, u32),
    ) -> Result<(), Failure> {
        let map = &mut self.maps[index];
        let mut fragments = map.fragments().to_vec();
        for fragment in &mut fragments {
            fragment.out_off =
                fragment.out_off.checked_sub(old).ok_or(DoesNotFit)?.checked_add(new).ok_or(DoesNotFit)?;
        }
        let fragments = storage.with_arena(|arena| arena.copy_slice(&fragments));
        *map = if map.owns_fragments() {
            FragMap::new(storage, output, fragments, false)
        } else {
            FragMap::alias(storage, output, fragments, false)
        };
        Ok(())
    }
}

impl<'link> std::ops::Deref for MergeRows<'link> {
    type Target = [FragMap<'link>];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.maps
    }
}
