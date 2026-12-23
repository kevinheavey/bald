//! Activate complete shared definitions once eager inputs prove a DSO needed.
use bald_input_name::NameHashKeys;
use bald_resolve_extract_demand::{DemandScan, as_needed_libraries_demanded};
use bald_resolve_extract_seed_inputs::FileSeed;
use bald_resolve_extract_types::ExtractionInput;
/// Replays advance a single mask in the same input order that created it.
/// No state is allocated for a selection with no conditional shadows.
///
/// ```compile_fail
/// use bald_resolve_extract_seeds::activation::Activation;
/// use bald_resolve_extract_seed_inputs::FileSeed;
/// use bald_resolve_extract_types::ExtractionInput;
/// fn reorder<'a, T: ExtractionInput<'a>>(files: &[T], seeds: &mut [FileSeed<'a, '_>]) {
///     let replay = Activation::new(files, seeds);
///     seeds.swap(0, 1);
///     drop(replay);
/// }
/// ```
pub struct Activation<'a, 'link, 'table, T> {
    files: &'a [T],
    seeds: &'a [FileSeed<'link, 'table>],
    active: Vec<bool>,
    /// The libraries that the last selection needs. Activation adds
    /// shadows, which only another selection reads.
    needed: Option<Vec<bool>>,
}

impl<'a, 'link, 'table, T: ExtractionInput<'link>> Activation<'a, 'link, 'table, T> {
    pub fn new(files: &'a [T], seeds: &'a [FileSeed<'link, 'table>]) -> Option<Self> {
        assert_eq!(files.len(), seeds.len());
        seeds.iter().any(|seed| seed.as_needed && !seed.codegen_shadows.is_empty()).then(|| Self {
            files,
            seeds,
            active: vec![false; files.len()],
            needed: None,
        })
    }

    pub fn eager(
        &self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        live: &[bool],
        scan: &mut Option<DemandScan>,
    ) -> Vec<bool> {
        let (files, seeds) = (self.files, self.seeds);
        let libraries: Vec<_> = seeds
            .iter()
            .enumerate()
            .filter_map(|(i, seed)| (seed.as_needed && !seed.codegen_shadows.is_empty()).then_some(i))
            .collect();
        if libraries.is_empty() {
            return Vec::new();
        }
        let mut active = vec![false; files.len()];
        for (index, needed) in
            libraries.iter().zip(as_needed_libraries_demanded(par, keys, files, &libraries, live, scan))
        {
            active[*index] = needed;
        }
        active
    }
    /// Another selection was extracted: what it needs is to be seen.
    pub fn reselected(&mut self) {
        self.needed = None;
    }
    /// Grow activation monotonically after a member exposes a new strong demand.
    pub fn update(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        live: &[bool],
        shadows: &mut bald_resolve_extract_shadows::DsoShadows,
        scan: &mut Option<DemandScan>,
        group_passes: Option<&[Option<u32>]>,
    ) -> bool {
        let next = self.needed.take().unwrap_or_else(|| self.eager(par, keys, live, scan));
        let (files, seeds, active) = (self.files, self.seeds, &mut self.active);
        let Some(input) = next.iter().zip(active.iter()).position(|(&new, &old)| new && !old) else {
            return false;
        };
        self.needed = Some(next);
        let at_read = group_passes.map_or_else(
            || {
                !files[input].grouped() || {
                    bald_resolve_extract_demand::as_needed_libraries_demanded_at_read(
                        par, keys, files, input, live, scan,
                    )
                }
            },
            |passes| !files[input].grouped() || passes[input] == Some(0),
        );
        apply_input(files, seeds, input, shadows, at_read);
        active[input] = true;
        true
    }
}
fn apply_input<'link, T: ExtractionInput<'link>>(
    files: &[T],
    seeds: &[FileSeed<'link, '_>],
    input: usize,
    shadows: &mut bald_resolve_extract_shadows::DsoShadows,
    at_read: bool,
) {
    let entries = seeds[input].codegen_shadows.iter().map(|(entry, _)| entry.key());
    if !at_read {
        let boundary = files.iter().rposition(|file| file.rank() == files[input].rank()).unwrap_or(input);
        shadows.activate_after_group(boundary, entries);
    } else {
        shadows.record_active(input);
        shadows.activate(input, entries);
    }
}
