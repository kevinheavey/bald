//! What each object has in an array of initializers as the full link laid
//! it out, for a patch that lays the array out again.
use super::order_of;
use bald_elf_replace_state_words::{Array, Contribution};
use bald_input_cache_format::Loaded;
use bald_par::ParIteratorExt as _;
use rayon::prelude::*;

/// The lengths of `.init_array.1` to `.init_array.00200`, as compilers
/// write a priority. A section's name is on record by its length alone, and
/// one of another length (`.ctors`, `.ctors.65335`) may be anywhere among
/// the rest.
const PRIORITY: std::ops::RangeInclusive<usize> = b".init_array.1".len()..=b".init_array.00200".len();
const PLAIN: usize = b".init_array".len();

/// The objects' parts of `array` in turn, from the cache's record of each.
/// Together they are the whole array, or some input is not on record.
pub fn contributions(par: &bald_par::Par, loaded: &Loaded<'_>, array: &Array) -> Result<Vec<Contribution>, String> {
    const UNKNOWN: &str = "an initializer's place among the others is unknown";
    let entries: Vec<_> = loaded.index.values().collect();
    let of = |_: &bald_par::Par, entry: &&bald_input_cache_format::EntryView<'_>| {
        let Some(blob) = bald_input_cache_fingerprint::decode_patch_blob(entry.patch()) else {
            return Vec::new();
        };
        let within = |offset: u64| offset.checked_sub(array.area.offset()).filter(|&at| at < array.origin_size);
        let mut place = None;
        let mut parts = Vec::new();
        for (&input, &(offset, size)) in &blob.jobs {
            let Some(origin) = within(offset) else { continue };
            let place = match entry.seclens().get(input.index()).and_then(|length| length.get()) {
                Some(length) if PRIORITY.contains(&length) => Ok(None),
                Some(PLAIN) => place.get_or_insert_with(|| order_of(entry)).ok_or(UNKNOWN).map(Some),
                _ => Err(UNKNOWN),
            };
            parts.push(place.map(|place| (origin, Contribution { origin: Some(origin), size, place })));
        }
        parts
    };
    let parts = par.iter(&entries).map_par(of).flatten_iter().collect::<Result<Vec<_>, _>>();
    let mut parts = parts?;
    parts.sort_unstable_by_key(|&(origin, _)| origin);
    let mut end = 0;
    for &(origin, part) in &parts {
        if origin != end {
            return Err(UNKNOWN.into());
        }
        end += part.size;
    }
    if end != array.origin_size {
        return Err(UNKNOWN.into());
    }
    Ok(parts.into_iter().map(|(_, part)| part).collect())
}
