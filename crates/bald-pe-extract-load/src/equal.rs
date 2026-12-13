use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_extract_types::ParsedCoff;
use bald_pe_extract_types::direct_object_key;
use rustc_hash::FxHashMap;
use std::{path::PathBuf, sync::Arc};

pub(super) fn reuse<'a>(
    paths: &[PathBuf],
    datas: &[&'a [u8]],
    slots: &[usize],
    equal: &FxHashMap<usize, usize>,
    cache: &mut FxHashMap<bald_pe_extract_types::ObjectKey, ParsedCoff<'a>>,
) -> Result<()> {
    let by_data: FxHashMap<_, _> = slots.iter().map(|&slot| (datas[slot].as_ptr() as usize, slot)).collect();
    let fresh = cache.is_empty();
    let mut last: Option<(usize, ParsedCoff<'a>)> = None;
    for (&data, &prototype) in equal {
        let (Some(&slot), Some(&first)) = (by_data.get(&data), by_data.get(&prototype)) else {
            continue;
        };
        if !fresh && cache.contains_key(&direct_object_key(slot)) {
            continue;
        }
        let name =
            |i: usize| bald_input_name::stable_input_name(&bald_input_file_name::of_path(&paths[i])).into_owned();
        if last.as_ref().is_none_or(|(slot, _)| *slot != first) {
            if let std::collections::hash_map::Entry::Vacant(entry) = cache.entry(direct_object_key(first)) {
                entry.insert(Arc::new(
                    CoffObject::parse(name(first), datas[first]).map_err(bald_error_core::Error::into_anyhow)?,
                ));
            }
            last = Some((first, cache.get(&direct_object_key(first)).unwrap().clone()));
        }
        let mut object = last.as_ref().unwrap().1.as_ref().clone();
        object.name = name(slot);
        object.data = datas[slot];
        cache.insert(direct_object_key(slot), Arc::new(object));
    }
    Ok(())
}
