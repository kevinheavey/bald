//! Who refers to each name in a full PE link, as the incremental record
//! keeps it (`bald_pe_incr_record`).

use bald_pe_incr_record_types::Inputs;
use rayon::prelude::*;

/// The hash `referenced` keys names by.
pub fn fx(name: &[u8]) -> u64 {
    use std::hash::BuildHasher;
    rustc_hash::FxBuildHasher.hash_one(name)
}
/// (hash (`fx`) of a name something refers to, referring object), sorted;
/// roots (entry point, exports, forced symbols, aliases) refer as object
/// `u32::MAX`. A collision only makes a name look more used.
/// Each name's users, by hash: (name, object), or `u32::MAX` for a root.
/// And, sorted, the names something refers to undefined, or roots.
pub fn referenced(par: &bald_par::Par, inputs: &Inputs<'_, '_>) -> (Vec<(u64, u32)>, Vec<u64>) {
    let p = inputs.prepared;
    let per_object: Vec<_> = par
        .iter(inputs.objects)
        .enumerate()
        .map(|(oi, object)| {
            let (mut keys, mut undefined) = (Vec::new(), Vec::new());
            for s in object.symbols.iter().filter(|s| bald_pe_incr_refs::policy::refers(object, s)) {
                let hash = fx(object.symbol_name(s));
                keys.push((hash, oi as u32));
                if s.section_number == 0 {
                    undefined.push(hash);
                }
            }
            keys.sort_unstable();
            keys.dedup();
            (keys, undefined)
        })
        .collect();
    let mut undefined: Vec<u64> = per_object.iter().flat_map(|(_, undefined)| undefined.iter().copied()).collect();
    let mut keys: Vec<(u64, u32)> = per_object.into_iter().flat_map(|(keys, _)| keys).collect();
    let roots = p
        .forced_symbols
        .iter()
        .copied()
        .chain(p.export_requests.iter().flat_map(|e| [e.name.as_slice(), e.target_name().as_slice()]))
        .chain(p.directive_aliases.iter().chain(&p.weak_aliases).flat_map(|&(a, b)| [a, b]))
        .chain(p.alternate_by_source.iter().chain(&p.coff_weak_by_source).flat_map(|(&a, &b)| [a, b]))
        .chain([inputs.entry.as_bytes()]);
    keys.extend(roots.map(|name| (fx(name), u32::MAX)));
    // A local import's pointer (`__imp_X` the link made, not an import's
    // slot) holds X's address, which a patch does not rewrite: X stays put.
    par.extend(
        &mut keys,
        (inputs.definitions.par_iter(par)).filter_map(|(name, def)| {
            let target = name.strip_prefix(b"__imp_")?;
            (def.source().is_none()
                && (inputs.import_thunks.get::<[u8]>(name) != Some(&def.rva))
                && !(inputs.import_slots).contains_key(target))
            .then(|| (fx(target), u32::MAX))
        }),
    );
    par.sort_unstable(&mut keys);
    keys.dedup();
    undefined.extend(keys.iter().filter(|key| key.1 == u32::MAX).map(|key| key.0));
    par.sort_unstable(&mut undefined);
    undefined.dedup();
    (keys, undefined)
}
