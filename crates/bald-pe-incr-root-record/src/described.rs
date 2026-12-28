//! Definitions that other objects' debug records describe.
//!
//! A weak definition's records refer to it by its weak name, so when another
//! object's definition overrides it, its procedure, lines and frames in the
//! PDB get that one's address, as lld-link writes them. No patch may leave
//! that address to a jump: the records of an unchanged object stay as they are.
use crate::Inputs;
use bald_coff::CoffObject;
use bald_coff_types::SymbolId;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

pub(crate) fn names<'r>(par: &bald_par::Par, inputs: &Inputs<'r, '_>) -> Vec<&'r [u8]> {
    let p = inputs.prepared;
    if !p.debug_plan.as_ref().is_some_and(bald_pe_write_plan::DebugPlan::has_pdb) {
        return Vec::new();
    }
    let address = |name: &[u8]| inputs.definitions.get(name).map(|def| def.rva);
    let symbols = &p.symbols;
    let weak =
        symbols.weak_aliases.iter().copied().chain(symbols.coff_weak_by_source.iter().map(|(&from, &to)| (from, to)));
    let overridden: FxHashSet<&[u8]> = weak
        .filter(|&(from, to)| address(from).is_some_and(|rva| address(to) != Some(rva)))
        .map(|(from, _)| from)
        .collect();
    if overridden.is_empty() {
        return Vec::new();
    }
    let providers = |(owner, object): (usize, &'r CoffObject<'_>)| {
        let provider = |index: usize| {
            object.weak_fallback_index(SymbolId::from_usize_unchecked(index))?;
            let name = object.symbol_name(&object.symbols.at(index));
            let (provider, symbol) = overridden.contains(name).then(|| inputs.definitions.get(name))??.source()?;
            let provider = (provider != owner).then(|| &inputs.objects[provider])?;
            Some((index, provider.symbol_name(&provider.symbols.at(symbol))))
        };
        let mut weak: Vec<_> = (0..object.symbols.len()).filter_map(provider).collect();
        if !weak.is_empty() {
            let debug = (0..object.sections.len()).filter(|&si| object.section_name_at(si).starts_with(b".debug$"));
            let described: FxHashSet<_> = debug.flat_map(|si| object.relocs(si)).map(|r| r.symbol.index()).collect();
            weak.retain(|(index, _)| described.contains(index));
        }
        weak.into_iter().map(|(_, name)| name)
    };
    par.iter(inputs.objects).enumerate().flat_map_iter(providers).collect()
}
