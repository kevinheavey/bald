//! Which names the native objects of an LTO link refer to from code the link
//! keeps. Apple's ld strips dead native code before LTO as well as after it,
//! so what only dead native code calls is neither optimized nor compiled.
use anyhow::Result;
use bald_llvm_lto::Session;
use bald_macho_ids::{AtomId, InputSymbolId};
use bald_macho_input::MachoObject;
use bald_macho_live::roots::Globals;
use bald_macho_load_types::{LoadRequest, LoadedState};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// The names live native code refers to, or none when every reference
/// counts: a relocatable output, one whose link comes later, or one that
/// exports every global.
pub fn live_references<'a>(
    par: &bald_par::Par,
    state: &'a LoadedState<'_>,
    natives: usize,
    request: &LoadRequest<'_, '_>,
    roots: &[&[u8]],
    generated_uses: &FxHashSet<Vec<u8>>,
    lto: &Session,
) -> Result<Option<FxHashSet<&'a [u8]>>> {
    let (options, common) = (request.options, request.common);
    let adapter = bald_macho_lto_settings::settings(options)?.adapter;
    let exports_globals = common.shared || options.bundle || options.export_dynamic;
    let listed = options.exported_symbols.is_some() || options.unexported_symbols.is_some();
    if common.relocatable || adapter.index_only.enabled() || adapter.emit_llvm || (exports_globals && !listed) {
        return Ok(None);
    }
    let exported_patterns = options.exported_symbols.as_deref().map(bald_symbol_pattern::bytes::PatternSet::new);
    let unexported_patterns = options.unexported_symbols.as_deref().map(bald_symbol_pattern::bytes::PatternSet::new);
    let exported = |name: &[u8]| {
        exported_patterns.as_ref().is_none_or(|patterns| patterns.matches(name))
            && !unexported_patterns.as_ref().is_some_and(|patterns| patterns.matches(name))
    };
    let mut names: FxHashSet<&[u8]> = roots.iter().copied().collect();
    names.extend(generated_uses.iter().map(Vec::as_slice));
    for module in &state.bitcode {
        names.extend(module.metadata(lto)?.symbols.iter().map(|(name, _)| name.as_slice()));
        names.extend(bald_llvm_assembly_symbols::assembly_symbols(module.bytes()).into_iter().map(|(name, _)| name));
    }
    let globals = Globals {
        all: false,
        exported: (listed && (exports_globals || exported_patterns.is_some())).then_some(&exported as _),
        auto_hidden: exported_patterns.is_some(),
    };
    referenced(par, &state.objects[..natives], &names, globals).map(Some)
}

/// The external names `natives` leave undefined, or lost to a weak bitcode
/// definition, that live code refers to. `roots` holds every name anything
/// but a native object refers to: a definition of one is live.
fn referenced<'a>(
    par: &bald_par::Par,
    natives: &'a [MachoObject<'_>],
    roots: &FxHashSet<&[u8]>,
    globals: Globals<'_>,
) -> Result<FxHashSet<&'a [u8]>> {
    // Splitting rewrites an object's sections, and the final link splits these
    // again under its own options: split copies.
    let mut objects = par
        .iter(natives)
        .map(|native| {
            let mut object = bald_macho_input::parse_bytes(native.name.clone(), native.data)
                .map_err(bald_error_core::Error::into_anyhow)?;
            object.lto_weak_losers.clone_from(&native.lto_weak_losers);
            Ok(object)
        })
        .collect::<Result<Vec<_>>>()?;
    // A name no relocation uses may still ask for its definition.
    let unused: Vec<FxHashSet<usize>> = par
        .iter(&objects)
        .map(|object| {
            let used: FxHashSet<usize> = (object.sections.iter().flat_map(|section| &section.relocs))
                .filter(|reloc| reloc.is_extern())
                .map(|reloc| reloc.symbolnum() as usize)
                .collect();
            (0..object.symbols.len()).filter(|index| !used.contains(index)).collect()
        })
        .collect();
    bald_macho_atoms::split_atoms(par, &mut objects);
    let (names, object_names) = bald_macho_live_state::index::names(&objects);
    let mut edges = bald_macho_live::unwind_edges(par, &objects);
    edges.add_representatives(&bald_macho_coalesce::weak_folds(par, &objects, &names, &object_names).folds);
    // A root counts as referenced: ask only for those a native object defines.
    let defined: FxHashSet<&[u8]> = (natives.iter())
        .flat_map(|object| {
            (object.symbols.iter().enumerate())
                .filter(|(index, symbol)| {
                    !symbol.is_stab() && symbol.is_ext() && !symbol.is_undef() && !object.is_lto_weak_loser(*index)
                })
                .map(|(_, symbol)| object.sym_name(symbol))
        })
        .filter(|name| roots.contains(name))
        .collect();
    let candidates: Vec<&[u8]> = defined.into_iter().collect();
    let live = bald_macho_live::compute_rooted(
        par,
        &objects,
        &candidates,
        globals,
        (&names, &object_names),
        edges,
        false,
        &[],
    );
    let mut found = FxHashSet::default();
    for (object_index, object) in objects.iter().enumerate() {
        for (index, symbol) in object.symbols.iter().enumerate() {
            let loser = object.is_lto_weak_loser(index);
            if symbol.is_stab() || !symbol.is_ext() || !(symbol.is_undef() || loser) {
                continue;
            }
            let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, index));
            // A local label can keep a losing copy, whose name goes to bitcode.
            let kept = loser
                && live.get(AtomId::from_indices_unchecked(object_index, object.sym_sect[index].index()))
                    != Some(false);
            if kept || live.name_is_referenced(name) || (!loser && unused[object_index].contains(&index)) {
                let native = &natives[object_index];
                found.insert(native.sym_name(&native.symbols[index]));
            }
        }
    }
    Ok(found)
}
