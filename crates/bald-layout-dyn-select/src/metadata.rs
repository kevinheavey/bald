use crate::EffectiveDynamic;
use bald_dso_first_definition::mention::FirstMentions;
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_layout_dyn_common::undefined;
use bald_resolve_types::{Definition, DynamicSource, Global, Resolution};
use rustc_hash::FxHashMap;
#[expect(clippy::too_many_arguments, reason = "the import tables and the Par the judging runs on")]
pub(super) fn effective_dynamic(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    import_order: &[GlobalId],
    naked_dynamic_imports: &[GlobalId],
    // Whether they are in an order of loading that differs from the one in which names were bound.
    (retained_dsos, reordered): (&[DsoId], bool),
    options: crate::SelectionOptions<'_>,
) -> FxHashMap<GlobalId, EffectiveDynamic> {
    use rayon::prelude::*;
    // Each import's metadata is its own; judge them in parallel and insert in
    // import order, so the map is built as a walk would build it.
    let mut seen = vec![0u64; resolution.globals.len().div_ceil(64)];
    let mut first = |global: &GlobalId| {
        let (word, bit) = (&mut seen[global.index() / 64], 1 << (global.index() % 64));
        let new = *word & bit == 0;
        *word |= bit;
        new
    };
    let imports: Vec<GlobalId> =
        import_order.iter().chain(naked_dynamic_imports).copied().filter(|global| first(global)).collect();
    let retained: Vec<_> = retained_dsos.iter().map(|id| &dsos[id.index()]).collect();
    let mentions = FirstMentions::new(par, retained, imports.len(), !options.lld);
    // The flag marks an LLD import that no library defines.
    let mut judged: Vec<(Option<EffectiveDynamic>, bool)> = (par.iter(&imports))
        .with_min_len(256)
        .map(|&global_index| {
            let global = &resolution.globals[global_index.index()];
            if !matches!(global.def, Definition::Dynamic { .. } | Definition::WeakUndef | Definition::DeferredUndef) {
                return (None, false);
            }
            let original = original_metadata(global);
            // LLD binds a weak reference once: one whose library was dropped
            // stays undefined rather than bind a later library's definition.
            let demoted = options.lld
                && matches!(global.def, Definition::WeakUndef)
                && resolution.discarded_dynamic_sizes.contains_key(&global_index);
            let (source, sym_type, size) = if demoted {
                (DynamicSource::UNRESOLVED, global.unresolved_type(), 0)
            } else {
                let (skipped, searched) = retained_dsos.split_at(mentions.skip(global.name()));
                // Only the library the import is bound to counts wherever it is.
                let bound = matches!(global.def, Definition::Dynamic { source, .. }
                    if source.dso().is_some_and(|id| skipped.contains(&id)));
                let searched = if bound { retained_dsos } else { searched };
                let first = (reordered && matches!(global.def, Definition::Dynamic { .. }))
                    .then(|| {
                        let loaded = searched.iter().map(|&id| (id, &dsos[id.index()]));
                        bald_dynamic::first_definition(loaded, global.name())
                    })
                    .flatten();
                match first {
                    Some((dso, symbol)) => (DynamicSource::provider(dso), symbol.import_type(), symbol.size),
                    None => bald_dso_selection_policy::selected_metadata(dsos, global, searched, options.lld),
                }
            };
            let mut selected = EffectiveDynamic { source, sym_type, size };
            let mut undefined = false;
            if options.lld && selected.source.dso().is_none() {
                match undefined::provided_type(dsos, global) {
                    Some(sym_type) => selected.sym_type = sym_type,
                    None => undefined = true,
                }
            }
            ((selected != original).then_some(selected), undefined)
        })
        .collect();
    let undefined: Vec<GlobalId> =
        imports.iter().zip(&judged).filter(|(_, judged)| judged.1).map(|(&id, _)| id).collect();
    let declared = undefined::declared_types(files, dsos, resolution, &undefined, options.order.ranks);
    let mut declared = declared.into_iter().peekable();
    for (&id, judged) in imports.iter().zip(&mut judged) {
        let Some((_, sym_type)) = declared.next_if(|&(next, _)| next == id) else { continue };
        let selected = EffectiveDynamic { source: DynamicSource::UNRESOLVED, sym_type, size: 0 };
        judged.0 = (selected != original_metadata(&resolution.globals[id.index()])).then_some(selected);
    }
    let mut effective = FxHashMap::default();
    for (global_index, (selected, _)) in imports.into_iter().zip(judged) {
        if let Some(selected) = selected {
            effective.insert(global_index, selected);
        }
    }
    effective
}
#[expect(clippy::wildcard_enum_match_arm)]
fn original_metadata(global: &Global) -> EffectiveDynamic {
    match global.def {
        Definition::Dynamic { source, sym_type, size, .. } => EffectiveDynamic { source, sym_type, size },
        Definition::WeakUndef | Definition::DeferredUndef => {
            EffectiveDynamic { source: DynamicSource::UNRESOLVED, sym_type: global.unresolved_type(), size: 0 }
        }
        _ => unreachable!(),
    }
}
