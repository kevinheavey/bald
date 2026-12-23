//! Cache lazy symbol counts and parse-time lookup metadata once.
use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazySym};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use rayon::prelude::*;

/// Return the first mismatched lazy input before building a table that
/// would silently truncate one column. Eager summaries need no metadata.
///
/// ```compile_fail,E0432
/// use bald_resolve_extract_members::metadata::collect_lazy_metadata;
/// ```
pub fn try_collect_lazy_metadata<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    files: &[T],
    pre: Option<&PreParsed<'link>>,
) -> Result<Vec<(&'link [GsymMeta], usize)>, usize> {
    // Keep the indexed parallel collect. Only malformed inputs touch the atomic.
    let mismatch = std::sync::atomic::AtomicUsize::new(usize::MAX);
    // Counting each member's definitions walks every lazy symbol,
    // so count them in parallel.
    let collected = par
        .iter(files)
        .enumerate()
        .map(|(index, file)| {
            let ExtractionView::Summary { syms, meta, lazy: true, .. } = file.extraction_view() else {
                return (&[][..], 0);
            };
            if syms.len() != meta.len() {
                mismatch.fetch_min(index, std::sync::atomic::Ordering::Relaxed);
                return (&[][..], 0);
            }
            // Classify rows as the table build does, or its slots run short.
            let kind = |row| bald_input_types::LazyKind::of(syms, meta, row);
            let definition_count = (0..syms.len()).filter(|&row| kind(row).is_some_and(|k| k.is_definition())).count();
            if let Some(parsed) = pre {
                parsed.remember_globals(index, meta);
            }
            (meta, definition_count)
        })
        .collect();
    match mismatch.into_inner() {
        usize::MAX => Ok(collected),
        index => Err(index),
    }
}

/// Ambiguous compact providers retain the conservative replay path.
pub fn conditional_definitions(selected: &[bool], shadows: &bald_resolve_extract_shadows::DsoShadows) -> bool {
    shadows.selected_conditional_provider(selected)
}

/// A selected earlier provider can be removed only by a real reference after its conditional DSO.
pub fn later_conditional_reference<'link, T: ExtractionInput<'link>>(
    files: &[T],
    seeds: &[bald_resolve_extract_seed_inputs::FileSeed<'link, '_>],
    selected: (&[bool], &[usize]),
    resolved: &super::ResolvedMembers<'_, 'link, '_>,
    shadows: &bald_resolve_extract_shadows::DsoShadows,
) -> bool {
    shadows.selected_later_boundary(selected.0).is_some_and(|boundary| {
        let eager =
            seeds.iter().enumerate().filter(|(file, seed)| *file > boundary && !seed.dso).flat_map(|(file, seed)| {
                seed.queue()
                    .iter()
                    .filter(|entry| !entry.local && !entry.upgrade_common && !entry.blocked)
                    .map(move |entry| (file, entry.entry.key()))
            });
        let members = selected.1.iter().copied().filter(|&file| file > boundary).flat_map(|file| {
            let (syms, meta) = match files[file].extraction_view() {
                ExtractionView::Summary { syms, meta, lazy: true, .. } => (syms.rows(), meta),
                ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => {
                    (&[][..], &[][..])
                }
            };
            syms.iter().zip(resolved.member(file)).enumerate().filter_map(move |(index, (symbol, entry))| {
                (matches!(symbol, LazySym::StrongUndef(_))
                    && meta.get(index).is_none_or(|m| m.flags & GsymMeta::LOCAL_REFERENCE == 0))
                .then(|| entry.map(|entry| (file, entry.key())))
                .flatten()
            })
        });
        eager.chain(members).any(|(file, key)| shadows.later_selected_reference(selected.0, key, file))
    })
}

/// Keep only members already extracted when a conditional library is first read.
pub fn live_before_library<'link, T: ExtractionInput<'link>>(
    files: &[T],
    live: &[bool],
    chosen: &bald_resolve_extract_chosen::Chosen<'_>,
    lazy: &bald_resolve_lazy_table::LazyTable,
    input: usize,
) -> Vec<bool> {
    let visits = chosen.visits().expect("conditional library chronology requires an ordered GNU drain");
    let at = lazy.order().read(input);
    live.iter()
        .enumerate()
        .map(|(file, &live)| {
            live && (!matches!(files[file].extraction_view(), ExtractionView::Summary { lazy: true, .. })
                || visits[file] <= at)
        })
        .collect()
}

/// The selected members in order, and the name key that drew each in, if recorded.
type Drawn<'s> = (&'s [usize], Option<&'s [(usize, usize)]>);
/// Whether a selected member may lose its extraction to shadows added since
/// the selection was extracted. Activation only adds shadows, and a member
/// drawn in by a name that is not newly shadowed is drawn in again at the
/// same point; one with no recorded trigger counts any newly shadowed name.
pub fn newly_shadowed<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    files: &[T],
    (selected, triggers): Drawn<'_>,
    resolved: &super::ResolvedMembers<'_, 'link, '_>,
    lazy: &bald_resolve_lazy_table::LazyTable,
    (before, after): (&bald_resolve_extract_shadows::DsoShadows, &bald_resolve_extract_shadows::DsoShadows),
) -> bool {
    let mut trigger = vec![usize::MAX; if triggers.is_some() { files.len() } else { 0 }];
    for &(member, key) in triggers.unwrap_or_default() {
        trigger[member] = key;
    }
    par.iter(selected).any(|&member| {
        let ExtractionView::Summary { syms, lazy: true, .. } = files[member].extraction_view() else {
            return false;
        };
        let mut hidden = syms.iter().zip(resolved.member(member)).filter_map(|(symbol, entry)| {
            let entry =
                entry.filter(|_| matches!(symbol, LazySym::Def(_) | LazySym::StrongDef(_) | LazySym::Common(_)))?;
            (after.shared_before_member(entry, member, lazy) && !before.shared_before_member(entry, member, lazy))
                .then_some(entry.key())
        });
        let key = trigger.get(member).copied().unwrap_or(usize::MAX);
        let drawn = key != usize::MAX && resolved.member(member).iter().flatten().any(|entry| entry.key() == key);
        if drawn { hidden.any(|hidden| hidden == key) } else { hidden.next().is_some() }
    })
}
