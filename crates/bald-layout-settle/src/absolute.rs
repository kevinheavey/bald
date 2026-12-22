//! Ambiguous GNU unaligned words need the previous placement's residues.
use bald_layout_types::Layout;
use std::sync::Arc;

pub(super) fn addresses(layout: &Layout<'_>) -> Option<Arc<[u64]>> {
    layout.dynamic.info.as_ref().filter(|info| info.layout.address_dependent.any())?;
    let word = layout.target.arch.word_size();
    Some(layout.sections.outsecs.iter().map(|section| section.addr % word).collect())
}

/// Whether `layout`, counted from `hint`, would count the same from where it
/// put its sections (`found`). A first layout has no hint and counts as if
/// every section started on a word boundary, which those that matter mostly
/// do: laying out again would change nothing.
pub(super) fn fits(layout: &Layout<'_>, found: &Option<Arc<[u64]>>, hint: &Option<Arc<[u64]>>) -> bool {
    match (found, hint) {
        (Some(found), None) => {
            layout.dynamic.info.as_ref().is_some_and(|info| info.layout.address_dependent.holds_at(found))
        }
        (found, hint) => found == hint,
    }
}
