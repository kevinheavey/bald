//! How long the layout of a script may take to settle.
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_script_sections::Sections;

/// The rounds that a script gets before it is refused.
///
/// A round gives one more value to the assignment or address that reads it, so a chain in which each
/// reads the one before needs a round for each. A script rarely needs more than a few, and one whose values
/// change for ever gets no layout.
#[cold]
pub fn most(script: &Sections, plans: &[ScriptSecPlan]) -> usize {
    let items = plans.iter().flat_map(|plan| &plan.items);
    let read = items.filter(|item| !matches!(item, ScriptItem::Input { .. })).count() + script.commands().len();
    // Both the address and the size of a section can wait for a round.
    32 + 2 * read
}
