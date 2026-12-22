//! Which descriptions GNU ld drops for holding nothing before its final walk.
use bald_layout_script_types::{LinkerMade, ScriptItem, ScriptSecPlan};

/// Whether an input section, or a generated one that this link made, stands
/// in the description: a pattern that could only have claimed a generated
/// section no one made (`*(.note*)` without a build ID) holds nothing.
pub fn described_input(plan: Option<&ScriptSecPlan>, made: &[LinkerMade]) -> bool {
    plan.is_some_and(|plan| {
        plan.items.iter().any(|item| {
            matches!(item, ScriptItem::Input { .. })
                || matches!(item, ScriptItem::Synthetic { name }
                    if made.iter().any(|m| m.name == *name && m.size != 0))
        })
    })
}

/// Whether an empty GNU output leaves the load addresses after it alone.
///
/// An overlay's AT stands for all its members, whatever its first holds.
/// Without one, a dropped first member (`lead`: whether it has an AT, and an
/// `AT>`) returns the load address to `.`; a pattern for a generated section
/// keeps it. Elsewhere only an addressed description (`addressed`) is dropped
/// early enough for its AT to give the next section no load address.
pub fn drops_load(
    plan: Option<&ScriptSecPlan>,
    made: &[LinkerMade],
    lead: Option<(bool, bool)>,
    addressed: bool,
) -> bool {
    let generated = |plan: &ScriptSecPlan| plan.items.iter().any(|item| matches!(item, ScriptItem::Synthetic { .. }));
    !described_input(plan, made)
        && lead.map_or(addressed, |(at, region)| !region && (at || !plan.is_some_and(generated)))
}
