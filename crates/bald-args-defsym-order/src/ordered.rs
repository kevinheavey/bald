use super::append_assignments;
use anyhow::Result;
use bald_script_expr::{Assign, AssignId};
use bald_script_sections::Sections;
use rustc_hash::FxHashSet;

/// Whether an expression reads another `--defsym`'s alias, as in
/// `--defsym heap=end --defsym top=heap+0x1000`. The direct route binds an
/// alias of a linker-made name or a COMMON only after layout.
fn reads_alias(state: &bald_args_state::ElfDynamicState, lld: bool) -> Result<bool> {
    if state.args.defsym_aliases.is_empty() {
        return Ok(false);
    }
    let aliases: FxHashSet<_> = state.args.defsym_aliases.iter().map(|(name, _)| name.as_bytes()).collect();
    for index in 0..state.defsym_exprs.len() {
        let (_, expr) = super::defsym(state, bald_args_state::DefsymKind::Expression, index, lld)?;
        let mut reads = Vec::new();
        expr.symbol_refs(&mut reads);
        if reads.iter().any(|name| aliases.contains(name)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Preserve sequential assignments when one name has multiple --defsym values
/// or one value reads another's alias.
/// Ordinary unique definitions keep the direct numeric and alias routes.
pub fn ordered_defsym_assignments(
    sections: &mut Option<Sections>,
    state: &mut bald_args_state::ElfDynamicState,
    relocatable: bool,
    lld: bool,
) -> Result<bool> {
    // A `-T` script's own assignment decides some names first.
    super::order_against_script(sections, state, relocatable, lld)?;
    if state.defsym_order.len() <= 1 {
        state.defsym_order.clear();
        return Ok(false);
    }
    let mut seen = rustc_hash::FxHashSet::default();
    seen.reserve(state.defsym_order.len());
    let repeated =
        state.defsym_order.iter().any(|&(kind, index)| !seen.insert(super::defsym_name(state, kind, index).as_str()));
    if !repeated && (relocatable || !reads_alias(state, lld)?) {
        state.defsym_order.clear();
        return Ok(false);
    }
    let mut assigns = Vec::with_capacity(state.defsym_order.len());
    for &(kind, index) in &state.defsym_order {
        let (name, expr) = super::defsym(state, kind, index, lld)?;
        assigns.push(Assign {
            wrapped_name: None,
            id: AssignId::from_u32(0),
            name: name.clone().into(),
            expr,
            overlay_boundary: false,
            provide: false,
            hidden: false,
        });
    }
    if relocatable && sections.is_none() {
        *sections = Some(Sections::from_parsed(Vec::new(), Vec::new(), Vec::new(), vec![], vec![], vec![]));
    }
    let names: Vec<_> = assigns.iter().map(|assign| assign.name.clone()).collect();
    let synthetic = append_assignments(sections, assigns);
    if lld && let Some(sections) = sections {
        // ld.lld declares every `--defsym` before it evaluates one.
        for name in names {
            sections.cli_defined.insert(name.as_bytes());
        }
    }
    state.args.defsyms.clear();
    state.args.defsym_aliases.clear();
    state.defsym_exprs.clear();
    state.defsym_order.clear();
    Ok(synthetic)
}
