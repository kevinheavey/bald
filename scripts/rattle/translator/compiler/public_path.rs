use super::*;
use hir::def_id::DefId;
use std::collections::HashSet;
use std::collections::VecDeque;

// A definition can live in a private module and be re-exported publicly.
// Use an actual visible path to the exact definition.
pub(super) fn visible(tcx: TyCtxt<'_>, target: DefId) -> Option<String> {
    if target.is_local() || tcx.generics_of(target).count() != 0 {
        return None;
    }
    let mut visit = VecDeque::from([(target.krate.as_def_id(), String::new())]);
    let mut seen = HashSet::new();
    while let Some((module, prefix)) = visit.pop_front() {
        if !seen.insert(module) {
            continue;
        }
        for entry in tcx.module_children(module) {
            let Res::Def(kind, id) = entry.res else { continue };
            if id.krate != target.krate || !entry.vis.is_public() {
                continue;
            }
            let name = entry.ident.name;
            if id == target {
                return Some(format!("{prefix}::{name}"));
            }
            if kind == DefKind::Mod {
                visit.push_back((id, format!("{prefix}::{name}")));
            }
        }
    }
    None
}
