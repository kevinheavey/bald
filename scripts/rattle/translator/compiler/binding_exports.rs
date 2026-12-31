//! Public imports may not appear in the consumer's MIR. Inspect each
//! resolved namespace, including unused items and nested imports.
use super::{
    DefKind, Res, TyCtxt,
    binding_records::record,
    bindings::{alias, constant, modules},
    hir::def_id::{CRATE_DEF_ID, CrateNum, DefId},
};
use rustc_middle::middle::resolve::{ModChild, Reexport};
use std::collections::{BTreeSet, HashSet};

fn named(
    tcx: TyCtxt<'_>,
    supplier: CrateNum,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
    module: &str,
    child: &ModChild,
) -> Option<String> {
    let Res::Def(kind, id) = child.res else { return None };
    if !matches!(child.reexport_chain.first(),Some(Reexport::Single(import)) if import.is_local()) {
        return None;
    }
    if kind == DefKind::Mod && id == supplier.as_def_id() {
        return Some(format!("provider-module\t{module}\t{}", child.ident.name));
    }
    if !names.contains(&id) {
        return None;
    }
    let name = tcx.item_name(id);
    let path = if id.krate == supplier { modules(tcx, id)? } else { String::new() };
    let evidence = match kind {
        DefKind::TyAlias | DefKind::Enum => alias(tcx, supplier, id)?,
        DefKind::Const if id.krate == supplier => constant(tcx, id)?,
        DefKind::Struct if id.krate == supplier && !tcx.adt_def(id).repr().packed() => record(tcx, id, names, result)?,
        // A fixed foreign declaration must already have been checked
        // at an actual call. Never use a public import as a call site.
        DefKind::Fn if id.krate == supplier => {
            let prefix = format!("function\t{path}\t{name}\t");
            result.range(prefix.clone()..).next()?.strip_prefix(&prefix)?;
            return Some(format!("export\t{module}\t{}\tfunction\t{path}\t{name}", child.ident.name));
        }
        _ => return None,
    };
    let (tag, _) = evidence.split_once('\t')?;
    let export = format!("export\t{module}\t{}\t{tag}\t{path}\t{name}", child.ident.name);
    result.insert(evidence);
    Some(export)
}

pub(super) fn inspect(tcx: TyCtxt<'_>, supplier: CrateNum, names: &HashSet<DefId>, result: &mut BTreeSet<String>) {
    let modules = tcx.hir_free_items().filter_map(|item| {
        let id = item.owner_id.def_id;
        (tcx.def_kind(id) == DefKind::Mod).then_some(id)
    });
    for module in std::iter::once(CRATE_DEF_ID).chain(modules) {
        let path = tcx.def_path_str(module);
        for child in tcx.module_children_local(module) {
            if !child.vis.is_public() {
                continue;
            }
            // core::ffi names reached through the provider can retain
            // their original DefId even when the import is renamed.
            if child.res.opt_def_id().is_some_and(|id| id.krate == supplier)
                || child.reexport_chain.iter().any(|r| r.id().is_some_and(|id| id.krate == supplier))
            {
                let item = named(tcx, supplier, names, result, &path, child);
                result.insert(item.unwrap_or_else(|| "unsupported\tpublic re-export of the binding provider".into()));
            }
        }
    }
}
