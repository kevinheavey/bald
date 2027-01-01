//! The hosted library runtime has no process vectors. Resolve actual
//! accesses in every consumer before redirecting them to glibc's vectors.
//! Use DefIds, so aliases work and an unrelated module named env is inert.
use super::{DefKind, Res, TyCtxt, Visitor, external_module, hir, intravisit, location};
use hir::def_id::DefId;
use rustc_span::sym;
use std::collections::HashMap;

struct Reads<'tcx> {
    tcx: TyCtxt<'tcx>,
    items: HashMap<DefId, String>,
}

impl<'tcx> Visitor<'tcx> for Reads<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: hir::HirId) {
        let tcx = self.tcx;
        if let Res::Def(kind, d) = path.res
            && !matches!(tcx.hir_node(id),hir::Node::Item(item) if matches!(item.kind,hir::ItemKind::Use(_)))
            && !matches!(tcx.hir_node(id), hir::Node::NestedUseTree(_))
        {
            if let Some(name) = self.items.get(&d) {
                let Some(last) = path.segments.last() else {
                    println!("process-input-block\tunresolved\t{name}");
                    return;
                };
                let span = path.span;
                // Preserve explicit type arguments, if any.
                let begin = location(tcx, span);
                let end = location(tcx, last.ident.span.shrink_to_hi());
                let via = path.segments.iter().any(|s| s.ident.name.as_str() == "rt_inputs");
                println!("process-input\t{begin}\t{end}\t{name}\t{via}");
            } else if matches!(kind, DefKind::Fn | DefKind::Static { .. }) && tcx.is_foreign_item(d) {
                let name = tcx.codegen_fn_attrs(d).symbol_name.unwrap_or_else(|| tcx.item_name(d));
                if matches!(
                    name.as_str(),
                    "putenv" | "unsetenv" | "setenv" | "clearenv" | "environ" | "__environ" | "_environ"
                ) {
                    println!("process-input-block\t{}\t{name}", location(tcx, path.span));
                }
            }
        }
        intravisit::walk_path(self, path);
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    let mut items = HashMap::new();
    if let Some(root) = tcx.get_diagnostic_item(sym::HashMap) {
        let Some(module) = external_module(tcx, root.krate.as_def_id(), "env") else {
            println!("process-input-block\tstd\tmissing env");
            return;
        };
        for item in tcx.module_children(module) {
            if item.vis.is_public()
                && let Res::Def(DefKind::Fn | DefKind::Struct, id) = item.res
                && matches!(
                    item.ident.name.as_str(),
                    "args"
                        | "args_os"
                        | "Args"
                        | "ArgsOs"
                        | "vars"
                        | "vars_os"
                        | "Vars"
                        | "VarsOs"
                        | "var"
                        | "var_os"
                        | "temp_dir"
                        | "home_dir"
                        | "set_var"
                        | "remove_var"
                )
            {
                items.insert(id, item.ident.name.to_string());
            }
        }
        if items.len() != 14 {
            println!("process-input-block\tstd\tunrecognized process interface");
            return;
        }
    }
    tcx.hir_walk_toplevel_module(&mut Reads { tcx, items });
    println!("process-input-complete");
}
