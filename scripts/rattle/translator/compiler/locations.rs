//! Compare local #[track_caller] references by definition and source
//! position. Source spelling alone misses aliases and confuses unrelated
//! functions with the same name.
use super::*;

struct Sites<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx TypeckResults<'tcx>,
    owner: LocalDefId,
}

// A bracket rewritten to a call makes the inherited track_caller
// visible to HIR for the first time. Keep the full observation. Only
// the slice pass can discharge it, with the exact checked definition.
pub fn accessor(tcx: TyCtxt<'_>, def: hir::def_id::DefId) -> String {
    match tcx.item_name(def).as_str() {
        "__bald_row_index" | "__bald_row_index_mut" => format!("\taccessor:{:?}", tcx.def_path_hash(def)),
        _ => String::new(),
    }
}

fn position(tcx: TyCtxt<'_>, span: Span) -> String {
    let point = tcx.sess.source_map().lookup_char_pos(span.source_callsite().lo());
    format!("{}:{}:{}", point.file.name.prefer_local_unconditionally(), point.line, point.col.0)
}

impl<'tcx> Visitor<'tcx> for Sites<'tcx> {
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        if let hir::PatKind::Binding(_, _, binding, _) = p.kind
            && binding.name.as_str() == "caller"
        {
            println!("caller_local\t{}", location(self.tcx, binding.span));
        }
        intravisit::walk_pat(self, p);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        let target = match &e.kind {
            ExprKind::Path(q) => match self.types.qpath_res(q, e.hir_id) {
                Res::Local(_) => {
                    if let hir::QPath::Resolved(None, path) = q
                        && let [part] = path.segments
                        && part.ident.name.as_str() == "caller"
                    {
                        println!("caller_local\t{}", location(tcx, part.ident.span));
                    }
                    None
                }
                Res::Def(DefKind::Fn | DefKind::AssocFn, def) => Some(("path", def)),
                _ => None,
            },
            ExprKind::MethodCall(..) => self.types.type_dependent_def_id(e.hir_id).map(|def| ("method", def)),
            ExprKind::Call(f, _) => match self.types.expr_ty(f).kind() {
                ty::FnDef(def, _) => Some(("call", *def)),
                _ => None,
            },
            _ => None,
        };
        if let Some((form, def)) = target
            && matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        {
            // The same token can be a binding and a function in separate
            // expansions of a macro. Do not mask a nonlocal use.
            if tcx.item_name(def).as_str() == "caller" {
                println!("caller_function\t{}", location(tcx, e.span));
            }
            if def.is_local() && ty::InstanceKind::Item(def).requires_caller_location(tcx) {
                println!(
                    "tracked_reference\t{form}\t{}\t{}\t{}\t{}{}",
                    tcx.def_path_str(self.owner),
                    tcx.def_path_str(def),
                    position(tcx, tcx.def_span(def)),
                    position(tcx, e.span),
                    accessor(tcx, def)
                );
            }
        }
        intravisit::walk_expr(self, e);
    }
}

pub fn inspect(tcx: TyCtxt<'_>) {
    for owner in tcx.hir_body_owners() {
        let mut sites = Sites { tcx, types: tcx.typeck(owner), owner };
        sites.visit_body(tcx.hir_body_owned_by(owner));
    }
    println!("locations-complete");
}
