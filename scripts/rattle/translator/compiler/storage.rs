//! Recognize a private static containing an *initialized* function
//! pointer. Inspect the Rust constant itself, not a constructor spelling.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};

fn cell<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<ty::Ty<'tcx>> {
    if !matches!(tcx.def_kind(id), DefKind::Static { mutability: hir::Mutability::Not, .. }) {
        return None;
    }
    let ty::Adt(outer, args) = tcx.type_of(id).instantiate_identity().skip_norm_wip().kind() else { return None };
    if !outer.is_struct()
        || !outer.repr().transparent()
        || args.len() != 1
        || !matches!(args[0].kind(),ty::GenericArgKind::Type(t) if matches!(t.kind(),ty::FnPtr(..)))
    {
        return None;
    }
    let [field] = outer.non_enum_variant().fields.raw.as_slice() else { return None };
    let ty::Adt(cell, stored) = tcx.type_of(field.did).instantiate(tcx, args).skip_norm_wip().kind() else {
        return None;
    };
    if Some(cell.did()) != tcx.lang_items().unsafe_cell_type() {
        return None;
    }
    let ty::Adt(uninit, item) = stored.type_at(0).kind() else { return None };
    (Some(uninit.did()) == tcx.lang_items().maybe_uninit() && item.type_at(0) == args.type_at(0))
        .then(|| args.type_at(0))
}

fn initialized(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<String> {
    let id = owner.to_def_id();
    let expected = cell(tcx, id)?;
    let expr = tcx.hir_body_owned_by(owner).value;
    let ExprKind::Call(_, [arg]) = expr.kind else { return None };
    let ExprKind::Path(ref path) = arg.kind else { return None };
    let ck = tcx.typeck(owner);
    let Res::Def(DefKind::Fn, f) = ck.qpath_res(path, arg.hir_id) else { return None };
    if arg.span.from_expansion() || expr.span.from_expansion() || ck.expr_ty_adjusted(arg) != expected {
        return None;
    }
    let value = tcx.eval_static_initializer(id).ok()?.inner();
    let size = tcx.data_layout.pointer_size();
    if value.size() != size || size.bytes() != 8 || value.align.bytes() != 8 {
        return None;
    }
    let Scalar::Ptr(pointer, _) = value.read_scalar(&tcx, (0usize..8).into(), true).ok()? else { return None };
    let (provenance, offset) = pointer.into_raw_parts();
    if offset.bytes() != 0 {
        return None;
    }
    let GlobalAlloc::Function { instance } = tcx.global_alloc(provenance.alloc_id()) else { return None };
    if instance.def_id() != f || !instance.args.is_empty() {
        return None;
    }
    Some(format!("{}\t{}", location(tcx, arg.span), tcx.def_path_str(f)))
}

// A mutable static has no implicit synchronization. Only record direct
// address formation. A value read, projection or other escape must stop
// the rewrite, even if probing the generated Rust would happen to pass.
fn address<'tcx>(tcx: TyCtxt<'tcx>, e: &hir::Expr<'tcx>) -> Option<(Span, &'static str, &'static str)> {
    let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
    let ExprKind::AddrOf(rustc_ast::BorrowKind::Raw, mutability, inner) = parent.kind else { return None };
    if inner.hir_id != e.hir_id || e.span.from_expansion() {
        return None;
    }
    let (kind, name) = if mutability == hir::Mutability::Mut { ("mut", "addr_of_mut") } else { ("const", "addr_of") };
    if !parent.span.from_expansion() {
        return Some((parent.span, kind, "raw"));
    }
    let expansion = parent.span.ctxt().outer_expn_data();
    let def = expansion.macro_def_id?;
    if def.krate != tcx.lang_items().unsafe_cell_type()?.krate
        || tcx.item_name(def).as_str() != name
        || expansion.call_site.from_expansion()
    {
        return None;
    }
    Some((expansion.call_site, kind, name))
}

pub struct Inspect;
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut selected = std::collections::HashSet::new();
        let mut mutable = std::collections::HashSet::new();
        let mut layouts = std::collections::HashSet::new();
        for owner in tcx.hir_body_owners() {
            let key = owner.to_def_id();
            if matches!(tcx.def_kind(key), DefKind::Static { mutability: hir::Mutability::Mut, .. })
                && let Some(span) = tcx.def_ident_span(key)
            {
                mutable.insert(key);
                let reachable = tcx.effective_visibilities(()).is_reachable(owner);
                println!("mutable_static\t{}\t{reachable}", location(tcx, span));
            }
            if let Some((field, at, span)) = checked_layout(tcx, owner) {
                layouts.insert(owner.to_def_id());
                println!("checked_layout\t{}\t{field}\t{}", location(tcx, span), location(tcx, at));
            }
            if let Some(evidence) = initialized(tcx, owner) {
                let key = owner.to_def_id();
                selected.insert(key);
                println!("typed_static\t{}\t{evidence}", location(tcx, tcx.def_ident_span(key).unwrap()));
            }
        }
        if !selected.is_empty() || !layouts.is_empty() || !mutable.is_empty() {
            struct Uses<'a, 'tcx> {
                tcx: TyCtxt<'tcx>,
                mutable: &'a std::collections::HashSet<DefId>,
                layouts: &'a std::collections::HashSet<DefId>,
                selected: &'a std::collections::HashSet<DefId>,
                ck: &'tcx TypeckResults<'tcx>,
            }
            impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
                fn visit_pat_expr(&mut self, e: &'tcx hir::PatExpr<'tcx>) {
                    if let hir::PatExprKind::Path(p) = &e.kind
                        && let Res::Def(_, id) = self.ck.qpath_res(p, e.hir_id)
                        && self.layouts.contains(&id)
                    {
                        println!(
                            "layout_use\t{}\texpanded\tpattern",
                            location(self.tcx, self.tcx.def_ident_span(id).unwrap())
                        );
                    }
                    intravisit::walk_pat_expr(self, e)
                }
                fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                    if let ExprKind::Path(ref p) = e.kind
                        && let Res::Def(_, id) = self.ck.qpath_res(p, e.hir_id)
                        && self.mutable.contains(&id)
                    {
                        let tcx = self.tcx;
                        let origin = location(tcx, tcx.def_ident_span(id).unwrap());
                        if let Some((span, kind, form)) = address(tcx, e)
                            && self.ck.expr_adjustments(e).is_empty()
                        {
                            println!(
                                "mutable_site\t{origin}\t{}\t{kind}\t{form}\t{}",
                                location(tcx, span),
                                location(tcx, e.span)
                            );
                        } else {
                            println!("mutable_site\t{origin}\tescape\t{}", location(tcx, e.span));
                        }
                    }
                    if let ExprKind::Path(ref p) = e.kind
                        && let Res::Def(_, id) = self.ck.qpath_res(p, e.hir_id)
                        && self.selected.contains(&id)
                    {
                        println!(
                            "static_use\t{}\t{}",
                            location(self.tcx, self.tcx.def_ident_span(id).unwrap()),
                            location(self.tcx, e.span)
                        );
                    }
                    if let ExprKind::Path(ref p) = e.kind
                        && let Res::Def(_, id) = self.ck.qpath_res(p, e.hir_id)
                        && self.layouts.contains(&id)
                    {
                        let tcx = self.tcx;
                        let kind = if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                            && let ExprKind::Call(callee, args) = parent.kind
                            && let ty::FnDef(callee, _) = self.ck.expr_ty(callee).kind()
                            && tcx.lang_items().owned_box().is_some_and(|b| b.krate == callee.krate)
                            && !parent.span.from_expansion()
                            && args.iter().any(|arg| arg.hir_id == e.hir_id)
                            && self.ck.expr_adjustments(e).is_empty()
                        {
                            tcx.def_path_str(*callee)
                        } else {
                            "escape".into()
                        };
                        println!(
                            "layout_use\t{}\t{}\t{kind}",
                            location(tcx, tcx.def_ident_span(id).unwrap()),
                            location(tcx, e.span)
                        );
                    }
                    intravisit::walk_expr(self, e)
                }
            }
            for owner in tcx.hir_body_owners() {
                Uses { tcx, mutable: &mutable, layouts: &layouts, selected: &selected, ck: tcx.typeck(owner) }
                    .visit_expr(tcx.hir_body_owned_by(owner).value);
            }
        }
        println!("storage-complete");
        Compilation::Stop
    }
}

// A checked allocation layout is statically nonempty if the concrete
// struct has an unconditional, nonzero field. Require the standard layout
// constructor and the complete assertion. A different type or predicate
// may encode a real compile-time rejection that cannot move to runtime.
fn checked_layout(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<(&'static str, Span, Span)> {
    let id = owner.to_def_id();
    if !matches!(tcx.def_kind(id), DefKind::AssocConst { .. }) || tcx.effective_visibilities(()).is_reachable(owner) {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    let this = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, args) = this.kind() else { return None };
    if !adt.is_struct() || !adt.did().is_local() || args.is_empty() {
        return None;
    }
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let field = adt.non_enum_variant().fields.iter().find_map(|field| {
        let t = tcx.type_of(field.did).instantiate(tcx, args).skip_norm_wip();
        let word = match t.kind() {
            ty::RawPtr(..) => Some("*const ()"),
            ty::Uint(_) | ty::Int(_) | ty::Bool => Some("u8"),
            ty::Adt(a, params)
                if a.did().krate == core
                    && tcx.def_path_str(a.did()).ends_with("::sync::atomic::Atomic")
                    && params.len() == 1
                    && matches!(params.type_at(0).kind(), ty::RawPtr(..)) =>
            {
                Some("::core::sync::atomic::AtomicPtr<()>")
            }
            _ => None,
        }?;
        Some((word, tcx.def_ident_span(field.did)?))
    })?;
    let value = tcx.hir_body_owned_by(owner).value;
    let ExprKind::Block(block, None) = value.kind else { return None };
    let [init, check] = block.stmts else { return None };
    let hir::StmtKind::Let(local) = init.kind else { return None };
    let hir::PatKind::Binding(_, binding, _, None) = local.pat.kind else { return None };
    let layout = local.init?;
    let ExprKind::Call(callee, []) = layout.kind else { return None };
    let ck = tcx.typeck(owner);
    let ty::Adt(layout_id, _) = ck.expr_ty(layout).kind() else { return None };
    let ty::FnDef(new, params) = ck.expr_ty(callee).kind() else { return None };
    let params = params.skip_binder();
    let inherent = |def: DefId, name: &str| {
        def.krate == core
            && tcx.item_name(def).as_str() == name
            && matches!(tcx.assoc_parent(def), Some((_, DefKind::Impl { of_trait: false })))
    };
    if layout_id.did().krate != core
        || !tcx.def_path_str(layout_id.did()).ends_with("::alloc::Layout")
        || !inherent(*new, "new")
        || params.len() != 1
        || params.type_at(0) != this
        || [callee, layout, value].iter().any(|e| e.span.from_expansion())
    {
        return None;
    }
    let hir::StmtKind::Semi(assertion) = check.kind else { return None };
    let ExprKind::If(condition, _, None) = assertion.kind else { return None };
    let ExprKind::Unary(hir::UnOp::Not, comparison) = condition.kind else { return None };
    let ExprKind::Binary(op, left, right) = comparison.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [], _) = left.kind else { return None };
    let ExprKind::Lit(literal) = right.kind else { return None };
    let refers = |expr: &hir::Expr<'_>| matches!(expr.kind, ExprKind::Path(ref p) if matches!(ck.qpath_res(p,expr.hir_id),Res::Local(x) if x == binding));
    (tcx.is_diagnostic_item(rustc_span::sym::assert_macro, assertion.span.ctxt().outer_expn_data().macro_def_id?)
        && op.node == hir::BinOpKind::Ne
        && matches!(literal.node, rustc_ast::LitKind::Int(n,_) if n.get()==0)
        && ck.expr_ty(left) == tcx.types.usize
        && inherent(ck.type_dependent_def_id(left.hir_id)?, "size")
        && refers(receiver)
        && refers(block.expr?))
    .then_some((field.0, field.1, tcx.def_ident_span(id)?))
}
