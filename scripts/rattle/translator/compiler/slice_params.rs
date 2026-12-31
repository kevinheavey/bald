//! Account for *all* references before changing a private argument's
//! representation. A function item, an extra read of the pointer, or
//! a different source of its metadata disqualifies the argument.
use super::{DefKind, ExprKind, LocalDefId, Res, Span, TyCtxt, TypeckResults, box_slice, hir, location, ty};
use hir::{Mutability::Not, def_id::DefId};
use std::collections::HashMap;

#[derive(Default)]
pub struct Capture<'tcx> {
    functions: HashMap<DefId, Vec<Parameter<'tcx>>>,
    locals: HashMap<hir::HirId, (DefId, usize)>,
}

struct Parameter<'tcx> {
    index: usize,
    element: ty::Ty<'tcx>,
    after: bool,
    annotation: Span,
    sites: Vec<(&'static str, Span, ty::Ty<'tcx>)>,
    bad: bool,
}

fn generated(tcx: TyCtxt<'_>, id: DefId, name: &str) -> bool {
    id.is_local() && tcx.parent(id).is_crate_root() && tcx.item_name(id).as_str() == name
}

fn helper(tcx: TyCtxt<'_>, ck: &TypeckResults<'_>, f: &hir::Expr<'_>, name: &str) -> bool {
    matches!(&f.kind, ExprKind::Path(q) if
        matches!(ck.qpath_res(q, f.hir_id), Res::Def(DefKind::Fn, id) if generated(tcx, id, name)))
}

fn carried<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, after: bool) -> Option<ty::Ty<'tcx>> {
    if after {
        let ty::Tuple(tuple) = *t.kind() else { return None };
        let [ptr, len] = tuple.as_slice() else { return None };
        let ty::RawPtr(elem, Not) = *ptr.kind() else { return None };
        (*len == tcx.types.usize).then_some(elem)
    } else {
        let ty::RawPtr(slice, Not) = *t.kind() else { return None };
        let ty::Slice(elem) = *slice.kind() else { return None };
        Some(elem)
    }
}

impl<'tcx> Capture<'tcx> {
    pub fn register(&mut self, tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Option<()> {
        match tcx.def_kind(owner) {
            DefKind::Fn => (),
            DefKind::AssocFn
                if matches!(tcx.assoc_parent(owner.to_def_id()), Some((_, DefKind::Impl { of_trait: false }))) =>
            {
                ()
            }
            _ => return None,
        }
        let decl = tcx.hir_node_by_def_id(owner).fn_decl()?;
        for (index, (t, p)) in decl.inputs.iter().zip(tcx.hir_body_owned_by(owner).params).enumerate() {
            let after = match t.kind {
                hir::TyKind::Ptr(_) => false,
                hir::TyKind::Path(hir::QPath::Resolved(_, path)) if matches!(path.res, Res::Def(DefKind::TyAlias, id) if generated(tcx, id, "__RawSlice")) => {
                    true
                }
                _ => continue,
            };
            let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = p.pat.kind else { continue };
            let Some(element) = carried(tcx, tcx.typeck(owner).pat_ty(p.pat), after) else { continue };
            if tcx.visibility(owner).is_public()
                || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
                || tcx.is_const_fn(owner)
                || t.span.from_expansion()
                || p.pat.span.from_expansion()
            {
                continue;
            }
            let def = owner.to_def_id();
            let list = self.functions.entry(def).or_default();
            self.locals.insert(local, (def, list.len()));
            list.push(Parameter { index, element, after, annotation: t.span, sites: Vec::new(), bad: false });
        }
        Some(())
    }

    pub fn inspect(
        &mut self,
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        def: Option<DefId>,
    ) {
        if self.functions.is_empty() {
            return;
        }
        if let Some((owner, i)) = box_slice::binding(ck, e).and_then(|local| self.locals.get(&local)) {
            let param = &mut self.functions.get_mut(owner).unwrap()[*i];
            match param.read(tcx, ck, e) {
                Some((op, span)) if !span.from_expansion() => param.sites.push((op, span, param.element)),
                _ => param.bad = true,
            }
        }
        if let Some(list) = def.and_then(|id| self.functions.get_mut(&id)) {
            for param in list {
                match param.argument(tcx, ck, e) {
                    Some((span, elem)) if !span.from_expansion() => param.sites.push(("call", span, elem)),
                    _ => param.bad = true,
                }
            }
        }
    }

    pub fn finish(self, tcx: TyCtxt<'tcx>) {
        for (owner, params) in self.functions {
            for p in params {
                if !p.after && !p.sites.iter().any(|(op, ..)| *op == "len") {
                    continue;
                }
                let key = format!("{}\t{}\t{}", location(tcx, p.annotation), p.index, p.after);
                let record = |op: &str, span: Span, t: ty::Ty<'tcx>| {
                    println!(
                        "slice_parameter\t{key}\t{op}\t{}\t{}\t{t:?}\t{:?}",
                        location(tcx, span),
                        location(tcx, span.shrink_to_hi()),
                        tcx.def_path_hash(owner)
                    );
                };
                record(if p.bad { "escape" } else { "decl" }, p.annotation, p.element);
                for (op, span, element) in p.sites {
                    record(op, span, element);
                }
            }
        }
    }
}

fn parent<'tcx>(tcx: TyCtxt<'tcx>, e: &hir::Expr<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
    let hir::Node::Expr(expr) = tcx.parent_hir_node(e.hir_id) else { return None };
    Some(expr)
}

impl<'tcx> Parameter<'tcx> {
    fn read(
        &self,
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
    ) -> Option<(&'static str, Span)> {
        if e.span.from_expansion() || !ck.expr_adjustments(e).is_empty() {
            return None;
        }
        let next = parent(tcx, e)?;
        let pointer = ty::Ty::new_ptr(tcx, self.element, Not);
        match (self.after, next.kind) {
            (false, ExprKind::Cast(_, _)) if ck.expr_ty(next) == pointer => Some(("data", next.span)),
            (true, ExprKind::Field(_, name)) if name.name.as_str() == "0" && ck.expr_ty(next) == pointer => {
                Some(("data", next.span))
            }
            (false, ExprKind::Unary(hir::UnOp::Deref, _)) => {
                let immediate = parent(tcx, next)?;
                let (recv, call) = match immediate.kind {
                    ExprKind::AddrOf(rustc_ast::BorrowKind::Ref, Not, _) => (immediate, parent(tcx, immediate)?),
                    _ => (next, immediate),
                };
                let ExprKind::MethodCall(_, _, [], _) = call.kind else { return None };
                let id = ck.type_dependent_def_id(call.hir_id)?;
                (Some(id) == tcx.lang_items().slice_len_fn()
                    && matches!(*ck.expr_ty_adjusted(recv).kind(), ty::Ref(_, t, Not) if t == ck.expr_ty(next)))
                .then_some(("len", call.span))
            }
            (true, ExprKind::Call(f, [arg])) if arg.hir_id == e.hir_id && helper(tcx, ck, f, "__read_len") => {
                Some(("len", next.span))
            }
            _ => None,
        }
    }

    fn argument(
        &self,
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
    ) -> Option<(Span, ty::Ty<'tcx>)> {
        if e.span.from_expansion() {
            return None;
        }
        let arg = match e.kind {
            ExprKind::MethodCall(_, _, args, _) => args.get(self.index.checked_sub(1)?)?,
            ExprKind::Path(_) => {
                let ExprKind::Call(f, args) = parent(tcx, e)?.kind else { return None };
                if e.hir_id != f.hir_id {
                    return None;
                }
                args.get(self.index)?
            }
            _ => return None,
        };
        let source = match (self.after, arg.kind) {
            (false, ExprKind::Cast(value, _)) => value,
            (true, ExprKind::Call(f, [value])) if helper(tcx, ck, f, "__take_slice") => value,
            _ => return None,
        };
        let ty::Ref(_, slice, Not) = *ck.expr_ty(source).kind() else { return None };
        let ty::Slice(element) = *slice.kind() else { return None };
        if !ck.expr_adjustments(arg).is_empty()
            || source.span.from_expansion()
            || carried(tcx, ck.expr_ty(arg), self.after)? != element
        {
            return None;
        }
        Some((arg.span, element))
    }
}
