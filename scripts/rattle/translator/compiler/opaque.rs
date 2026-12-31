//! A private transparent tag for pointers, never a value. Check the
//! written type uses and the expressions, including inferred dereferences.
use super::{DefKind, Res, TyCtxt, TypeckResults, Visitor, hir, intravisit, location, ty};
use hir::def_id::DefId;
use rustc_middle::ty::TypeVisitableExt;
use rustc_span::sym;

struct Types<'tcx> {
    tcx: TyCtxt<'tcx>,
    id: DefId,
    pointers: usize,
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for Types<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        if let hir::TyKind::Path(hir::QPath::Resolved(_, p)) = t.kind
            && p.res == Res::Def(DefKind::Struct, self.id)
        {
            if let hir::Node::Ty(parent) = self.tcx.parent_hir_node(t.hir_id)
                && matches!(parent.kind,hir::TyKind::Ptr(m) if m.ty.hir_id==t.hir_id)
            {
                self.pointers += 1;
            } else {
                self.invalid = true;
            }
        }
        intravisit::walk_ty(self, t);
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, _: hir::HirId) {
        if let Res::Def(DefKind::Ctor(..), ctor) = path.res
            && self.tcx.parent(ctor) == self.id
        {
            self.invalid = true;
        }
        intravisit::walk_path(self, path);
    }
}

struct Values<'a, 'tcx> {
    types: &'a mut Types<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}
impl<'tcx> Values<'_, 'tcx> {
    fn check(&mut self, t: ty::Ty<'tcx>) {
        let mut work = t.walk();
        while let Some(arg) = work.next() {
            let Some(t) = arg.as_type() else { continue };
            match t.kind() {
                ty::RawPtr(..) => work.skip_current_subtree(),
                // The result, checked as a separate expression, is a
                // pointer. Its inferred T also occurs in the function item.
                ty::FnDef(id, _)
                    if self.types.tcx.is_diagnostic_item(sym::ptr_null_mut, *id)
                        || self.types.tcx.is_diagnostic_item(sym::ptr_null, *id) =>
                {
                    work.skip_current_subtree()
                }
                ty::Adt(adt, _) if adt.did() == self.types.id => self.types.invalid = true,
                ty::FnDef(id, _)
                    if matches!(self.types.tcx.def_kind(*id), DefKind::Ctor(..))
                        && self.types.tcx.parent(*id) == self.types.id =>
                {
                    self.types.invalid = true
                }
                _ => (),
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for Values<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.check(self.ck.expr_ty(e));
        for adjustment in self.ck.expr_adjustments(e) {
            self.check(adjustment.target);
        }
        intravisit::walk_expr(self, e);
    }
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        self.check(self.ck.pat_ty(p));
        intravisit::walk_pat(self, p);
    }
}

fn tag(tcx: TyCtxt<'_>, id: DefId, void: DefId) -> Option<()> {
    let adt = tcx.adt_def(id);
    if !adt.repr().transparent()
        || tcx.visibility(id).is_public()
        || tcx.effective_visibilities(()).is_reachable(id.expect_local())
        || tcx.generics_of(id).count() != 0
        || tcx.def_span(id).from_expansion()
        || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
    {
        return None;
    }
    let [field] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    let field_ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
    let ty::Adt(inner, args) = *field_ty.kind() else { return None };
    let state = if inner.did() == void {
        "original"
    } else if Some(inner.did()) == tcx.lang_items().maybe_uninit()
        && matches!(args.type_at(0).kind(),ty::Adt(leaf,_) if leaf.did()==void)
    {
        "storage"
    } else {
        return None;
    };
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let env = ty::TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(ty)).ok()?;
    if layout.size.bytes() != 1 || layout.align.abi.bytes() != 1 || ty.needs_drop(tcx, env) {
        return None;
    }
    let hir::Node::Field(def) = tcx.hir_node_by_def_id(field.did.expect_local()) else { return None };
    let mut types = Types { tcx, id, pointers: 0, invalid: false };
    tcx.hir_walk_toplevel_module(&mut types);
    if types.pointers == 0 || types.invalid {
        return None;
    }
    for owner in tcx.hir_body_owners() {
        let body = tcx.hir_body_owned_by(owner);
        Values { types: &mut types, ck: tcx.typeck(owner) }.visit_body(body);
        if types.invalid {
            return None;
        }
    }
    println!(
        "opaque_tag\t{state}\t{}\t{}\t{}\t{}",
        location(tcx, def.ty.span),
        location(tcx, def.ty.span.shrink_to_hi()),
        types.pointers,
        tcx.def_path(id).to_string_no_crate_verbose()
    );
    Some(())
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    let Some(void) = tcx.lang_items().c_void() else { return };
    for item in tcx.hir_free_items() {
        let id = item.owner_id.to_def_id();
        if tcx.def_kind(id) == DefKind::Struct {
            tag(tcx, id, void);
        }
    }
}

/// Observe the concrete standard Into blanket impl and the actual local
/// From implementation chosen for it. A source spelling cannot establish
/// either fact, especially for a receiver inside a macro argument.
pub(super) fn conversion<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let hir::ExprKind::MethodCall(segment, receiver, [], _) = e.kind else { return None };
    if segment.ident.name.as_str() != "into" || !ck.expr_adjustments(receiver).is_empty() {
        return None;
    }
    let ptr = ck.expr_ty(receiver);
    let ty::RawPtr(pointee, mutbl) = *ptr.kind() else { return None };
    let ty::Adt(tag, args) = *pointee.kind() else { return None };
    let void = tcx.lang_items().c_void()?;
    let state = if tag.did() == void {
        "original"
    } else if Some(tag.did()) == tcx.lang_items().maybe_uninit()
        && matches!(args.type_at(0).kind(),ty::Adt(leaf,_) if leaf.did()==void)
    {
        "storage"
    } else {
        return None;
    };
    let out = ck.expr_ty(e);
    let ty::Adt(adt, _) = *out.kind() else { return None };
    let into = ck.type_dependent_def_id(e.hir_id)?;
    let from = tcx.get_diagnostic_item(sym::From)?;
    if !adt.is_struct()
        || !adt.did().is_local()
        || tcx.visibility(adt.did()).is_public()
        || tcx.effective_visibilities(()).is_reachable(adt.did().expect_local())
        || !tcx.is_diagnostic_item(sym::Into, tcx.trait_of_assoc(into)?)
        || out.has_non_region_param()
    {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let blanket = ty::Instance::try_resolve(tcx, env, into, ck.node_args(e.hir_id)).ok()??;
    if blanket.def_id().krate != from.krate {
        return None;
    }
    let function =
        tcx.associated_items(from).in_definition_order().find(|item| tcx.item_name(item.def_id).as_str() == "from")?;
    let params = tcx.mk_args(&[out.into(), ptr.into()]);
    let instance = ty::Instance::try_resolve(tcx, env, function.def_id, params).ok()??;
    let method = instance.def_id();
    let imp = tcx.impl_of_assoc(method)?;
    if !imp.is_local() || tcx.def_span(imp).from_expansion() {
        return None;
    }
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    let ty::RawPtr(t, qual) = *tr.args.type_at(1).kind() else { return None };
    let ty::Param(param) = *t.kind() else { return None };
    if tr.def_id != from || qual != mutbl || tr.self_ty().walk().any(|v| v.as_type() == Some(t)) {
        return None;
    }
    let qualifier = if mutbl.is_mut() { "mut" } else { "const" };
    let impl_body = tcx.hir_body_owned_by(method.expect_local());
    let hir::ExprKind::Block(block, _) = impl_body.value.kind else { return None };
    let hir::ExprKind::Call(_, [arg]) = block.expr?.kind else { return None };
    let hir::ExprKind::MethodCall(segment, _, [], _) = arg.kind else { return None };
    let body_ck = tcx.typeck(method.expect_local());
    let cast = body_ck.type_dependent_def_id(arg.hir_id)?;
    let ty::RawPtr(erased, hir::Mutability::Mut) = *body_ck.expr_ty(arg).kind() else { return None };
    if cast.krate != from.krate
        || tcx.trait_of_assoc(cast).is_some()
        || segment.ident.name.as_str() != "cast"
        || erased.has_non_region_param()
        || !matches!(erased.kind(),ty::Adt(_,args) if args.is_empty())
    {
        return None;
    }
    let source = match (state, receiver.kind) {
        ("storage", hir::ExprKind::Cast(expr, _)) => expr,
        ("storage", _) => return None,
        _ => receiver,
    };
    if super::box_slice::binding(ck, source).is_none() {
        let hir::ExprKind::Call(ctor, []) = source.kind else { return None };
        let ty::FnDef(id, _) = *ck.expr_ty(ctor).kind() else { return None };
        if !tcx.is_diagnostic_item(if mutbl.is_mut() { sym::ptr_null_mut } else { sym::ptr_null }, id) {
            return None;
        }
    }
    let erased = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(erased.to_string()));
    let target = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(out.to_string()));
    let origin = tcx.parent(imp);
    let name = tcx.def_path(origin).to_string_no_crate_verbose();
    println!(
        "opaque_convert\t{state}\t{}\t{}\t{}\t{qualifier}\t{}\t{target}\t{name}\t{erased}",
        location(tcx, receiver.span),
        location(tcx, receiver.span.shrink_to_hi()),
        location(tcx, tcx.def_span(imp)),
        param.name
    );
    Some(())
}
