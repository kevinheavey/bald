//! Track an erased shared callback in a private record. Look through
//! neither aliases of the local pointer nor arbitrary uses of the field.
//! After rewriting, require the same constructor, method, call signature
//! and representation, with storage opened only at the original call.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, Visitor, box_slice, hir, intravisit, location, ty};
use hir::{Mutability::Not, def_id::DefId};
use rustc_middle::ty::adjustment::{Adjust, DerefAdjustKind, PointerCoercion};
use rustc_span::{Span, Symbol, sym};
use std::collections::HashMap;

struct Slot<'tcx> {
    tcx: TyCtxt<'tcx>,
    id: DefId,
    field: Symbol,
    object: ty::Ty<'tcx>,
    stored: bool,
    ty: ty::Ty<'tcx>,
    span: Span,
}

impl<'tcx> Slot<'tcx> {
    fn find(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>, field: &ty::FieldDef) -> Option<Self> {
        let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
        let (object, stored) = match *ty.kind() {
            ty::RawPtr(t, Not) => (t, false),
            ty::Adt(def, args) if Some(def.did()) == tcx.lang_items().maybe_uninit() => {
                let ty::Ref(r, t, Not) = *args.type_at(0).kind() else { return None };
                if !r.is_static() {
                    return None;
                }
                (t, true)
            }
            _ => return None,
        };
        let ty::Dynamic(bounds, region) = *object.kind() else { return None };
        if bounds.principal_def_id() != Some(tcx.lang_items().fn_trait()?)
            || !bounds.auto_traits().any(|b| Some(b) == tcx.lang_items().sync_trait())
            || !region.is_static()
        {
            return None;
        }
        let hir::Node::Field(decl) = tcx.hir_node_by_def_id(field.did.expect_local()) else { return None };
        Some(Self { tcx, id: adt.did(), field: field.name, object, stored, ty, span: decl.ty.span })
    }
    fn record(&self, op: &str, span: Span, detail: &str) {
        let tcx = self.tcx;
        let mode = if self.stored { "slot" } else { "raw" };
        println!(
            "shared_callback\t{mode}\t{}.{}\t{op}\t{}\t{}\t{detail}",
            tcx.def_path_str(self.id),
            self.field,
            location(tcx, span),
            location(tcx, span.shrink_to_hi())
        );
    }
    fn reject(&self, why: &str) {
        self.record("blocked", self.span, why)
    }
    fn same(&self, t: ty::Ty<'tcx>) -> bool {
        matches!(t.kind(),ty::Adt(def,_) if def.did()==self.id)
    }
    fn shared(&self, t: ty::Ty<'tcx>) -> bool {
        let ty::Ref(_, object, Not) = *t.kind() else { return false };
        self.tcx.erase_and_anonymize_regions(object) == self.tcx.erase_and_anonymize_regions(self.object)
    }
    fn storage(&self, t: ty::Ty<'tcx>) -> bool {
        self.tcx.erase_and_anonymize_regions(t) == self.tcx.erase_and_anonymize_regions(self.ty)
    }

    // A raw pointer is neither Send nor Sync. The translated storage
    // must not silently grant either trait to the containing record.
    fn explicit(&self, auto: DefId) -> bool {
        let tcx = self.tcx;
        tcx.hir_free_items().any(|item| {
            let id = item.owner_id.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true }) {
                return false;
            }
            let tr = tcx.impl_trait_ref(id).skip_binder();
            tr.def_id == auto
                && self.same(tr.self_ty())
                && tcx.impl_polarity(id) == ty::ImplPolarity::Positive
                && !tcx.def_span(id).from_expansion()
                && tcx.generics_of(id).count() == 0
        })
    }

    fn layout(&self) -> Option<String> {
        let tcx = self.tcx;
        let def = tcx.adt_def(self.id);
        let repr = def.repr();
        if tcx.def_kind(tcx.parent(self.id)) != DefKind::Mod
            || tcx.generics_of(self.id).count() != 0
            || tcx.effective_visibilities(()).is_reachable(self.id.expect_local())
            || def.non_enum_variant().fields.iter().any(|f| f.name == self.field && f.vis.is_public())
            || repr.c()
            || repr.packed()
            || repr.transparent()
            || repr.align.is_some()
            || self.span.from_expansion()
            || !self.explicit(tcx.get_diagnostic_item(sym::Send)?)
            || !self.explicit(tcx.lang_items().sync_trait()?)
        {
            return None;
        }
        let record = tcx.type_of(self.id).instantiate_identity().skip_norm_wip();
        let env = ty::TypingEnv::fully_monomorphized();
        let layout = tcx.layout_of(env.as_query_input(record)).ok()?;
        let field = tcx.layout_of(env.as_query_input(self.ty)).ok()?;
        let offsets = (0..layout.fields.count()).map(|i| layout.fields.offset(i).bytes()).collect::<Vec<_>>();
        if self.ty.needs_drop(tcx, env) {
            return None;
        }
        Some(format!(
            "{}|{}:{}|{offsets:?}|{}:{}",
            self.object,
            layout.size.bytes(),
            layout.align.abi.bytes(),
            field.size.bytes(),
            field.align.abi.bytes()
        ))
    }
}

struct Uses<'a, 'tcx> {
    slot: &'a Slot<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    paths: &'a mut HashMap<hir::HirId, usize>,
    initializers: &'a mut Vec<hir::HirId>,
}

fn transmute<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<&'tcx hir::Expr<'tcx>> {
    let ExprKind::Call(op, [arg]) = e.kind else { return None };
    let ty::FnDef(id, args) = *ck.expr_ty(op).kind() else { return None };
    let args = args.no_bound_vars()?;
    if !tcx.is_intrinsic(id, sym::transmute)
        || [op, arg, e].iter().any(|x| x.span.from_expansion())
        || !ck.expr_adjustments(arg).is_empty()
        || args.type_at(0) != ck.expr_ty(arg)
        || args.type_at(1) != ck.expr_ty(e)
    {
        return None;
    }
    Some(arg)
}

impl<'tcx> Uses<'_, 'tcx> {
    fn make(&mut self, literal: &'tcx hir::Expr<'tcx>, fields: &'tcx [hir::ExprField<'tcx>]) -> Option<()> {
        let s = self.slot;
        let tcx = s.tcx;
        let ck = self.ck;
        let site = fields.iter().find(|f| f.ident.name == s.field)?.expr;
        let local = box_slice::binding(ck, site)?;
        let hir::Node::LetStmt(def) = tcx.parent_hir_node(local) else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = def.pat.kind else { return None };
        let init = def.init?;
        let span = def.ty?.span;
        let ExprKind::Block(block, None) = init.kind else { return None };
        let cast = block.expr?;
        let arg = transmute(tcx, ck, cast)?;
        let param = box_slice::binding(ck, arg)?;
        let hir::Node::Param(input) = tcx.parent_hir_node(param) else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, _, ident, None) = input.pat.kind else { return None };
        let parent = site.hir_id.owner.def_id;
        // rustc may shorten the object lifetime at field initialization.
        // Accept only the built-in unsizing with an identical erased type.
        let adjustments = ck.expr_adjustments(site);
        let same = adjustments.is_empty()
            || (!s.stored
                && matches!(adjustments,[a] if matches!(a.kind,Adjust::Pointer(PointerCoercion::Unsize)) && s.storage(a.target)));
        if binding != local
            || binding.owner != site.hir_id.owner
            || param.owner != binding.owner
            || !matches!(tcx.def_kind(parent), DefKind::Fn | DefKind::AssocFn)
            || !block.stmts.is_empty()
            || def.els.is_some()
            || [literal.span, span, def.span, init.span, site.span, input.span].iter().any(|v| v.from_expansion())
            || !same
            || !s.storage(ck.expr_ty(site))
            || !s.storage(ck.expr_ty(cast))
            || !s.shared(ck.expr_ty(arg))
        {
            return None;
        }
        if self.initializers.contains(&binding) {
            s.reject("repeated or escaped callback initializer");
            return Some(());
        }
        self.initializers.push(binding);
        s.record("store", span, &format!("{}|{}", tcx.def_path_str(parent.to_def_id()), ident.name));
        Some(())
    }

    fn read(&self, base: &'tcx hir::Expr<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let s = self.slot;
        let tcx = s.tcx;
        let ck = self.ck;
        let param = box_slice::binding(ck, base)?;
        let hir::Node::Param(input) = tcx.parent_hir_node(param) else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, _, ident, None) = input.pat.kind else { return None };
        let ty::Ref(_, owner, Not) = *ck.expr_ty(base).kind() else { return None };
        let [adjust] = ck.expr_adjustments(base) else { return None };
        let hir::Node::Expr(load) = tcx.parent_hir_node(e.hir_id) else { return None };
        let hir::Node::Expr(call) = tcx.parent_hir_node(load.hir_id) else { return None };
        let ExprKind::Call(f, args) = call.kind else { return None };
        if !s.same(owner)
            || !matches!(adjust.kind, Adjust::Deref(DerefAdjustKind::Builtin))
            || adjust.target != owner
            || !s.storage(ck.expr_ty(e))
            || param.owner != e.hir_id.owner
            || !matches!(tcx.def_kind(param.owner.def_id), DefKind::Fn | DefKind::AssocFn)
            || !ck.expr_adjustments(e).is_empty()
            || f.hir_id != load.hir_id
            || [input.span, base.span, e.span, load.span, call.span].iter().any(|s| s.from_expansion())
            || tcx.trait_of_assoc(ck.type_dependent_def_id(call.hir_id)?) != tcx.lang_items().fn_trait()
        {
            return None;
        }
        if s.stored {
            if transmute(tcx, ck, load)?.hir_id != e.hir_id || !s.shared(ck.expr_ty(load)) {
                return None;
            }
        } else if !matches!(load.kind,ExprKind::Unary(hir::UnOp::Deref,x) if x.hir_id==e.hir_id)
            || tcx.erase_and_anonymize_regions(ck.expr_ty(load)) != tcx.erase_and_anonymize_regions(s.object)
        {
            return None;
        }
        let args = args.iter().map(|a| ck.expr_ty_adjusted(a).to_string()).collect::<Vec<_>>();
        s.record(
            "call",
            load.span,
            &format!("{}|{}|{args:?}|{}", tcx.def_path_str(param.owner.to_def_id()), ident.name, ck.expr_ty(call)),
        );
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        if let hir::PatKind::Struct(_, fields, _) = p.kind
            && self.slot.same(self.ck.pat_ty(p))
            && fields.iter().any(|f| f.ident.name == self.slot.field)
        {
            self.slot.reject("destructured callback field");
        }
        intravisit::walk_pat(self, p);
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let s = self.slot;
        match e.kind {
            ExprKind::Path(_) => {
                if let Some(id) = box_slice::binding(self.ck, e) {
                    *self.paths.entry(id).or_default() += 1;
                }
            }
            ExprKind::Field(base, field) if field.name == s.field && s.same(self.ck.expr_ty_adjusted(base)) => {
                if self.read(base, e).is_none() {
                    s.reject("callback field outside a direct shared call");
                }
            }
            ExprKind::Struct(_, fields, tail) if s.same(self.ck.expr_ty(e)) => {
                if !matches!(tail, hir::StructTailExpr::None) || self.make(e, fields).is_none() {
                    s.reject("callback constructor without a single erased parameter");
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, e)
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    for item in tcx.hir_free_items() {
        let id = item.owner_id.to_def_id();
        if tcx.def_kind(id) != DefKind::Struct {
            continue;
        }
        let def = tcx.adt_def(id);
        for field in &def.non_enum_variant().fields {
            let Some(slot) = Slot::find(tcx, def, field) else { continue };
            let Some(layout) = slot.layout() else {
                slot.reject("requires a private record with explicit Send and Sync");
                continue;
            };
            slot.record("field", slot.span, &layout);
            let mut paths = HashMap::new();
            let mut initializers = vec![];
            for owner in tcx.hir_body_owners() {
                let mut v =
                    Uses { slot: &slot, ck: tcx.typeck(owner), paths: &mut paths, initializers: &mut initializers };
                v.visit_body(tcx.hir_body_owned_by(owner));
            }
            if initializers.is_empty() || initializers.iter().any(|id| paths.get(id) != Some(&1)) {
                slot.reject("missing or escaped callback initializer");
            }
        }
    }
}
