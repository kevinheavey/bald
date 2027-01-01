//! The Rust process handle remains the owner of the OS resource. Only move it into a private
//! tuple variant and visit it again through an exact variant pattern.
use super::*;
use rustc_middle::ty::TypeVisitableExt;

#[derive(Default)]
pub(super) struct Storage {
    constructors: HashMap<DefId, Slot>,
    variants: HashSet<DefId>,
    records: HashSet<DefId>,
    pub(super) readers: HashSet<HirId>,
}

struct Slot {
    span: Span,
    writes: usize,
    reads: usize,
}

fn ordinary(adt: ty::AdtDef<'_>) -> bool {
    let repr = adt.repr();
    !adt.is_union() && repr.flags.is_empty() && repr.int.is_none() && repr.align.is_none() && repr.pack.is_none()
}

fn layout_query(tcx: TyCtxt<'_>, d: DefId) -> bool {
    if Some(d.krate) != tcx.lang_items().sized_trait().map(|id| id.krate) {
        return false;
    }
    match tcx.item_name(d).as_str() {
        "size_of" | "size_of_val" | "size_of_val_raw" | "align_of" | "align_of_val" | "align_of_val_raw"
        | "type_name" | "type_name_of_val" | "transmute" | "transmute_copy" | "needs_drop" => true,
        "new" | "array" | "for_value" | "for_value_raw" => tcx
            .impl_of_assoc(d)
            .and_then(|imp| adt(tcx.type_of(imp).instantiate_identity().skip_norm_wip()))
            .is_some_and(|id| tcx.item_name(id).as_str() == "Layout"),
        _ => false,
    }
}

impl Storage {
    pub(super) fn has_slot(&self, id: DefId) -> bool {
        self.constructors.contains_key(&id)
    }
    pub(super) fn owner(&self, t: ty::Ty<'_>) -> bool {
        adt(t).is_some_and(|id| self.records.contains(&id))
    }

    fn contains(&self, ty: ty::Ty<'_>) -> bool {
        ty.walk().filter_map(|a| a.as_type()).any(|t| adt(t).is_some_and(|id| self.records.contains(&id)))
    }

    pub(super) fn active(&self) -> bool {
        !self.constructors.is_empty()
    }
}

impl<'tcx> Commands<'tcx> {
    pub(super) fn declare_storage(&mut self) {
        let tcx = self.types.tcx;
        for id in tcx.hir_free_items() {
            let item = tcx.hir_item(id);
            let hir::ItemKind::Enum(_, generics, d) = item.kind else {
                continue;
            };
            let def = id.owner_id.to_def_id();
            for variant in d.variants {
                let hir::VariantData::Tuple([field], _, ctor) = variant.data else {
                    continue;
                };
                let Some(span) = self.types.take(field.ty.hir_id, self.types.child) else {
                    continue;
                };
                if tcx.visibility(def).is_public()
                    || !generics.params.is_empty()
                    || item.span.from_expansion()
                    || span.from_expansion()
                    || !ordinary(tcx.adt_def(def))
                {
                    self.refuse("expected a private Rust child variant with no layout contract", span);
                    continue;
                }
                self.store.records.insert(def);
                self.store.variants.insert(variant.def_id.to_def_id());
                self.store.constructors.insert(ctor.to_def_id(), Slot { span, writes: 0, reads: 0 });
                self.path("child_field", span);
            }
        }
        if !self.store.active() {
            return;
        }
        // A private variant can occur inside e.g. Option<Kind> in a
        // surrounding record. Follow those fields to a fixed point.
        loop {
            let before = self.store.records.len();
            for id in tcx.hir_free_items() {
                let item = tcx.hir_item(id);
                if !matches!(item.kind, hir::ItemKind::Enum(..) | hir::ItemKind::Struct(..) | hir::ItemKind::Union(..))
                {
                    continue;
                }
                let def = id.owner_id.to_def_id();
                if self.store.records.contains(&def) {
                    continue;
                }
                let record = tcx.adt_def(def);
                for field in record.all_fields() {
                    let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                    if self.store.contains(ty) {
                        if !ordinary(record) || field.vis.is_public() || item.span.from_expansion() {
                            self.refuse("public field or explicit layout of a child owner", item.span);
                        }
                        self.store.records.insert(def);
                    }
                }
            }
            if before == self.store.records.len() {
                break;
            }
        }
    }

    pub(super) fn store_child(
        &mut self,
        ck: &TypeckResults<'tcx>,
        e: &hir::Expr<'tcx>,
        call: &hir::Expr<'tcx>,
    ) -> Option<()> {
        let ExprKind::Call(f, [arg]) = call.kind else {
            return None;
        };
        let ExprKind::Path(ref path) = f.kind else {
            return None;
        };
        let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(path, f.hir_id) else {
            return None;
        };
        if arg.hir_id != e.hir_id || f.span.from_expansion() || !ck.expr_adjustments(e).is_empty() {
            return None;
        }
        self.store.constructors.get_mut(&ctor)?.writes += 1;
        Some(())
    }

    pub(super) fn stored_patterns(&mut self) {
        if !self.store.active() {
            return;
        }
        struct Inspect<'a, 'tcx> {
            c: &'a mut Commands<'tcx>,
            ck: &'tcx TypeckResults<'tcx>,
        }
        impl<'tcx> Visitor<'tcx> for Inspect<'_, 'tcx> {
            fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
                let c = &mut self.c;
                let path = match pat.kind {
                    hir::PatKind::TupleStruct(ref path, ..) | hir::PatKind::Struct(ref path, ..) => Some(path),
                    _ => None,
                };
                if let Some(path) = path
                    && let Res::Def(_, id) = self.ck.qpath_res(path, pat.hir_id)
                    && c.store.variants.contains(&id)
                {
                    c.refuse("unsupported child variant pattern", pat.span);
                }
                if let Some(path) = path
                    && let Res::Def(_, ctor) = self.ck.qpath_res(path, pat.hir_id)
                    && let Some(slot) = c.store.constructors.get_mut(&ctor)
                {
                    if let hir::PatKind::TupleStruct(_, [value], _) = pat.kind
                        && !pat.span.from_expansion()
                        && !value.span.from_expansion()
                        && let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = value.kind
                        && matches!(*self.ck.pat_ty(value).kind(),ty::Ref(_,t,_) if adt(t)==Some(c.types.child))
                        && c.store.readers.insert(local)
                    {
                        slot.reads += 1;
                        c.children.insert(local, (value.span, 0));
                    } else {
                        c.refuse("child variant needs a single borrow", pat.span);
                    }
                }
                intravisit::walk_pat(self, pat)
            }
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                let c = &mut self.c;
                let tcx = c.types.tcx;
                let ck = self.ck;
                if let ExprKind::Struct(ref path, ..) = e.kind
                    && let Res::Def(_, id) = ck.qpath_res(path, e.hir_id)
                    && (c.store.variants.contains(&id) || c.store.constructors.contains_key(&id))
                {
                    c.refuse("unsupported child variant literal", e.span);
                }
                if let ExprKind::Path(ref q) = e.kind
                    && let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(q, e.hir_id)
                    && c.store.constructors.contains_key(&ctor)
                {
                    if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                        && let ExprKind::Call(f, [x]) = parent.kind
                        && f.hir_id == e.hir_id
                        && let Some(id) = box_slice::binding(ck, x)
                        && c.children.contains_key(&id)
                        && !c.store.readers.contains(&id)
                    {
                        // The consumer pass also checks the exact move.
                    } else {
                        c.refuse("unchecked child variant constructor", e.span)
                    }
                }
                let query = match e.kind {
                    ExprKind::OffsetOf(t, _) => {
                        ck.node_type_opt(t.hir_id).is_none_or(|v| c.store.contains(v) || v.has_param())
                    }
                    ExprKind::Path(ref q) => match ck.qpath_res(q, e.hir_id) {
                        Res::Def(DefKind::Fn | DefKind::AssocFn, d) if layout_query(tcx, d) => {
                            ck.node_args(e.hir_id).types().any(|t| c.store.contains(t) || t.has_param())
                        }
                        _ => false,
                    },
                    ExprKind::Cast(value, _) | ExprKind::AddrOf(hir::BorrowKind::Raw, _, value) => {
                        c.store.contains(ck.expr_ty(value))
                    }
                    _ => false,
                };
                if query {
                    c.refuse("child owner layout is observable", e.span);
                }
                intravisit::walk_expr(self, e)
            }
        }
        let tcx = self.types.tcx;
        for owner in tcx.hir_body_owners() {
            if matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
                let sig = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
                if (sig.abi() != rustc_abi::ExternAbi::Rust || tcx.codegen_fn_attrs(owner).contains_extern_indicator())
                    && (self.store.contains(sig.output()) || sig.inputs().iter().any(|t| self.store.contains(*t)))
                {
                    self.refuse("foreign child owner signature", tcx.def_span(owner));
                }
            }
            Inspect { c: self, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner));
        }
    }

    pub(super) fn check_storage(&self) {
        for slot in self.store.constructors.values() {
            if slot.writes == 0 || slot.reads == 0 {
                self.refuse("child variant needs a checked move and borrow", slot.span);
            }
        }
    }
}
