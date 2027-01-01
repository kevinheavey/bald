//! Possibly unsized byte inputs. Shared references may be forwarded between
//! candidates. A unique input must go straight to one AsMut conversion.
use super::{DefKind, ExprKind, LocalDefId, Span, TyCtxt, TypeckResults, box_slice, forward, hir, location, ty};
use hir::{
    Mutability::{self, Mut, Not},
    def_id::DefId,
};
use rustc_span::sym;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub struct Capture<'tcx> {
    methods: HashMap<DefId, Input<'tcx>>,
    locals: HashMap<hir::HirId, DefId>,
}

struct Input<'tcx> {
    index: usize,
    ty: ty::Ty<'tcx>,
    def: Span,
    access: Mutability,
    after: bool,
    parent: &'static str,
    views: Vec<Span>,
    next: Vec<(Span, DefId, usize)>,
    invalid: bool,
}

fn generated(tcx: TyCtxt<'_>, tr: DefId) -> Option<Mutability> {
    if !(tr.is_local()
        && !tcx.parent(tr).is_crate_root()
        && tcx.parent(tcx.parent(tr)).is_crate_root()
        && tcx.item_name(tcx.parent(tr)).as_str() == "__bald_views")
    {
        return None;
    }
    match tcx.item_name(tr).as_str() {
        "Bytes" | "Key" => Some(Not),
        "BytesMut" => Some(Mut),
        _ => None,
    }
}

fn standard(tcx: TyCtxt<'_>, tr: DefId) -> Option<Mutability> {
    if tcx.is_diagnostic_item(sym::AsRef, tr) {
        Some(Not)
    } else if forward::standard(tcx, tr) == Some("AsMut") {
        Some(Mut)
    } else {
        None
    }
}

fn input<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    arg: ty::Ty<'tcx>,
    parent: Option<DefId>,
) -> Option<(ty::Ty<'tcx>, bool, Mutability)> {
    let (param, reference) = match *arg.kind() {
        ty::Ref(_, p, m) => (p, Some(m)),
        ty::Param(_) => (arg, None),
        _ => return None,
    };
    let after = reference.is_none();
    let ty::Param(type_param) = *param.kind() else { return None };
    let outer = parent.unwrap_or_else(|| owner.to_def_id());
    if !tcx.generics_of(outer).own_params.iter().any(|p| p.index == type_param.index) {
        return None;
    }
    if let Some(parent) = parent {
        let source = tcx.impl_trait_ref(parent).skip_binder().args.type_at(1);
        match (after, *source.kind()) {
            (false, ty::Ref(_, value, Not)) if value == param => (),
            (true, _) if source == param => (),
            _ => return None,
        }
    }
    let mut sized = false;
    let mut view = None;
    for clause in tcx.param_env(owner).caller_bounds() {
        let Some(tr) = clause.as_trait_clause() else { continue };
        let bound = tr.skip_binder().trait_ref;
        if bound.self_ty() != param {
            continue;
        }
        sized |= Some(bound.def_id) == tcx.lang_items().sized_trait();
        let access = if after {
            generated(tcx, bound.def_id)
        } else {
            standard(tcx, bound.def_id)
                .filter(|m| Some(*m) == reference && bound.args.type_at(1) == ty::Ty::new_slice(tcx, tcx.types.u8))
        };
        if let Some(access) = access {
            if view.is_some_and(|m| access != m) {
                return None;
            }
            view = Some(access);
        }
    }
    let access = view?;
    (sized == after && (access == Not || parent.is_none())).then_some((param, after, access))
}

// A sealed default can change its argument convention only if every
// possible implementor is known here and inherits this exact body.
// Arrays of any length and slices are closed under the orphan rules.
fn byte_default(tcx: TyCtxt<'_>, tr: DefId, method: DefId) -> bool {
    if !tr.is_local() || tcx.generics_of(tr).count() != 1 || tcx.generics_of(method).own_params.is_empty() {
        return false;
    }
    let self_ty = ty::Ty::new_param(tcx, 0, rustc_span::kw::SelfUpper);
    let closed = |trait_id: DefId, check_overrides: bool| {
        let mut found = false;
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if tcx.def_kind(id) != (DefKind::Impl { of_trait: true }) {
                continue;
            }
            let implemented = tcx.impl_trait_ref(id).skip_binder();
            if implemented.def_id != trait_id {
                continue;
            }
            if !matches!(implemented.self_ty().kind(),ty::Slice(elem)|ty::Array(elem,_) if *elem==tcx.types.u8)
                || (check_overrides
                    && tcx.associated_items(id).in_definition_order().any(|a| a.trait_item_def_id() == Some(method)))
            {
                return false;
            }
            found = true;
        }
        found
    };
    tcx.param_env(tr).caller_bounds().filter_map(|c| c.as_trait_clause()).any(|bound| {
        let bound = bound.skip_binder().trait_ref;
        let seal = bound.def_id;
        seal != tr
            && seal.is_local()
            && bound.self_ty() == self_ty
            && !tcx.effective_visibilities(()).is_exported(seal.expect_local())
            && closed(seal, false)
    }) && closed(tr, true)
}

impl<'tcx> Capture<'tcx> {
    pub fn register(&mut self, tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Option<()> {
        let id = owner.to_def_id();
        let parent = match tcx.def_kind(owner) {
            DefKind::Fn => None,
            DefKind::AssocFn => match tcx.assoc_parent(id)? {
                (_, DefKind::Impl { of_trait: false }) => None,
                (tr, DefKind::Trait) if byte_default(tcx, tr, id) => None,
                (p, DefKind::Impl { of_trait: true })
                    if tcx.is_diagnostic_item(sym::From, tcx.impl_trait_ref(p).skip_binder().def_id) =>
                {
                    Some((p, "from"))
                }
                (p, DefKind::Impl { of_trait: true })
                    if Some(tcx.impl_trait_ref(p).skip_binder().def_id) == tcx.lang_items().index_trait() =>
                {
                    Some((p, "index"))
                }
                _ => return None,
            },
            _ => return None,
        };
        let outer = parent.map(|(p, _)| p);
        if tcx.generics_of(outer.unwrap_or(id)).own_params.is_empty() {
            return None;
        }
        let def = tcx.def_ident_span(owner)?;
        if def.from_expansion() || tcx.codegen_fn_attrs(owner).contains_extern_indicator() || tcx.is_const_fn(owner) {
            return None;
        }
        let decl = tcx.hir_node_by_def_id(owner).fn_decl()?;
        let mut found = None;
        for (index, (t, p)) in decl.inputs.iter().zip(tcx.hir_body_owned_by(owner).params).enumerate() {
            if !matches!(t.kind, hir::TyKind::Ref(..) | hir::TyKind::Path(_)) {
                continue;
            }
            let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = p.pat.kind else { continue };
            let Some((ty, after, access)) = input(tcx, owner, tcx.typeck(owner).pat_ty(p.pat), outer) else { continue };
            if access == Not && outer.is_none() && !tcx.visibility(owner).is_public() {
                continue;
            }
            if found.is_some() {
                return None;
            }
            found = Some((
                local,
                Input {
                    index,
                    ty,
                    def,
                    access,
                    after,
                    parent: parent.map_or("method", |(_, name)| name),
                    views: vec![],
                    next: vec![],
                    invalid: false,
                },
            ));
        }
        let (local, arg) = found?;
        self.locals.insert(local, id);
        self.methods.insert(id, arg);
        Some(())
    }

    pub fn inspect(&mut self, tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        if self.methods.is_empty() {
            return;
        }
        let Some(owner) = box_slice::binding(ck, e).and_then(|local| self.locals.get(&local)) else { return };
        let arg = self.methods.get_mut(owner).unwrap();
        if (arg.access.is_mut() && tcx.hir_enclosing_body_owner(e.hir_id).to_def_id() != *owner)
            || arg.inspect(tcx, ck, e).is_none()
        {
            arg.invalid = true;
        }
    }

    pub fn finish(self, tcx: TyCtxt<'tcx>) {
        // A chain is supported only if each edge passes this reference to
        // another recognised input and eventually performs an actual view.
        let mut valid: HashSet<_> =
            self.methods.iter().filter_map(|(&id, x)| (!x.invalid && !x.views.is_empty()).then_some(id)).collect();
        loop {
            let mut changed = false;
            for (&id, arg) in &self.methods {
                if !arg.invalid && arg.next.iter().any(|(_, target, _)| valid.contains(target)) {
                    changed |= valid.insert(id);
                }
            }
            if !changed {
                break;
            }
        }
        loop {
            let old = valid.clone();
            valid.retain(|id| {
                self.methods[id].next.iter().all(|(_, f, i)| {
                    old.contains(f)
                        && self.methods[f].index == *i
                        && self.methods[f].after == self.methods[id].after
                        && self.methods[f].access == self.methods[id].access
                })
            });
            if valid == old {
                break;
            }
        }
        for id in valid {
            let arg = &self.methods[&id];
            let def = location(tcx, arg.def);
            let path = tcx.def_path(id).to_string_no_crate_verbose();
            let prefix = format!(
                "borrow_input\t{def}\t{}\t{}\t{}\t{}\t{path:?}",
                arg.index,
                arg.parent,
                arg.after,
                arg.access.is_mut()
            );
            for span in &arg.views {
                println!("{prefix}\tview\t{}\t-", location(tcx, *span));
            }
            for (span, target, _) in &arg.next {
                println!("{prefix}\tpass\t{}\t{}", location(tcx, *span), location(tcx, self.methods[target].def));
            }
        }
    }
}

impl<'tcx> Input<'tcx> {
    fn inspect(&mut self, tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        if parent.span.from_expansion() || e.span.from_expansion() {
            return None;
        }
        let (target, args, index) = match parent.kind {
            ExprKind::MethodCall(seg, receiver, args, _) => {
                let id = ck.type_dependent_def_id(parent.hir_id)?;
                if receiver.hir_id == e.hir_id {
                    if !args.is_empty() || seg.ident.span.from_expansion() || seg.args.is_some() {
                        return None;
                    }
                    let tr = tcx.trait_of_assoc(id)?;
                    let types = ck.node_args(parent.hir_id);
                    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
                    let mutable = self.access.is_mut();
                    let proper = if self.after {
                        generated(tcx, tr) == Some(self.access)
                            && tcx.item_name(id).as_str() == if mutable { "__bald_bytes_mut" } else { "__bald_bytes" }
                    } else {
                        standard(tcx, tr) == Some(self.access)
                            && tcx.item_name(id).as_str() == if mutable { "as_mut" } else { "as_ref" }
                            && types.type_at(1) == bytes
                    };
                    if !proper
                        || types.type_at(0) != self.ty
                        || !matches!(*ck.expr_ty(parent).kind(),ty::Ref(_,t,m) if t==bytes && m==self.access)
                        || (mutable && !self.views.is_empty())
                    {
                        return None;
                    }
                    self.views.push(seg.ident.span);
                    return Some(());
                }
                (id, args, 1)
            }
            ExprKind::Call(f, args) => {
                let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
                (id, args, 0)
            }
            _ => return None,
        };
        if self.access.is_mut() || !target.is_local() || ck.expr_ty(e) != ck.expr_ty_adjusted(e) {
            return None;
        }
        let pos = args.iter().position(|x| x.hir_id == e.hir_id)?;
        self.next.push((e.span, target, index + pos));
        Some(())
    }
}
