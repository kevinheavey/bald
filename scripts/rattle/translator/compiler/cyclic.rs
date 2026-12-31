//! Limit cyclic ownership to one private, monomorphic Rust payload.
//! Normalize only the two handles and their three inherent operations
//! in a copy for comparison. No generated code uses that substitution.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, external_module, hir, location, ty};
use hir::def_id::DefId;
use rustc_middle::mir::{self, TerminatorKind};
use rustc_span::sym;
use ty::{Ty, TypeFoldable, TypeFolder, TypeSuperFoldable};

fn unique(mut iter: impl Iterator<Item = DefId>) -> Option<DefId> {
    let result = iter.next()?;
    iter.next().is_none().then_some(result)
}

fn private(tcx: TyCtxt<'_>, id: DefId) -> bool {
    id.is_local()
        && tcx.def_kind(id) == DefKind::Struct
        && tcx.def_kind(tcx.parent(id)) == DefKind::Mod
        && tcx.generics_of(id).count() == 0
        && !tcx.effective_visibilities(()).is_reachable(id.expect_local())
        && !tcx.def_span(id).from_expansion()
}

pub fn discover<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let ExprKind::Call(callee, [_]) = e.kind else { return };
    let ty::FnDef(id, _) = *ck.expr_ty(callee).kind() else { return };
    if tcx.def_kind(id) != DefKind::AssocFn {
        return;
    }
    let name = tcx.item_name(id);
    if !matches!(name.as_str(), "new_cyclic" | "downgrade") {
        return;
    }
    let Some(arc) = tcx.get_diagnostic_item(sym::Arc) else { return };
    if !tcx.impl_of_assoc(id).is_some_and(|imp| tcx.inherent_impls(arc).contains(&imp)) {
        return;
    }
    if let ty::Adt(_, args) = *ck.expr_ty(e).kind()
        && let ty::Adt(def, _) = *args.type_at(0).kind()
        && private(tcx, def.did())
        && let Some(decl) = tcx.def_ident_span(def.did())
    {
        if name.as_str() == "new_cyclic" {
            let Some(weak) = exported(tcx, "sync", "Weak") else {
                println!("cyclic_block\tmissing standard Weak");
                return;
            };
            for item in tcx.hir_free_items() {
                let owner = item.owner_id.to_def_id();
                if tcx.def_kind(owner) != DefKind::Struct {
                    continue;
                }
                for field in tcx.adt_def(owner).all_fields() {
                    let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                    if let ty::Adt(handle, params) = *ty.kind()
                        && (handle.did() == arc || handle.did() == weak)
                        && params.type_at(0) == args.type_at(0)
                    {
                        let field_site = tcx.def_ident_span(field.did).map(|s| location(tcx, s)).unwrap_or_default();
                        println!("cyclic_field\t{field_site}\t{}", tcx.item_name(handle.did()));
                    }
                }
            }
        }
        println!(
            "cyclic_call\t{name}\t{}\t{}\t{}\t{}\t{:?}",
            location(tcx, callee.span),
            location(tcx, callee.span.shrink_to_hi()),
            location(tcx, decl),
            tcx.item_name(def.did()),
            tcx.def_path_hash(def.did())
        );
    } else if name.as_str() == "new_cyclic" {
        println!("cyclic_block\t{}", location(tcx, callee.span));
    }
}

fn exported(tcx: TyCtxt<'_>, group: &str, name: &str) -> Option<DefId> {
    let root = tcx.get_diagnostic_item(sym::HashMap)?.krate.as_def_id();
    let module = external_module(tcx, root, group)?;
    unique(tcx.module_children(module).iter().filter_map(|child| {
        if child.vis.is_public()
            && child.ident.name.as_str() == name
            && let Res::Def(DefKind::Struct, id) = child.res
        {
            Some(id)
        } else {
            None
        }
    }))
}

fn method(tcx: TyCtxt<'_>, adt: DefId, name: &str) -> Option<DefId> {
    unique(tcx.inherent_impls(adt).iter().flat_map(|&imp| {
        tcx.associated_items(imp).in_definition_order().filter_map(|i| {
            (tcx.def_kind(i.def_id) == DefKind::AssocFn && tcx.item_name(i.def_id).as_str() == name).then_some(i.def_id)
        })
    }))
}

pub(super) struct Mapping<'tcx> {
    tcx: TyCtxt<'tcx>,
    module: DefId,
    payload: Ty<'tcx>,
    global: Ty<'tcx>,
    handles: [(DefId, DefId); 2],
    calls: [(DefId, DefId); 3],
}

impl<'tcx> Mapping<'tcx> {
    pub(super) fn new(tcx: TyCtxt<'tcx>) -> Option<Self> {
        let named = |kind, name: &str, parent: Option<DefId>| {
            unique(tcx.hir_free_items().map(|id| id.owner_id.to_def_id()).filter(|&id| {
                tcx.def_kind(id) == kind
                    && tcx.item_name(id).as_str() == name
                    && parent.is_none_or(|parent| tcx.parent(id) == parent)
            }))
        };
        let module = named(DefKind::Mod, "__bald_cycle", None)?;
        let owner = named(DefKind::Struct, "Owner", Some(module))?;
        let observer = named(DefKind::Struct, "Observer", Some(module))?;
        let arc = exported(tcx, "sync", "Arc")?;
        let weak = exported(tcx, "sync", "Weak")?;
        let allocator = exported(tcx, "alloc", "Global")?;
        if Some(arc) != tcx.get_diagnostic_item(sym::Arc) || arc.krate != weak.krate || arc.krate != allocator.krate {
            return None;
        }
        let global = Ty::new_adt(tcx, tcx.adt_def(allocator), ty::GenericArgs::empty());
        let handles = [(owner, arc), (observer, weak)];
        let calls = [
            (method(tcx, owner, "new_cyclic")?, method(tcx, arc, "new_cyclic")?),
            (method(tcx, owner, "downgrade")?, method(tcx, arc, "downgrade")?),
            (method(tcx, observer, "upgrade")?, method(tcx, weak, "upgrade")?),
        ];
        let mut payload = None;
        for &id in tcx.mir_keys(()) {
            if tcx.is_descendant_of(id.to_def_id(), module)
                || !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
            {
                continue;
            }
            for bb in tcx.optimized_mir(id).basic_blocks.iter() {
                if let TerminatorKind::Call { func, .. } = &bb.terminator().kind
                    && let Some((target, args)) = func.const_fn_def()
                    && target == calls[0].0
                    && payload.replace(args.type_at(0)).is_some()
                {
                    return None;
                }
            }
        }
        let payload = payload?;
        let ty::Adt(def, _) = *payload.kind() else { return None };
        if !private(tcx, def.did()) || tcx.parent(def.did()) != tcx.parent(module) {
            return None;
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let option = tcx.adt_def(tcx.lang_items().option_type()?);
        for (local, standard) in handles {
            let a = Ty::new_adt(tcx, tcx.adt_def(local), tcx.mk_args(&[payload.into()]));
            let b = Ty::new_adt(tcx, tcx.adt_def(standard), tcx.mk_args(&[payload.into(), global.into()]));
            let opt = |arg: Ty<'tcx>| Ty::new_adt(tcx, option, tcx.mk_args(&[arg.into()]));
            for (x, y) in [(a, b), (opt(a), opt(b))] {
                let p = tcx.layout_of(env.as_query_input(x)).ok()?;
                let q = tcx.layout_of(env.as_query_input(y)).ok()?;
                if p.size.bytes() != 8
                    || p.align.abi.bytes() != 8
                    || p.size != q.size
                    || p.align != q.align
                    || p.backend_repr != q.backend_repr
                {
                    return None;
                }
            }
        }
        Some(Self { tcx, module, payload, global, handles, calls })
    }
    pub(super) fn helper(&self, id: DefId) -> bool {
        self.tcx.is_descendant_of(id, self.module)
    }

    // Option::map_or_else consumes the owner once and calls a single
    // closure. Limit this to the private payload, with an unchanged
    // result type and two local closure bodies in the MIR comparison.
    fn map_or_else(&self, before: ty::GenericArgsRef<'tcx>, after: ty::GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tcx;
        if before.len() != 4 || after.len() != 4 || before[1] != after[1] {
            return false;
        }
        let (owner, arc) = self.handles[0];
        let handle = |arg: ty::GenericArg<'tcx>, id| {
            arg.as_type().is_some_and(|t| {
                matches!(*t.kind(), ty::Adt(adt, args)
                if adt.did()==id && args.type_at(0)==self.payload)
            })
        };
        handle(before[0], owner)
            && handle(after[0], arc)
            && [2, 3].into_iter().all(|index| {
                let (Some(a), Some(b)) = (before[index].as_type(), after[index].as_type()) else { return false };
                let (ty::Closure(def, _), ty::Closure(other, _)) = (*a.kind(), *b.kind()) else { return false };
                def == other && def.as_local().is_some_and(|k| tcx.mir_keys(()).contains(&k)) && !self.helper(def)
            })
    }

    // In addition to the three inherent methods, accept the standard
    // Clone and Deref operations and a narrow set of observers. Reject
    // generic code that could inspect or dispatch on a handle's identity.
    fn allowed(&self, id: DefId, before: ty::GenericArgsRef<'tcx>, after: ty::GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tcx;
        if self.helper(id) {
            return false;
        }
        // A closure capturing a handle remains a closure with the same
        // definition. Its own body is checked separately.
        if before
            .iter()
            .zip(after.iter())
            .all(|(a, b)| a == b || a.as_type().is_some_and(|t| matches!(t.kind(), ty::Closure(..))))
        {
            return true;
        }
        if tcx.is_diagnostic_item(sym::mem_drop, id) {
            return true;
        }
        if tcx.def_kind(id) != DefKind::AssocFn {
            return false;
        }
        let trait_id = tcx.trait_of_assoc(id);
        match tcx.item_name(id).as_str() {
            "clone" => trait_id.is_some() && trait_id == tcx.lang_items().clone_trait(),
            "deref" => trait_id.is_some() && trait_id == tcx.lang_items().deref_trait(),
            name @ ("unwrap" | "is_some" | "is_none" | "map_or_else") => {
                (name != "map_or_else" || self.map_or_else(before, after))
                    && tcx
                        .lang_items()
                        .option_type()
                        .is_some_and(|o| tcx.impl_of_assoc(id).is_some_and(|imp| tcx.inherent_impls(o).contains(&imp)))
            }
            _ => false,
        }
    }

    pub(super) fn canonical(&self, body: &mir::Body<'tcx>) -> Option<mir::Body<'tcx>> {
        let mut rewrite = Redirect { mapping: self, invalid: false };
        for bb in body.basic_blocks.iter() {
            for statement in &bb.statements {
                if let mir::StatementKind::Assign(pair) = &statement.kind
                    && let mir::Rvalue::Cast(_, operand, target) = &pair.1
                {
                    let input = operand.ty(&body.local_decls, self.tcx);
                    if input != input.fold_with(&mut rewrite) || *target != target.fold_with(&mut rewrite) {
                        return None;
                    }
                }
            }
        }
        let normalized = body.clone().fold_with(&mut rewrite);
        (!rewrite.invalid).then_some(normalized)
    }
}

struct Redirect<'a, 'tcx> {
    mapping: &'a Mapping<'tcx>,
    invalid: bool,
}
impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Redirect<'_, 'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.mapping.tcx
    }
    fn fold_ty(&mut self, t: Ty<'tcx>) -> Ty<'tcx> {
        let m = self.mapping;
        let tcx = m.tcx;
        let after = t.super_fold_with(self);
        match *after.kind() {
            ty::Adt(adt, args) => {
                if m.handles.iter().any(|&(_, std)| std == adt.did()) && args.type_at(0) == m.payload {
                    // An unedited alias or second constructor survived.
                    self.invalid = true;
                }
                let Some(&(_, std)) = m.handles.iter().find(|x| x.0 == adt.did()) else { return after };
                self.invalid |= args.len() != 1 || args.type_at(0) != m.payload;
                Ty::new_adt(tcx, tcx.adt_def(std), tcx.mk_args(&[m.payload.into(), m.global.into()]))
            }
            ty::FnDef(id, args) => {
                let Some(&(_, std)) = m.calls.iter().find(|x| x.0 == id) else {
                    let ty::FnDef(_, before) = *t.kind() else { unreachable!() };
                    if !m.allowed(id, before.skip_binder(), args.skip_binder()) {
                        eprintln!("unreviewed cyclic call {}", tcx.def_path_str(id));
                        self.invalid = true;
                    }
                    return after;
                };
                let constructor = id == m.calls[0].0;
                let actual = args.skip_binder();
                self.invalid |= actual.len() != if constructor { 2 } else { 1 }
                    || actual.type_at(0) != m.payload
                    || tcx.generics_of(std).count() != 2;
                let formal = if constructor {
                    args
                } else {
                    args.map_bound(|_| tcx.mk_args(&[m.payload.into(), m.global.into()]))
                };
                Ty::new_fn_def(tcx, std, formal)
            }
            ty::RawPtr(..) if t != after => {
                self.invalid = true;
                after
            }
            _ => after,
        }
    }
}
