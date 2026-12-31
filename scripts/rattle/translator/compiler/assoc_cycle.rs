//! Find an associated item whose equality goes through a local record
//! back to a different projection of the same trait. All edges here
//! are resolved types. The source pass also checks the spelling of
//! each edge and will leave an unrecognized cycle to the compiler.
use super::{DefKind, TyCtxt, hir, location, ty};
use hir::def_id::DefId;

fn variable(t: ty::Ty<'_>, index: u32) -> bool {
    matches!(t.kind(),ty::Param(p) if p.index==index)
}

fn projection(t: ty::Ty<'_>) -> Option<(DefId, ty::GenericArgsRef<'_>)> {
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *t.kind() else { return None };
    Some((def_id, args))
}

fn marker<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(a, args) = *t.kind() else { return None };
    (a.is_phantom_data() && args.len() == 1 && tcx.lang_items().phantom_data() == Some(a.did()))
        .then(|| args.type_at(0))
}

fn field(tcx: TyCtxt<'_>, owner: DefId, lifted: bool) -> Option<(DefId, DefId)> {
    if tcx.def_kind(owner) != DefKind::Struct || tcx.generics_of(owner).count() != 2 + usize::from(lifted) {
        return None;
    }
    let mut found = None;
    for f in tcx.adt_def(owner).all_fields() {
        let v = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
        if !v.walk().filter_map(|a| a.as_type()).any(|t| variable(t, 1)) {
            continue;
        }
        let ty::Adt(adt, args) = *v.kind() else { return None };
        if found.is_some()
            || tcx.parent(adt.did()) != tcx.parent(owner)
            || args.len() != 2 + usize::from(lifted)
            || !args.iter().enumerate().all(|(i, a)| a.as_type().is_some_and(|t| variable(t, i as u32)))
        {
            return None;
        }
        found = Some((f.did, adt.did()));
    }
    found
}

fn obligation(tcx: TyCtxt<'_>, owner: DefId, tr: DefId, lifted: bool) -> bool {
    let args = ty::GenericArgs::identity_for_item(tcx, owner);
    tcx.explicit_clauses_of(owner).instantiate_own(tcx, args).any(|(p, _)| {
        let Some(t) = p.skip_norm_wip().as_trait_clause().and_then(|t| t.no_bound_vars()) else { return false };
        let r = t.trait_ref;
        r.def_id == tr
            && r.args.len() == 2 + usize::from(lifted)
            && r.args.iter().all(|a| a.as_type().is_some())
            && variable(r.self_ty(), 1)
            && variable(r.args.type_at(1), 0)
            && (!lifted || variable(r.args.type_at(2), 2))
    })
}

struct Family {
    owner: DefId,
    data: DefId,
    stack: DefId,
    row: DefId,
    inner: DefId,
    record_field: DefId,
    projection_field: DefId,
    lifted: bool,
    equality: DefId,
    container: DefId,
}

impl Family {
    fn identify(tcx: TyCtxt<'_>, owner: DefId) -> Option<Self> {
        if tcx.def_kind(owner) != DefKind::Trait
            || tcx.generics_of(owner).count() != 2
            || !matches!(
                tcx.generics_of(owner).param_at(1, tcx).kind,
                ty::GenericParamDefKind::Type { has_default: false, .. }
            )
        {
            return None;
        }
        let members: Vec<_> = tcx.associated_items(owner).in_definition_order().map(|m| m.def_id).collect();
        let [a, b] = members.as_slice() else { return None };
        if members.iter().any(|&id| tcx.def_kind(id) != DefKind::AssocTy || tcx.generics_of(id).count() != 2) {
            return None;
        }
        let mut result = None;
        for (stack, data) in [(*a, *b), (*b, *a)] {
            for &(p, _) in tcx.explicit_item_bounds(stack).skip_binder() {
                let Some(eq) = p.as_projection_clause().and_then(|c| c.no_bound_vars()) else { continue };
                let Some(t) = eq.term.as_type() else { continue };
                let ty::Adt(adt, args) = *t.kind() else { continue };
                if !matches!(args.len(), 2 | 3)
                    || !args.iter().all(|arg| arg.as_type().is_some())
                    || !variable(args.type_at(0), 1)
                    || !variable(args.type_at(1), 0)
                    || projection(eq.self_ty()).map(|(id, _)| id) != Some(stack)
                {
                    continue;
                }
                let lifted = args.len() == 3;
                if lifted {
                    let (d, params) = projection(marker(tcx, args.type_at(2))?)?;
                    if d != data
                        || params.len() != 2
                        || !variable(params.type_at(0), 0)
                        || !variable(params.type_at(1), 1)
                    {
                        return None;
                    }
                }
                let row = adt.did();
                if tcx.parent(row) != tcx.parent(owner) {
                    continue;
                }
                let (record_field, inner) = field(tcx, row, lifted)?;
                if tcx.def_kind(inner) != DefKind::Struct
                    || row == inner
                    || tcx.generics_of(inner).count() != args.len()
                {
                    return None;
                }
                let [f] = tcx.adt_def(inner).non_enum_variant().fields.raw.as_slice() else { return None };
                let value = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
                let ty::Adt(container, inside) = *value.kind() else { return None };
                if inside.len() != 1 {
                    return None;
                }
                let (projected, parameters) = projection(inside[0].as_type()?)?;
                // The field can be a projection of an unrelated trait, including
                // one with a lifetime or const parameter in the corresponding slot.
                if parameters.len() != args.len()
                    || !parameters.iter().all(|arg| arg.as_type().is_some())
                    || !variable(parameters.type_at(0), 1)
                    || !variable(parameters.type_at(1), 0)
                    || (lifted && !variable(parameters.type_at(2), 2))
                {
                    return None;
                }
                let bound = tcx.trait_of_assoc(projected)?;
                if (!lifted && projected != data)
                    || (lifted
                        && (tcx.parent(bound) != tcx.parent(owner) || tcx.item_name(projected).as_str() != "Projected"))
                    || !obligation(tcx, row, bound, lifted)
                    || !obligation(tcx, inner, bound, lifted)
                    || result.is_some()
                {
                    return None;
                }
                if lifted {
                    witness(tcx, owner, data, bound, projected)?;
                }
                result = Some(Self {
                    owner,
                    data,
                    stack,
                    row,
                    inner,
                    record_field,
                    projection_field: f.did,
                    lifted,
                    equality: eq.def_id(),
                    container: container.did(),
                });
            }
        }
        result
    }

    fn describe(&self, tcx: TyCtxt<'_>) -> Option<Vec<String>> {
        let at = |d| tcx.def_ident_span(d).map(|s| location(tcx, s));
        let name = |d| tcx.def_path(d).to_string_no_crate_verbose();
        let key = name(self.owner);
        let state = if self.lifted { "lifted" } else { "cycle" };
        let stable = |d: DefId| if d.is_local() { name(d) } else { format!("{:?}", tcx.def_path_hash(d)) };
        let mut lines = vec![format!(
            "family\t{state}\t{key}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            at(self.owner)?,
            at(self.data)?,
            at(self.stack)?,
            at(self.row)?,
            at(self.inner)?,
            at(self.record_field)?,
            at(self.projection_field)?,
            stable(self.equality),
            stable(self.container)
        )];
        for id in tcx.all_impls(self.owner) {
            if !id.is_local() || tcx.parent(id) != tcx.parent(self.owner) {
                return None;
            }
            let item = tcx
                .associated_items(id)
                .in_definition_order()
                .find(|m| m.trait_item_def_id() == Some(self.stack))?
                .def_id;
            let output = tcx.type_of(item).instantiate_identity().skip_norm_wip();
            let tr = tcx.impl_trait_ref(id).skip_binder();
            let mut fields = output.walk().filter_map(|arg| arg.as_type()).filter_map(|t| match *t.kind() {
                ty::Adt(a, args) if a.did() == self.row => Some(args),
                _ => None,
            });
            let args = fields.next()?;
            if fields.next().is_some()
                || args.len() != 2 + usize::from(self.lifted)
                || args.type_at(0) != tr.args.type_at(1)
                || args.type_at(1) != tr.self_ty()
            {
                return None;
            }
            if self.lifted {
                marker(tcx, args.type_at(2))?;
            }
            lines.push(format!("storage\t{key}\t{}\t{}", at(item)?, name(id)));
        }
        let eq = tcx.lang_items().eq_trait()?;
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if tcx.parent(id) != tcx.parent(self.owner) {
                continue;
            }
            match tcx.def_kind(id) {
                DefKind::Impl { of_trait } => {
                    let ty::Adt(d, _) = *tcx.type_of(id).instantiate_identity().skip_norm_wip().kind() else {
                        continue;
                    };
                    if d.did() != self.inner {
                        continue;
                    }
                    let which = if !of_trait {
                        "inherent"
                    } else {
                        let target = tcx.impl_trait_ref(id).skip_binder().def_id;
                        if target == eq {
                            "PartialEq"
                        } else if tcx.parent(target) == tcx.parent(eq) && tcx.item_name(target) == rustc_span::sym::Eq {
                            "Eq"
                        } else {
                            continue;
                        }
                    };
                    lines.push(format!("methods\t{key}\t{}\t{which}", location(tcx, tcx.def_span(id))));
                }
                DefKind::Struct => {
                    for f in tcx.adt_def(id).all_fields() {
                        let t = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
                        let ty::Ref(_, ty, hir::Mutability::Mut) = *t.kind() else { continue };
                        let ty::Adt(c, args) = *ty.kind() else { continue };
                        if !c.did().is_local()
                            || tcx.parent(c.did()) != tcx.parent(self.owner)
                            || args.len() != 2
                            || !args.iter().all(|a| a.as_type().is_some())
                            || projection(args.type_at(0)).is_none()
                            || !matches!(args.type_at(1).kind(), ty::Param(_))
                            || !obligation(tcx, c.did(), self.owner, false)
                        {
                            continue;
                        }
                        lines.push(format!("borrow\t{key}\t{}\t{}\t{}", at(id)?, at(f.did)?, name(c.did())));
                    }
                }
                _ => (),
            }
        }
        Some(lines)
    }
}

fn witness(tcx: TyCtxt<'_>, owner: DefId, data: DefId, bound: DefId, projected: DefId) -> Option<()> {
    let args = ty::GenericArgs::identity_for_item(tcx, owner);
    let mut equal = false;
    for (pred, _) in tcx.explicit_clauses_of(owner).instantiate_own(tcx, args) {
        let Some(eq) = pred.skip_norm_wip().as_projection_clause().and_then(|p| p.no_bound_vars()) else { continue };
        if eq.def_id() != projected {
            continue;
        }
        let a = eq.projection_term.args;
        let out = eq.term.as_type()?;
        if a.len() != 3
            || !a.iter().all(|arg| arg.as_type().is_some())
            || !variable(a.type_at(0), 0)
            || !variable(a.type_at(1), 1)
            || marker(tcx, a.type_at(2))? != out
            || projection(out)? != (data, args)
            || equal
        {
            return None;
        }
        equal = true;
    }
    if !equal {
        return None;
    }
    let mut impls = tcx.all_impls(bound);
    let id = impls.next()?;
    if impls.next().is_some() || id.krate != owner.krate || tcx.generics_of(id).count() != 3 {
        return None;
    }
    let r = tcx.impl_trait_ref(id).skip_binder();
    if r.args.len() != 3
        || !r.args.iter().all(|arg| arg.as_type().is_some())
        || !variable(r.self_ty(), 1)
        || !variable(r.args.type_at(1), 0)
        || !variable(marker(tcx, r.args.type_at(2))?, 2)
    {
        return None;
    }
    let v = tcx.associated_items(id).in_definition_order().find(|m| m.trait_item_def_id() == Some(projected))?;
    variable(tcx.type_of(v.def_id).instantiate_identity().skip_norm_wip(), 2).then_some(())
}

// A consumer may implement another crate's recursive trait. Nominal
// re-exports don't affect the identities here. A consumer of the alias
// outside of an impl needs no edit.
fn external(tcx: TyCtxt<'_>, id: DefId) -> Option<()> {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if tr.def_id.is_local() || tr.args.len() != 2 || tr.args[1].as_type().is_none() {
        return None;
    }
    let mut definitions =
        tcx.associated_items(id).in_definition_order().filter(|m| tcx.def_kind(m.def_id) == DefKind::AssocTy);
    let pair = [definitions.next()?, definitions.next()?];
    if definitions.next().is_some() {
        return None;
    }
    let family = Family::identify(tcx, tr.def_id)?;
    let value = pair.iter().find(|a| a.trait_item_def_id() == Some(family.stack))?.def_id;
    let v = tcx.type_of(value).instantiate_identity().skip_norm_wip();
    let mut targets = v.walk().filter_map(|t| {
        let ty::Adt(a, args) = *t.as_type()?.kind() else { return None };
        (a.did() == family.row).then_some(args)
    });
    let args = targets.next()?;
    if targets.next().is_some()
        || args.len() != 2 + usize::from(family.lifted)
        || args.type_at(0) != tr.args.type_at(1)
        || args.type_at(1) != tr.self_ty()
    {
        return None;
    }
    let state = if family.lifted {
        marker(tcx, args.type_at(2))?;
        "lifted"
    } else {
        "cycle"
    };
    let row = tcx.item_name(family.row);
    let row = if family.lifted { row.as_str().strip_prefix("__RtAssociated")? } else { row.as_str() };
    println!(
        "assoc_client\t{state}\t{}\t{}\t{}\t{}\t{row}\t{}\t{}",
        tcx.crate_name(tr.def_id.krate),
        tcx.def_path(tr.def_id).to_string_no_crate_verbose(),
        tcx.def_path(id).to_string_no_crate_verbose(),
        location(tcx, tcx.def_ident_span(value)?),
        tcx.item_name(family.data),
        tcx.item_name(family.stack)
    );
    Some(())
}

pub fn discover(tcx: TyCtxt<'_>, id: DefId) {
    if tcx.def_kind(id) == (DefKind::Impl { of_trait: true }) {
        external(tcx, id);
    }
    if let Some(f) = Family::identify(tcx, id)
        && let Some(lines) = f.describe(tcx)
    {
        for line in lines {
            println!("assoc_cycle\t{line}");
        }
    }
}
