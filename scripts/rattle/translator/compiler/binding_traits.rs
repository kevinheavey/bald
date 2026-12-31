//! Keep the provider's real derives. For a small set of manual trait
//! bodies recover candidate field operations, then require the regenerated
//! method to have the same typed MIR in both consumer configurations.
use super::{DefKind, Res, TyCtxt, bindings::modules, hir::def_id::DefId, projection, ty};
use rustc_middle::mir::{BorrowKind, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind};
use rustc_span::hygiene::{ExpnKind, MacroKind};
use std::collections::BTreeSet;
pub(super) fn core_trait(tcx: TyCtxt<'_>, section: &str, name: &str) -> Option<DefId> {
    let core = tcx.lang_items().sized_trait()?.krate;
    let module = super::external_module(tcx, core.as_def_id(), section)?;
    tcx.module_children(module).iter().find_map(|child| {
        let Res::Def(DefKind::Trait, t) = child.res else { return None };
        (child.vis.is_public() && child.ident.name.as_str() == name && t.krate == core).then_some(t)
    })
}

// The trial uses a separate metadata identity. Normalize only nominal
// occurrences of this provider's records, retaining their full definition
// paths. Never collapse different instantiations of a generic wrapper.
fn operations<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, owner: DefId) -> Option<String> {
    use ty::{TypeFoldable, TypeFolder, TypeSuperFoldable};
    struct Nominal<'tcx> {
        tcx: TyCtxt<'tcx>,
        owner: DefId,
        ok: bool,
    }
    impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Nominal<'tcx> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn fold_ty(&mut self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
            if let ty::Adt(def, args) = *t.kind()
                && def.did().krate == self.owner.krate
            {
                let id = def.did();
                if !def.is_struct()
                    || !args.is_empty()
                        && (id != self.owner || self.tcx.type_of(id).instantiate_identity().skip_norm_wip() != t)
                {
                    self.ok = false;
                    return t;
                }
                let Some(path) = modules(self.tcx, id) else {
                    self.ok = false;
                    return t;
                };
                let key = format!("{}::{}#{}", path, self.tcx.item_name(id), args.len());
                return ty::Ty::new_param(self.tcx, 3, rustc_span::Symbol::intern(&key));
            }
            t.super_fold_with(self)
        }
    }
    if !tcx.is_mir_available(id)
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || !tcx.promoted_mir(id).is_empty()
    {
        return None;
    }
    let body = tcx.optimized_mir(id);
    if body.arg_count != 2 || body.coroutine.is_some() || body.spread_arg.is_some() {
        return None;
    }
    let mut f = Nominal { tcx, owner, ok: true };
    let body = body.clone().fold_with(&mut f);
    if !f.ok {
        return None;
    }
    projection::body_hash(tcx, body)
}

// This is a candidate extractor. Reject any difference (including
// side effects, branch destinations or local copies) at binding replay.
fn manual(
    tcx: TyCtxt<'_>,
    owner: DefId,
    imp: DefId,
    name: &str,
    wrapper: bool,
) -> Option<(&'static str, String, String)> {
    let mut items = tcx.associated_items(imp).in_definition_order();
    if name == "Eq" && items.next().is_none() {
        return Some(("marker", String::new(), "-".into()));
    }
    let method = items.next()?.def_id;
    let expected = match name {
        "PartialEq" => "eq",
        "Hash" => "hash",
        "Debug" if wrapper => "fmt",
        _ => return None,
    };
    if items.next().is_some()
        || tcx.item_name(method).as_str() != expected
        || tcx.generics_of(method).count() != usize::from(wrapper) + usize::from(name == "Hash")
    {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(method);
    if attrs.symbol_name.is_some()
        || attrs.linkage.is_some()
        || attrs.link_section.is_some()
        || !attrs.target_features.is_empty()
        || !attrs.flags.is_empty()
        || !matches!(attrs.inline, rustc_attr_ir::InlineAttr::None)
    {
        return None;
    }
    let hash = operations(tcx, method, owner)?;
    let body = tcx.optimized_mir(method);
    let def = tcx.adt_def(owner);
    let mut read = Vec::new();
    let mut copied = 0;
    let mut calls = vec![];
    for block in body.basic_blocks.iter() {
        for stmt in &block.statements {
            let StatementKind::Assign(pair) = &stmt.kind else { continue };
            let (place, copy) = match &pair.1 {
                Rvalue::Use(Operand::Copy(p), _) => (*p, true),
                Rvalue::Ref(_, BorrowKind::Shared, p) => (*p, false),
                _ => continue,
            };
            if place.local.as_usize() == 1
                && let [ProjectionElem::Deref, ProjectionElem::Field(i, _)] = place.projection.as_slice()
            {
                let member = def.non_enum_variant().fields.raw.get(i.as_usize())?;
                read.push(member.name.to_string());
                copied += usize::from(copy);
            }
        }
        if let TerminatorKind::Call { func, .. } = &block.terminator().kind {
            let (callee, _) = func.const_fn_def()?;
            if callee.krate != tcx.lang_items().sized_trait()?.krate {
                return None;
            }
            calls.push(tcx.item_name(callee).to_string());
        }
    }
    let form = match name {
        "Debug" if wrapper && read.is_empty() && calls == ["type_name", "find", "unwrap", "index", "pad"] => {
            "type_name"
        }
        "PartialEq" | "Hash" if wrapper && read.is_empty() && calls.is_empty() && body.basic_blocks.len() == 1 => {
            "ignore"
        }
        "PartialEq" if !wrapper && !read.is_empty() && calls.iter().all(|s| s == "eq") => "compare",
        "Hash" if !wrapper && !read.is_empty() && calls.len() == read.len() && calls.iter().all(|s| s == "hash") => {
            if copied == 0 {
                "borrow"
            } else if copied == read.len() {
                "copy"
            } else {
                return None;
            }
        }
        _ => return None,
    };
    Some((form, read.join(","), hash))
}

pub(super) fn record(tcx: TyCtxt<'_>, id: DefId, result: &mut BTreeSet<String>) {
    let Some(path) = modules(tcx, id) else {
        return;
    };
    let prefix = format!("record-trait\t{path}\t{}\t", tcx.item_name(id));
    if result.range(prefix.clone()..).next().is_some_and(|s| s.starts_with(&prefix)) {
        return;
    }
    let owner = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let generic = tcx.generics_of(id).count();
    let mut equality = false;
    for (section, kind) in [("fmt", "Debug"), ("cmp", "PartialEq"), ("cmp", "Eq"), ("hash", "Hash")] {
        if kind == "Eq" && !equality {
            continue;
        }
        let Some(tr) = core_trait(tcx, section, kind) else { continue };
        tcx.for_each_relevant_impl(tr, owner, |imp| {
            if imp.krate != id.krate
                || tcx.generics_of(imp).count() != generic
                || tcx.impl_polarity(imp) != ty::ImplPolarity::Positive
                || tcx.type_of(imp).instantiate_identity().skip_norm_wip() != owner
            {
                return;
            }
            let target = tcx.impl_trait_ref(imp).skip_binder();
            if target.def_id != tr
                || target.args.len() != if kind == "PartialEq" { 2 } else { 1 }
                || target.args.types().any(|t| t != owner)
            {
                return;
            }
            let expansion = tcx.def_span(imp).ctxt().outer_expn_data();
            let item = if tcx.is_automatically_derived(imp) {
                if generic != 0
                    || !matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, _))
                    || !expansion
                        .macro_def_id
                        .is_some_and(|origin| origin.krate == tr.krate && tcx.item_name(origin) == tcx.item_name(tr))
                {
                    return;
                }
                format!("{prefix}{kind}\tderive\t\t-")
            } else {
                let Some((rule, fields, hash)) = manual(tcx, id, imp, kind, generic == 1) else {
                    return;
                };
                format!("{prefix}{kind}\t{rule}\t{fields}\t{hash}")
            };
            equality |= kind == "PartialEq";
            result.insert(item);
        });
    }
}
