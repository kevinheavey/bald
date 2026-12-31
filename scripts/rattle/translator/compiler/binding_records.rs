//! Compiler evidence for fixed-layout C records used through pointers.
use super::{
    TyCtxt,
    bindings::{integer, modules, pointers, scalar},
    hir::def_id::DefId,
    ty,
};
use rustc_middle::ty::consts::ConstExt;
use std::collections::{BTreeSet, HashMap, HashSet};

pub(super) fn builtin_clone<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, t: ty::Ty<'tcx>) -> Option<()> {
    let mut cloned = false;
    let clone_trait = tcx.lang_items().clone_trait()?;
    tcx.for_each_relevant_impl(clone_trait, t, |imp| {
        use rustc_span::hygiene::{ExpnKind, MacroKind};
        let expn = tcx.def_span(imp).ctxt().outer_expn_data();
        if tcx.generics_of(imp).count() == tcx.generics_of(id).count()
            && tcx.type_of(imp).instantiate_identity().skip_norm_wip()
                == tcx.type_of(id).instantiate_identity().skip_norm_wip()
            && tcx.is_automatically_derived(imp)
            && matches!(expn.kind, ExpnKind::Macro(MacroKind::Derive, _))
            && expn
                .macro_def_id
                .is_some_and(|id| id.krate == clone_trait.krate && tcx.item_name(id) == tcx.item_name(clone_trait))
        {
            cloned = true;
        }
    });
    cloned.then_some(())
}

// An OS-written slot can be left uninitialized. Keep the provider's
// own distinct type around MaybeUninit and its field privacy. Never
// replace the slot with an initialized scalar or manufacture a value.
fn private_slot<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, children: &mut HashMap<DefId, String>) -> Option<String> {
    let ty::Adt(def, args) = *t.kind() else { return None };
    let id = def.did();
    let [param] = tcx.generics_of(id).own_params.as_slice() else { return None };
    if !matches!(param.kind, ty::GenericParamDefKind::Type { has_default: false, synthetic: false, .. })
        || tcx.generics_of(id).count() != 1
        || !def.is_struct()
        || !def.repr().transparent()
        || def.repr().packed()
        || def.repr().align.is_some()
        || def.repr().simd()
        || def.non_enum_variant().is_field_list_non_exhaustive()
        || !matches!(tcx.visibility(id),ty::Visibility::Restricted(s) if s.to_def_id()==id.krate.as_def_id())
    {
        return None;
    }
    let [slot] = def.non_enum_variant().fields.raw.as_slice() else { return None };
    let identity = ty::GenericArgs::identity_for_item(tcx, id);
    let original = identity.type_at(0);
    if slot.name.as_str() != "0"
        || !matches!(slot.vis,ty::Visibility::Restricted(s) if s.to_def_id()==tcx.parent(id))
        || tcx.type_of(slot.did).instantiate_identity().skip_norm_wip() != ty::Ty::new_maybe_uninit(tcx, original)
    {
        return None;
    }
    let clauses = tcx.clauses_of(id);
    let mut expected =
        [tcx.lang_items().copy_trait()?, tcx.lang_items().sized_trait()?].into_iter().collect::<HashSet<_>>();
    if clauses.parent.is_some() {
        return None;
    }
    for &(raw, _) in clauses.clauses {
        let bound = raw.as_trait_clause()?.no_bound_vars()?;
        if bound.polarity != ty::ClausePolarity::Positive
            || bound.trait_ref.self_ty() != original
            || !expected.remove(&bound.trait_ref.def_id)
        {
            return None;
        }
    }
    let env = ty::TypingEnv::fully_monomorphized();
    if !expected.is_empty() || t.needs_drop(tcx, env) || !tcx.type_is_copy_modulo_regions(env, t) {
        return None;
    }
    builtin_clone(tcx, id, t)?;
    let inner = args.type_at(0);
    let payload = integer_storage(tcx, inner)?;
    let a = tcx.layout_of(env.as_query_input(t)).ok()?;
    let b = tcx.layout_of(env.as_query_input(inner)).ok()?;
    if b.size.bytes() == 0 || a.size != b.size || a.align.abi != b.align.abi || a.fields.offset(0).bytes() != 0 {
        return None;
    }
    let path = modules(tcx, id)?;
    let name = tcx.item_name(id);
    children.entry(id).or_insert_with(|| format!("wrapper\t{path}\t{name}"));
    let sep = if path.is_empty() { "" } else { "::" };
    Some(format!("crate::{path}{sep}{name}<{payload}>"))
}

// Pointers to empty arrays are not an argument buffer. Preserve
// the exact array type for all checks, including the Rust control.
pub(super) fn referenced_integer<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<String> {
    let name = integer_storage(tcx, t)?;
    let env = ty::TypingEnv::fully_monomorphized();
    (tcx.layout_of(env.as_query_input(t)).ok()?.size.bytes() != 0).then_some(name)
}

pub(super) fn integer_storage<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<String> {
    match *t.kind() {
        ty::Array(elem, n) if integer(elem) => {
            // An anonymous const can reference the provider's private
            // constants. Evaluate it in the fully concrete Rust type.
            let env = ty::TypingEnv::fully_monomorphized();
            let len =
                tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(n)).ok()?.try_to_target_usize(tcx)?;
            Some(format!("[{elem}; {len}]"))
        }
        _ if integer(t) => Some(t.to_string()),
        _ => None,
    }
}

// A data view is a different claim from a C calling convention. The
// fields can be integers, thin pointers to integers or c_void, and
// fixed integer arrays. Records still cannot cross the ABI by value.
// Publish the nested declarations only after the whole record passed.
// A shared child may appear many times in the same field tree.
pub(super) fn record(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
) -> Option<String> {
    checked(tcx, id, names, result, false)
}

// Packed storage is an implementation detail of a projection. It is
// *never* a source declaration. During variadic replay, account for
// the concrete storage and conversions in all three snapshots, even
// when a caller only mentions them through an inferred field type.
fn storage(tcx: TyCtxt<'_>, id: DefId) -> Option<(String, u64)> {
    if !tcx.parent(id).is_crate_root() || !tcx.visibility(id).is_public() || tcx.generics_of(id).count() != 0 {
        return None;
    }
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let ty::Adt(def, args) = *t.kind() else { return None };
    let env = ty::TypingEnv::fully_monomorphized();
    if !def.is_struct()
        || !def.repr().transparent()
        || def.repr().align.is_some()
        || def.repr().packed()
        || def.non_enum_variant().is_field_list_non_exhaustive()
        || t.needs_drop(tcx, env)
        || !tcx.type_is_copy_modulo_regions(env, t)
    {
        return None;
    }
    let [f] = def.non_enum_variant().fields.raw.as_slice() else { return None };
    let ty::Array(byte, _) = *f.ty(tcx, args).skip_norm_wip().kind() else { return None };
    if f.name.as_str() != "0" || f.vis.is_public() || byte != tcx.types.u8 {
        return None;
    }
    builtin_clone(tcx, id, t)?;
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    let size = layout.size.bytes();
    if layout.fields.offset(0).bytes() != 0 || layout.align.abi.bytes() != 1 || !matches!(size, 1 | 2 | 4 | 8) {
        return None;
    }
    Some((format!("storage\t{}\t{size}", tcx.item_name(id)), size))
}

pub(super) fn conversion(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
) -> Option<String> {
    let imp = tcx.impl_of_assoc(id)?;
    if tcx.impl_is_of_trait(imp)
        || !tcx.is_const_fn(id)
        || !tcx.visibility(id).is_public()
        || tcx.generics_of(id).count() != 0
    {
        return None;
    }
    let t = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
    let ty::Adt(def, _) = *t.kind() else { return None };
    if def.did().krate != id.krate || !names.contains(&def.did()) {
        return None;
    }
    let (row, size) = storage(tcx, def.did())?;
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().no_bound_vars()?;
    let [arg] = *sig.inputs() else { return None };
    if !sig.safety().is_safe() || sig.c_variadic() || sig.abi() != rustc_abi::ExternAbi::Rust {
        return None;
    }
    let (op, word) = match (arg, sig.output()) {
        (a, b) if a == t && integer(b) => ("load", b),
        (a, b) if integer(a) && b == t => ("store", a),
        _ => return None,
    };
    let env = ty::TypingEnv::fully_monomorphized();
    if tcx.layout_of(env.as_query_input(word)).ok()?.size.bytes() != size {
        return None;
    }
    result.insert(row);
    Some(format!("conversion\t{}\t{}\t{op}\t{word}", tcx.item_name(def.did()), tcx.item_name(id)))
}

pub(super) fn checked(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
    replay: bool,
) -> Option<String> {
    let mut children = HashMap::new();
    let root = describe(tcx, id, names, &mut children, &mut HashSet::new(), replay)?;
    for item in children.keys().copied().chain(std::iter::once(id)) {
        super::binding_traits::record(tcx, item, result);
    }
    result.extend(children.into_values());
    Some(root)
}

// A C opaque pointer can be modeled by the Nomicon's zero-sized
// Rust marker. It has no C layout. Keep the non-Send, non-Sync and
// non-Unpin witnesses and never use their size as a buffer length.
fn opaque_marker<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, owner: ty::Ty<'tcx>) -> Option<String> {
    let ty::Adt(def, args) = *owner.kind() else { return None };
    let variant = def.non_enum_variant();
    let [unit, marker] = variant.fields.raw.as_slice() else { return None };
    if def.repr().packed()
        || variant.is_field_list_non_exhaustive()
        || !unit.ty(tcx, args).skip_norm_wip().is_unit()
        || [unit, marker]
            .into_iter()
            .any(|field| !matches!(field.vis,ty::Visibility::Restricted(parent) if parent.to_def_id()==tcx.parent(id)))
    {
        return None;
    }
    let marker_ty = marker.ty(tcx, args).skip_norm_wip();
    let ty::Adt(phantom, parameter) = *marker_ty.kind() else { return None };
    if Some(phantom.did()) != tcx.lang_items().phantom_data() || parameter.len() != 1 {
        return None;
    }
    let ty::Tuple(pair) = *parameter.type_at(0).kind() else { return None };
    let [pointer, pinned] = pair.as_slice() else { return None };
    if !matches!(*pointer.kind(),ty::RawPtr(t,m) if t==tcx.types.u8 && m.is_mut()) {
        return None;
    }
    let ty::Adt(pin, generics) = *pinned.kind() else { return None };
    let core = phantom.did().krate;
    let module = super::external_module(tcx, core.as_def_id(), "marker")?;
    if !generics.is_empty()
        || pin.did().krate != core
        || !tcx.module_children(module).iter().any(|item| {
            item.vis.is_public()
                && item.ident.name.as_str() == "PhantomPinned"
                && matches!(item.res,super::Res::Def(super::DefKind::Struct,d) if d==pin.did())
        })
    {
        return None;
    }
    for name in ["Send", "Sync", "Unpin"] {
        let tr = super::binding_traits::core_trait(tcx, "marker", name)?;
        let mut explicit = false;
        tcx.for_each_relevant_impl(tr, owner, |imp| explicit |= imp.krate == id.krate);
        if explicit {
            return None;
        }
    }
    Some(format!(
        "record\t{}\t{}\t0\t1\tprivate {}:():0,private {}:::core::marker::PhantomData<(*mut u8, ::core::marker::PhantomPinned)>:0\topaque",
        modules(tcx, id)?,
        tcx.item_name(id),
        unit.name,
        marker.name
    ))
}

fn describe(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    children: &mut HashMap<DefId, String>,
    active: &mut HashSet<DefId>,
    replay: bool,
) -> Option<String> {
    if replay && let Some((row, _)) = storage(tcx, id) {
        return Some(row);
    }
    if tcx.generics_of(id).count() != 0 || !active.insert(id) {
        return None;
    }
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let ty::Adt(def, args) = *t.kind() else { return None };
    let env = ty::TypingEnv::fully_monomorphized();
    let packed = def.repr().packed();
    if !def.is_struct()
        || !def.repr().c()
        || def.repr().pack.is_some_and(|v| v.bytes() != 1)
        || def.repr().align.is_some()
        || def.repr().simd()
        || t.needs_drop(tcx, env)
        || !tcx.type_is_copy_modulo_regions(env, t)
    {
        return None;
    }
    builtin_clone(tcx, id, t)?;
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    if layout.size.bytes() == 0 {
        if layout.align.abi.bytes() != 1
            || layout.fields.count() != 2
            || (0..2).any(|i| layout.fields.offset(i).bytes() != 0)
        {
            return None;
        }
        let row = opaque_marker(tcx, id, t)?;
        active.remove(&id);
        return Some(row);
    }
    let packing = if packed { "\tpacked" } else { "" };
    let exhaustiveness = if def.non_enum_variant().is_field_list_non_exhaustive() { "\tnon_exhaustive" } else { "" };
    let mut fields = vec![];
    for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
        let ty = f.ty(tcx, args).skip_norm_wip();
        // The packed pass rewrites primitive integer stores and loads.
        // By-value foreign ABI, nested packed records and payloads that
        // may be uninitialized require separate representations.
        if (packed && !integer(ty)) || matches!(ty.kind(),ty::Adt(adt,_) if adt.repr().packed()) {
            return None;
        }
        // Keep the defining module and the actual field visibility.
        // Other restricted scopes need a mapping of their own.
        let vis = if f.vis.is_public() {
            ""
        } else if matches!(f.vis,ty::Visibility::Restricted(parent) if parent.to_def_id() == tcx.parent(id)) {
            "private "
        } else {
            return None;
        };
        // A pointer has a known width, but erasing its target would lose
        // the field type. Check reachable records in the same provider
        // once, and reject pointer cycles explicitly.
        let (prefix, base) = pointers(ty);
        let ty = if let ty::Adt(child, params) = *base.kind()
            && params.is_empty()
            && child.did().krate == id.krate
            && names.contains(&child.did())
        {
            if child.repr().packed()
                || (prefix.is_empty() && tcx.layout_of(env.as_query_input(base)).ok()?.size.bytes() == 0)
            {
                return None;
            }
            if !children.contains_key(&child.did()) {
                let entry = describe(tcx, child.did(), names, children, active, replay)?;
                children.insert(child.did(), entry);
            }
            format!("{prefix}crate::{}", tcx.item_name(child.did()))
        } else {
            match *ty.kind() {
                ty::Array(..) => integer_storage(tcx, ty)?,
                ty::Adt(child, _) if !vis.is_empty() && child.did().krate == id.krate => {
                    private_slot(tcx, ty, children)?
                }
                _ => scalar(tcx, ty).or_else(|| super::bindings::callback(tcx, ty))?,
            }
        };
        fields.push(format!("{vis}{}:{ty}:{}", f.name, layout.fields.offset(i).bytes()));
    }
    active.remove(&id);
    Some(format!(
        "record\t{}\t{}\t{}\t{}\t{}{packing}{exhaustiveness}",
        modules(tcx, id)?,
        tcx.item_name(id),
        layout.size.bytes(),
        layout.align.abi.bytes(),
        fields.join(",")
    ))
}
