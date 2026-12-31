//! Reads of integer fields through a private C union. Match both the
//! original operation sequence and the form with MaybeUninit storage.
//! Nothing here infers offsets or active members from method names.
use super::{
    DefKind, TyCtxt,
    binding_records::{builtin_clone, integer_storage, record},
    bindings::{integer, modules, scalar},
    hir::def_id::DefId,
    ty,
};
use rustc_attr_ir::InlineAttr;
use rustc_middle::mir::{
    BorrowKind, Operand, Place, ProjectionElem, RawPtrKind, Rvalue, StatementKind, TerminatorKind, UnwindAction,
};
use std::collections::{BTreeSet, HashSet};

// Keep the complete straight-line operation sequence. A branch,
// assertion, extra read, cast, unwind edge or unrelated call must
// never disappear when the body is rendered from the verified fields.
enum Step<'tcx> {
    Live(usize),
    Dead(usize),
    Shared(usize, usize, Option<usize>),
    Raw(usize, usize),
    Call(usize, usize, DefId, ty::GenericArgsRef<'tcx>),
    Read(usize, Option<usize>, usize),
}
use Step::*;

fn field(place: Place<'_>) -> Option<(usize, Option<usize>)> {
    use ProjectionElem::*;
    Some((
        place.local.as_usize(),
        match place.projection.as_slice() {
            [Deref] => None,
            [Deref, Field(i, _)] => Some(i.as_usize()),
            _ => return None,
        },
    ))
}

fn steps(tcx: TyCtxt<'_>, id: DefId) -> Option<Vec<Step<'_>>> {
    if !tcx.is_mir_available(id)
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || !tcx.promoted_mir(id).is_empty()
    {
        return None;
    }
    let body = tcx.optimized_mir(id);
    if body.arg_count != 1 || body.coroutine.is_some() || body.spread_arg.is_some() {
        return None;
    }
    let mut result = Vec::new();
    for (i, block) in body.basic_blocks.iter().enumerate() {
        if block.is_cleanup {
            return None;
        }
        for stmt in &block.statements {
            let op = match &stmt.kind {
                StatementKind::StorageLive(v) => Live(v.as_usize()),
                StatementKind::StorageDead(v) => Dead(v.as_usize()),
                StatementKind::Assign(pair) => {
                    let to = pair.0.as_local()?.as_usize();
                    match &pair.1 {
                        Rvalue::Ref(_, BorrowKind::Shared, place) => {
                            let (from, index) = field(*place)?;
                            Shared(to, from, index)
                        }
                        Rvalue::RawPtr(RawPtrKind::Const, p) => {
                            let (from, None) = field(*p)? else { return None };
                            Raw(to, from)
                        }
                        Rvalue::Use(Operand::Copy(p), rustc_middle::mir::WithRetag::Yes) if to == 0 => {
                            use ProjectionElem::*;
                            let from = p.local.as_usize();
                            match p.projection.as_slice() {
                                [Deref, Field(m, _), Field(f, _)] => Read(from, Some(m.as_usize()), f.as_usize()),
                                [Deref, Field(f, _)] => Read(from, None, f.as_usize()),
                                _ => return None,
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            };
            result.push(op);
        }
        match &block.terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                unwind: UnwindAction::Continue,
                ..
            } if next.as_usize() == i + 1 => {
                let [input] = args.as_ref() else { return None };
                let Operand::Move(place) = input.node else { return None };
                let (callee, params) = func.const_fn_def()?;
                result.push(Call(destination.as_local()?.as_usize(), place.as_local()?.as_usize(), callee, params));
            }
            TerminatorKind::Return if i + 1 == body.basic_blocks.len() => {}
            _ => return None,
        }
    }
    Some(result)
}

fn method(tcx: TyCtxt<'_>, id: DefId, public: bool) -> Option<(DefId, ty::Ty<'_>, ty::Ty<'_>, &'static str)> {
    let imp = tcx.impl_of_assoc(id)?;
    let module = tcx.parent(imp);
    if tcx.def_kind(id) != DefKind::AssocFn
        || !tcx.associated_item(id).is_method()
        || tcx.impl_is_of_trait(imp)
        || tcx.is_const_fn(id)
        || tcx.generics_of(id).count() != 0
        || tcx.visibility(id).is_public() != public
        || !public && !private(tcx, id, module)
    {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(id);
    if attrs.symbol_name.is_some()
        || attrs.linkage.is_some()
        || attrs.link_section.is_some()
        || !attrs.target_features.is_empty()
        || !attrs.flags.is_empty()
    {
        return None;
    }
    let inline = match attrs.inline {
        InlineAttr::Hint => "inline",
        InlineAttr::None => "plain",
        _ => return None,
    };
    let binder = tcx.fn_sig(id).instantiate_identity().skip_norm_wip();
    let sig = binder.skip_binder();
    let [input] = *sig.inputs() else { return None };
    let ty::Ref(region, base, m) = *input.kind() else { return None };
    if sig.c_variadic()
        || sig.abi() != rustc_abi::ExternAbi::Rust
        || sig.safety().is_safe()
        || m.is_mut()
        || binder.bound_vars().len() != 1
        || !matches!(region.kind(), ty::ReBound(..))
        || tcx.type_of(imp).instantiate_identity().skip_norm_wip() != base
    {
        return None;
    }
    let out = if public {
        if !integer(sig.output()) {
            return None;
        }
        sig.output()
    } else {
        let ty::Ref(r, t, m) = *sig.output().kind() else { return None };
        if r != region || m.is_mut() {
            return None;
        }
        t
    };
    Some((module, base, out, inline))
}

fn private(tcx: TyCtxt<'_>, id: DefId, module: DefId) -> bool {
    matches!(tcx.visibility(id),ty::Visibility::Restricted(scope) if scope.to_def_id()==module)
}

fn plain<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, module: DefId) -> Option<ty::AdtDef<'tcx>> {
    let ty::Adt(def, args) = *t.kind() else { return None };
    let env = ty::TypingEnv::fully_monomorphized();
    if !args.is_empty()
        || def.is_enum()
        || !def.repr().c()
        || def.repr().packed()
        || def.repr().align.is_some()
        || def.repr().simd()
        || tcx.parent(def.did()) != module
        || !private(tcx, def.did(), module)
        || def.non_enum_variant().is_field_list_non_exhaustive()
        || t.needs_drop(tcx, env)
        || !tcx.type_is_copy_modulo_regions(env, t)
    {
        return None;
    }
    builtin_clone(tcx, def.did(), t)?;
    Some(def)
}

fn slot<'tcx>(tcx: TyCtxt<'tcx>, def: ty::AdtDef<'tcx>, i: usize) -> Option<(String, ty::Ty<'tcx>)> {
    let f = def.non_enum_variant().fields.raw.get(i)?;
    if !private(tcx, f.did, tcx.parent(def.did())) {
        return None;
    }
    Some((f.name.to_string(), tcx.type_of(f.did).instantiate_identity().skip_norm_wip()))
}

fn layout<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<(u64, u64)> {
    let l = tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(t)).ok()?;
    Some((l.size.bytes(), l.align.abi.bytes()))
}

// In the lowered representation, only the selected member has storage.
// PhantomData keeps all other types and their auto trait restrictions.
// The member must cover the complete union and start at offset zero.
fn shape<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: ty::AdtDef<'tcx>,
    child: Option<(usize, ty::Ty<'tcx>)>,
    storage: bool,
) -> Option<String> {
    let t = tcx.type_of(def.did()).instantiate_identity().skip_norm_wip();
    let l = tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(t)).ok()?;
    let mut fields = vec![];
    for i in 0..def.non_enum_variant().fields.len() {
        let (name, ty) = slot(tcx, def, i)?;
        let mut offset = l.fields.offset(i).bytes();
        let text = if let Some((index, inner)) = child
            && index == i
        {
            let expected = if storage { ty::Ty::new_maybe_uninit(tcx, inner) } else { inner };
            if ty != expected || storage && (offset != 0 || layout(tcx, ty)? != layout(tcx, inner)?) {
                return None;
            }
            let ty::Adt(link, _) = *inner.kind() else { return None };
            format!("self::{}", tcx.item_name(link.did()))
        } else {
            let part = if storage {
                let ty::Adt(marker, args) = *ty.kind() else { return None };
                if !marker.is_phantom_data() || layout(tcx, ty)? != (0, 1) {
                    return None;
                }
                offset = 0;
                args.type_at(0)
            } else {
                ty
            };
            if layout(tcx, part)?.0 == 0 {
                return None;
            }
            scalar(tcx, part).or_else(|| integer_storage(tcx, part))?
        };
        fields.push(format!("{name}:{text}:{offset}"));
    }
    Some(format!("{}|{}|{}|{}", tcx.item_name(def.did()), l.size.bytes(), l.align.abi.bytes(), fields.join(",")))
}

fn intrinsic_method(tcx: TyCtxt<'_>, id: DefId, name: &str) -> Option<()> {
    let core = tcx.lang_items().sized_trait()?.krate;
    let implementation = tcx.impl_of_assoc(id)?;
    (id.krate == core
        && !tcx.impl_is_of_trait(implementation)
        && tcx.associated_item(id).is_method()
        && tcx.item_name(id).as_str() == name)
        .then_some(())
}

pub(super) fn demand(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
) -> Option<String> {
    let (module, owner, word, inline) = method(tcx, id, true)?;
    let ty::Adt(base, args) = *owner.kind() else { return None };
    if !args.is_empty() || base.did().krate != id.krate || !names.contains(&base.did()) || base.repr().packed() {
        return None;
    }
    let ops = steps(tcx, id)?;
    let (helper, member, field, indirect) = match ops.as_slice() {
        // self.view().member.value
        [Live(2), Live(3), Shared(3, 1, None), Call(2, 3, helper, a), Dead(3), Read(2, Some(m), f), Dead(2)]
            if a.is_empty() =>
        {
            (*helper, *m, *f, None)
        }
        // (*self.view().member.as_ptr()).value
        [
            Live(2),
            Live(3),
            Live(4),
            Live(5),
            Shared(5, 1, None),
            Call(4, 5, helper, a),
            Dead(5),
            Shared(3, 4, Some(m)),
            Call(2, 3, as_ptr, b),
            Dead(3),
            Read(2, None, f),
            Dead(4),
            Dead(2),
        ] if a.is_empty() && b.len() == 1 => {
            intrinsic_method(tcx, *as_ptr, "as_ptr")?;
            let imp = tcx.impl_of_assoc(*as_ptr)?;
            let self_ty = tcx.type_of(imp).instantiate(tcx, b).skip_norm_wip();
            if self_ty != ty::Ty::new_maybe_uninit(tcx, b.type_at(0)) {
                return None;
            }
            (*helper, *m, *f, Some(b.type_at(0)))
        }
        _ => return None,
    };
    let (scope, receiver, union, hint) = method(tcx, helper, false)?;
    if scope != module || owner != receiver {
        return None;
    }
    // &(*(self as *const Self).cast::<Frame>()).data
    let helper_ops = steps(tcx, helper)?;
    let [
        Live(2),
        Live(3),
        Live(4),
        Raw(4, 1),
        Call(3, 4, cast, types),
        Dead(4),
        Shared(2, 3, Some(data)),
        Shared(0, 2, None),
        Dead(3),
        Dead(2),
    ] = helper_ops.as_slice()
    else {
        return None;
    };
    intrinsic_method(tcx, *cast, "cast")?;
    if types.len() != 2 || types.type_at(0) != owner {
        return None;
    }
    let ty::RawPtr(_, m) = *tcx.type_of(tcx.impl_of_assoc(*cast)?).instantiate_identity().skip_norm_wip().kind() else {
        return None;
    };
    if m.is_mut() {
        return None;
    }
    let frame = types.type_at(1);
    let outer = plain(tcx, frame, module)?;
    let content = plain(tcx, union, module)?;
    let (union_name, t) = slot(tcx, outer, *data)?;
    if !outer.is_struct() || t != union || content.is_union() == indirect.is_some() {
        return None;
    }
    let (label, raw) = slot(tcx, content, member)?;
    let child = indirect.unwrap_or(raw);
    let inner = plain(tcx, child, module)?;
    let (key, scalar) = slot(tcx, inner, field)?;
    if !inner.is_struct() || word != scalar || layout(tcx, child)? != layout(tcx, union)? {
        return None;
    }
    let (bytes, align) = layout(tcx, frame)?;
    let (limit, boundary) = layout(tcx, owner)?;
    if bytes > limit || align > boundary {
        return None;
    }
    let path = modules(tcx, tcx.impl_of_assoc(id)?)?;
    let name = tcx.item_name(id);
    let rec = tcx.item_name(base.did());
    let accessor = tcx.item_name(helper);
    let a = shape(tcx, outer, Some((*data, union)), false)?;
    let b = shape(tcx, content, Some((member, child)), indirect.is_some())?;
    let c = shape(tcx, inner, None, false)?;
    let item = record(tcx, base.did(), names, result)?;
    result.insert(item);
    Some(format!(
        "view\t{path}\t{rec}\t{name}\t{inline}\t{accessor}\t{hint}\t{a}\t{b}\t{c}\t{union_name}\t{label}\t{key}\t{word}"
    ))
}
