//! Check a closed set of concrete calls to a private ?Sized function.
//! Instantiate the old generic Rust bodies with the new parameter list,
//! map only the moved enum, method and nested closures, then compare the
//! typed operations. The other bodies keep their ordinary stable hashes.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{self, AggregateKind as Aggregate, Rvalue, StatementKind, TerminatorKind};
use std::collections::{BTreeMap, HashMap};
use ty::{GenericArgsRef, Ty, TypeFoldable, TypeFolder, TypeSuperFoldable};

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    tcx.def_path(id).to_string_no_crate_verbose()
}
fn unique<T>(mut matches: impl Iterator<Item = T>) -> Option<T> {
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

fn item(tcx: TyCtxt<'_>, name: &str, kind: DefKind) -> Option<DefId> {
    unique(
        tcx.hir_free_items()
            .map(|item| item.owner_id.to_def_id())
            .filter(|&id| tcx.def_kind(id) == kind && path(tcx, id) == name),
    )
}

fn method(tcx: TyCtxt<'_>, data: DefId) -> Option<DefId> {
    let imp = unique(tcx.hir_free_items().map(|item| item.owner_id.to_def_id()).filter(|&id| {
        tcx.def_kind(id) == DefKind::Impl { of_trait: false }
            && matches!(tcx.type_of(id).instantiate_identity().skip_norm_wip().kind(),ty::Adt(adt,_) if adt.did()==data)
    }))?;
    let m = unique(tcx.associated_items(imp).in_definition_order())?;
    m.is_method().then_some(m.def_id)
}
fn tag<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<&'static str> {
    if t.is_str() {
        return Some("str");
    }
    if let ty::Adt(def, _) = t.kind()
        && def.did().krate == tcx.get_diagnostic_item(rustc_span::sym::HashMap)?.krate
    {
        return match path(tcx, def.did()).as_str() {
            "::ffi::os_str::OsStr" => Some("os"),
            "::path::Path" => Some("path"),
            _ => None,
        };
    }
    if let ty::Slice(el) = t.kind()
        && *el == tcx.types.u8
    {
        return Some("bytes");
    }
    None
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(f, _) = e.kind else { return None };
    let ExprKind::Path(ref path @ hir::QPath::Resolved(None, segments)) = f.kind else { return None };
    let [seg] = segments.segments else { return None };
    if !seg.args().is_empty() || e.span.from_expansion() || f.span.from_expansion() {
        return None;
    }
    let Res::Def(DefKind::Fn, def) = ck.qpath_res(path, f.hir_id) else {
        return None;
    };
    if !def.is_local() || !tcx.parent(def).is_crate_root() || tcx.visibility(def).is_public() {
        return None;
    }
    let name = tcx.def_ident_span(def)?;
    if name.from_expansion() {
        return None;
    }
    for (index, arg) in ck.node_args(f.hir_id).iter().enumerate() {
        if let Some(key) = arg.as_type().and_then(|t| tag(tcx, t)) {
            println!("family_call\t{}\t{}\t{index}\t{key}", location(tcx, name), location(tcx, f.span));
        }
    }
    Some(())
}
struct Map<'tcx> {
    tcx: TyCtxt<'tcx>,
    old: DefId,
    new: DefId,
    concrete: Ty<'tcx>,
    ids: HashMap<DefId, (DefId, usize)>,
}

impl<'tcx> Map<'tcx> {
    fn cases(&mut self, old: DefId, new: DefId, at: usize) -> Option<()> {
        let family = |id| {
            let prefix = path(self.tcx, id) + "::";
            self.tcx
                .mir_keys(())
                .iter()
                .filter_map(|local| {
                    let child = local.to_def_id();
                    if self.tcx.def_kind(child) != DefKind::Closure {
                        return None;
                    }
                    Some((path(self.tcx, child).strip_prefix(&prefix)?.to_owned(), child))
                })
                .collect::<BTreeMap<_, _>>()
        };
        self.ids.insert(old, (new, at));
        let a = family(old);
        let b = family(new);
        if a.keys().ne(b.keys()) {
            return None;
        }
        for (suffix, source) in a {
            self.ids.insert(source, (b[&suffix], at));
        }
        Some(())
    }

    fn change(&self, old: DefId, args: GenericArgsRef<'tcx>) -> Option<(DefId, GenericArgsRef<'tcx>)> {
        if old == self.old {
            if args.len() != 2 || args[1].as_type()? != self.concrete {
                return None;
            }
            return Some((self.new, self.tcx.mk_args(&args[..1])));
        }
        let &(target, at) = self.ids.get(&old)?;
        let mut new = args.to_vec();
        if new.get(at)?.as_type()? != self.concrete {
            return None;
        }
        new.remove(at);
        if new.len() != self.tcx.generics_of(target).count() {
            return None;
        }
        Some((target, self.tcx.mk_args(&new)))
    }

    // A changed nominal type must not escape into an arbitrary generic
    // function. For example type_name_of_val(&value) would still have
    // identical instructions after renaming the enum. Only permit the
    // cloned callbacks as direct type arguments to Iterator and Option.
    fn callback(&self, def: DefId, before: GenericArgsRef<'tcx>, after: GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tcx;
        if tcx.def_kind(def) != DefKind::AssocFn || def.is_local() || before.len() != after.len() {
            return false;
        }
        let standard = match tcx.assoc_parent(def) {
            Some((tr, DefKind::Trait)) => Some(tr) == tcx.lang_items().iterator_trait(),
            Some((imp, DefKind::Impl { of_trait: false })) => {
                matches!(tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(),
                    ty::Adt(adt,_) if Some(adt.did())==tcx.lang_items().option_type())
            }
            _ => false,
        };
        standard
            && before.iter().zip(after).all(|(a, b)| {
                a == b || a.as_type().is_some_and(|t| matches!(t.kind(),ty::Closure(id,_) if self.ids.contains_key(id)))
            })
    }

    fn form(&self, id: DefId, target: DefId, index: Option<usize>) -> Option<mir::Body<'tcx>> {
        let tcx = self.tcx;
        let mut args = ty::GenericArgs::identity_for_item(tcx, target).to_vec();
        if let Some(at) = index {
            if at > args.len() {
                return None;
            }
            args.insert(at, self.concrete.into());
        }
        if args.len() != tcx.generics_of(id).count()
            || !tcx.is_mir_available(id)
            || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        {
            return None;
        }
        let mir = tcx.optimized_mir(id);
        if mir.coroutine.is_some()
            || mir.spread_arg.is_some()
            || !tcx.promoted_mir(id).is_empty()
            || mir.source_scopes.iter().any(|s| s.inlined.is_some())
        {
            return None;
        }
        let mut body = ty::EarlyBinder::bind(tcx, mir.clone()).instantiate(tcx, &args[..]).skip_norm_wip();
        if index.is_some() {
            let mut rewrite = Rewrite { mapping: self, escape: None };
            body = body.fold_with(&mut rewrite);
            if let Some(def) = rewrite.escape {
                println!("family_rejected\t{} exposes a specialized type to {}", path(tcx, id), tcx.def_path_str(def));
                return None;
            }
            for bb in body.basic_blocks.as_mut_preserves_cfg() {
                for stmt in &mut bb.statements {
                    if let StatementKind::Assign(pair) = &stmt.kind
                        && matches!(pair.1, Rvalue::Cast(..) | Rvalue::RawPtr(..))
                    {
                        return None;
                    }
                    if let StatementKind::Assign(pair) = &mut stmt.kind
                        && let Rvalue::Aggregate(k, _) = &mut pair.1
                    {
                        match &mut **k {
                            Aggregate::Adt(id, _, args, _, _) | Aggregate::Closure(id, args) => {
                                if let Some((to, subst)) = self.change(*id, *args) {
                                    *id = to;
                                    *args = subst;
                                }
                            }
                            _ => (),
                        }
                    }
                }
            }
        }
        Some(body)
    }
}

struct Rewrite<'a, 'tcx> {
    mapping: &'a Map<'tcx>,
    escape: Option<DefId>,
}
impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Rewrite<'_, 'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.mapping.tcx
    }
    fn fold_ty(&mut self, t: Ty<'tcx>) -> Ty<'tcx> {
        let tcx = self.cx();
        let original = t;
        let t = t.super_fold_with(self);
        match *t.kind() {
            ty::Adt(adt, args) if adt.did() == self.mapping.old => {
                let Some((new, after)) = self.mapping.change(adt.did(), args) else { return t };
                Ty::new_adt(tcx, tcx.adt_def(new), after)
            }
            ty::FnDef(def, args) => {
                if original != t
                    && !self.mapping.ids.contains_key(&def)
                    && let ty::FnDef(_, before) = *original.kind()
                    && !self.mapping.callback(def, before.skip_binder(), args.skip_binder())
                {
                    self.escape = Some(def);
                }
                let Some((new, after)) = self.mapping.change(def, args.skip_binder()) else { return t };
                Ty::new_fn_def(tcx, new, args.map_bound(|_| after))
            }
            ty::Closure(def, args) => {
                let Some((new, after)) = self.mapping.change(def, args) else { return t };
                Ty::new_closure(tcx, new, after)
            }
            _ => t,
        }
    }
}

pub(super) struct Verified<'tcx> {
    remove: [DefId; 3],
    added: Vec<DefId>,
    param: usize,
    choices: BTreeMap<&'static str, (Ty<'tcx>, DefId)>,
}

impl<'tcx> Verified<'tcx> {
    // Only the old definition trees disappear. The same compiler invocation
    // contains the generated private modules, so neither inventory is inferred
    // from a count of added or removed functions.
    pub(super) fn retained(&self, tcx: TyCtxt<'tcx>, id: DefId) -> bool {
        let mut cursor = Some(id);
        while let Some(item) = cursor {
            let what = if self.remove.contains(&item) {
                "remove"
            } else if self.added.contains(&item) {
                "add"
            } else {
                cursor = tcx.opt_parent(item);
                continue;
            };
            println!("family_{what}\t{:?}", tcx.def_path_hash(id));
            return false;
        }
        true
    }

    pub(super) fn redirect(&self, tcx: TyCtxt<'tcx>, body: &mut mir::Body<'tcx>) -> bool {
        let mut changed = false;
        projection::compare_calls(tcx, body, |(id, args), span| {
            if id != self.remove[0] {
                return None;
            }
            let t = args.get(self.param)?.as_type()?;
            let key = tag(tcx, t)?;
            let &(expected, target) = self.choices.get(key)?;
            if expected != t || tcx.generics_of(target).count() + 1 != args.len() || span.from_expansion() {
                return None;
            }
            let mut new = args.to_vec();
            new.remove(self.param);
            changed = true;
            println!("family_route\t{}\t{key}", location(tcx, span));
            Some((target, tcx.mk_args(&new)))
        });
        changed
    }
}

pub(super) fn verify<'tcx>(tcx: TyCtxt<'tcx>, spec: &str) -> Option<Verified<'tcx>> {
    let (fun, tail) = spec.split_once(',')?;
    let (data, param) = tail.split_once(',')?;
    let param = param.parse::<usize>().ok()?;
    let func = item(tcx, &format!("::{fun}"), DefKind::Fn)?;
    let old = item(tcx, &format!("::{data}"), DefKind::Enum)?;
    let via = method(tcx, old)?;
    if tcx.generics_of(old).count() != 2 || tcx.sess.opts.unstable_opts.randomize_layout {
        return None;
    }
    let mut inputs = BTreeMap::new();
    for &local in tcx.mir_keys(()) {
        if !matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) || tcx.is_const_fn(local) {
            continue;
        }
        for bb in tcx.optimized_mir(local).basic_blocks.iter() {
            if let TerminatorKind::Call { func: f, .. } = &bb.terminator().kind
                && let Some((target, args)) = f.const_fn_def()
                && target == func
            {
                let t = args.get(param)?.as_type()?;
                if inputs.insert(tag(tcx, t)?, t).is_some_and(|old| old != t) {
                    return None;
                }
            }
        }
    }
    if inputs.is_empty() {
        return None;
    }
    let mut verified =
        Verified { remove: [func, old, tcx.parent(via)], added: vec![], param, choices: BTreeMap::new() };
    for (key, concrete) in inputs {
        let new = item(tcx, &format!("::__bald_borrow_{key}::{data}"), DefKind::Enum)?;
        if tcx.generics_of(new).count() != 1 {
            return None;
        }
        let peer = method(tcx, new)?;
        let target = item(tcx, &format!("::__bald_borrow_{key}::{fun}"), DefKind::Fn)?;
        let module = tcx.parent(new);
        if tcx.parent(target) != module || tcx.parent(tcx.parent(peer)) != module {
            return None;
        }
        let mut mapping = Map { tcx, old, new, concrete, ids: HashMap::new() };
        mapping.cases(func, target, param)?;
        mapping.cases(via, peer, 1)?;
        let env = ty::TypingEnv::fully_monomorphized();
        let lt = tcx.lifetimes.re_erased.into();
        let source = tcx.adt_def(old);
        let target_data = tcx.adt_def(new);
        let original_args = tcx.mk_args(&[lt, concrete.into()]);
        let new_args = tcx.mk_args(&[lt]);
        if source.variants().len() != target_data.variants().len() {
            return None;
        }
        let mut constructors = 0;
        let reference = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, concrete);
        for (a, b) in source.variants().iter().zip(target_data.variants().iter()) {
            if a.name != b.name || a.fields.len() != b.fields.len() || a.ctor_kind() != b.ctor_kind() {
                return None;
            }
            constructors += usize::from(a.ctor.is_some());
            for (left, right) in a.fields.iter().zip(b.fields.iter()) {
                if left.name != right.name
                    || left.ty(tcx, original_args).skip_norm_wip() != reference
                    || right.ty(tcx, new_args).skip_norm_wip() != reference
                {
                    return None;
                }
            }
        }
        let a = Ty::new_adt(tcx, source, original_args);
        let b = Ty::new_adt(tcx, target_data, new_args);
        let a = tcx.layout_of(env.as_query_input(a)).ok()?.layout;
        let b = tcx.layout_of(env.as_query_input(b)).ok()?.layout;
        // Nominally distinct types get different seeds. Compare the full
        // resulting layout, including all variants, niches and field offsets.
        let mut layout = (**a).clone();
        layout.randomization_seed = b.randomization_seed;
        if layout != **b {
            return None;
        }
        println!("family_layout\t{key}\t{}\t{}\t{constructors}", a.size.bytes(), a.align.abi.bytes());
        let mut pairs = mapping.ids.iter().collect::<Vec<_>>();
        pairs.sort_by_key(|(id, _)| path(tcx, **id));
        for (&id, &(result, at)) in pairs {
            let before = mapping.form(id, result, Some(at))?;
            let after = mapping.form(result, result, None)?;
            let fingerprint = projection::body_hash(tcx, before)?;
            if fingerprint != projection::body_hash(tcx, after)? {
                println!("family_rejected\t{key} specialization changes instructions in {}", path(tcx, id));
                return None;
            }
            println!("family_body\t{key}\t{}\t{fingerprint}", path(tcx, id));
        }
        verified.added.push(module);
        verified.choices.insert(key, (concrete, target));
    }
    Some(verified)
}
