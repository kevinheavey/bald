//! Follow the concrete generic arguments chosen by rustc, including
//! function items, trait methods and direct dependency endpoints.
use super::{DefKind, TyCtxt, location, ty};
use hir::def_id::DefId;
use std::collections::{HashMap, HashSet};
use ty::{TypeFoldable, TypeFolder, TypeSuperFoldable};

// rustc uses the entire spelling of an argument-position impl Trait
// as its generic parameter's display name. Keep the actual parameter
// index, every generic argument and the resolved function identities.
pub(super) fn canonicalize<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: hir::def_id::LocalDefId,
    body: &rustc_middle::mir::Body<'tcx>,
) -> rustc_middle::mir::Body<'tcx> {
    struct Anonymous<'tcx> {
        tcx: TyCtxt<'tcx>,
        owner: hir::def_id::LocalDefId,
    }
    impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Anonymous<'tcx> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn fold_ty(&mut self, ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
            if let ty::Param(p) = ty.kind() {
                let params = self.tcx.generics_of(self.owner);
                if (p.index as usize) < params.count() {
                    let param = params.param_at(p.index as usize, self.tcx);
                    if param.kind.is_synthetic() && p.name == param.name {
                        return ty::Ty::new_param(self.tcx, p.index, rustc_span::Symbol::intern("impl"));
                    }
                }
                return ty;
            }
            ty.super_fold_with(self)
        }
    }
    body.clone().fold_with(&mut Anonymous { tcx, owner: tcx.typeck_root_def_id_local(owner) })
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Bound {
    Any,
    NotGeneric,
}
impl Bound {
    fn name(self) -> &'static str {
        match self {
            Self::Any => "Any",
            Self::NotGeneric => "NotGeneric",
        }
    }
}

#[derive(Default)]
pub(super) struct Graph {
    required: HashSet<(DefId, Bound)>,
    edges: HashMap<DefId, Vec<DefId>>,
    projections: HashMap<DefId, String>,
    compound: HashMap<DefId, String>,
    upstream: HashSet<String>,
}

fn intrinsic(tcx: TyCtxt<'_>, function: DefId) -> Option<Bound> {
    if tcx.def_kind(function) != DefKind::AssocFn {
        return None;
    }
    let name = tcx.item_name(function);
    if !matches!(name.as_str(), "of" | "is" | "downcast_ref" | "downcast_mut" | "downcast") {
        return None;
    }
    let (parent, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(function)? else { return None };
    let ty = tcx.type_of(parent).instantiate_identity().skip_norm_wip();
    match ty.kind() {
        ty::Adt(def, _) if name.as_str() == "of" && Some(def.did()) == tcx.lang_items().type_id() => Some(Bound::Any),
        ty::Dynamic(bounds, _) if name.as_str() != "of" => {
            let error = tcx.get_diagnostic_item(rustc_span::Symbol::intern("Error"))?;
            (function.krate == error.krate && bounds.principal_def_id() == Some(error)).then_some(Bound::NotGeneric)
        }
        _ => None,
    }
}

pub(super) fn root(tcx: TyCtxt<'_>, function: DefId) -> bool {
    intrinsic(tcx, function).is_some()
}

// A crate's stable crate id differs between Cargo's test, library and
// resolver builds. Use the definition path including disambiguators, its
// own parameter index and name. The caller binds it to one checked label.
fn endpoint(tcx: TyCtxt<'_>, param: &ty::GenericParamDef) -> String {
    let parent = tcx.parent(param.def_id);
    let name = if param.kind.is_synthetic() { "impl" } else { param.name.as_str() };
    format!(
        "{}|{}|{}|{name}",
        tcx.crate_name(parent.krate),
        tcx.def_path(parent).to_string_no_crate_verbose(),
        param.index
    )
}

impl Graph {
    pub(super) fn new(inputs: &str) -> Self {
        Self { upstream: inputs.lines().map(String::from).collect(), ..Self::default() }
    }

    pub fn bind(&mut self, tcx: TyCtxt<'_>, decl: DefId, method: DefId) {
        if tcx.def_kind(decl) != DefKind::AssocFn {
            return;
        }
        // Match by parameter position even when the names differ.
        let ids = |id| {
            tcx.generics_of(id)
                .own_params
                .iter()
                .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
                .map(|p| p.def_id)
        };
        for (a, b) in ids(decl).zip(ids(method)) {
            // A downstream implementation must match a strengthened
            // dependency trait even when no local code calls the method.
            if !decl.is_local()
                && tcx.extern_crate(decl.krate).is_some_and(|c| c.is_direct())
                && let Some(param) = tcx.generics_of(decl).own_params.iter().find(|p| p.def_id == a)
            {
                let key = endpoint(tcx, param);
                for kind in [Bound::Any, Bound::NotGeneric] {
                    if self.upstream.contains(&format!("{}\t{key}", kind.name())) {
                        self.required.insert((b, kind));
                    }
                }
            }
            self.edges.entry(a).or_default().push(b);
            self.edges.entry(b).or_default().push(a);
        }
    }

    pub fn usage<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        owner: hir::def_id::LocalDefId,
        function: DefId,
        args: ty::GenericArgsRef<'tcx>,
        span: super::Span,
    ) {
        if args.is_empty() || !matches!(tcx.def_kind(function), DefKind::Fn | DefKind::AssocFn) {
            return;
        }
        let direct = intrinsic(tcx, function);
        if direct.is_none() && !function.is_local() && self.upstream.is_empty() {
            return;
        }
        let from = tcx.generics_of(tcx.typeck_root_def_id_local(owner));
        let to = tcx.generics_of(function);
        for (index, arg) in args.iter().enumerate() {
            let Some(value) = arg.as_type() else { continue };
            if index >= to.count() {
                continue;
            }
            let param = to.param_at(index, tcx);
            let callee = param.def_id;
            let mut roots = vec![];
            if let Some(kind) = direct {
                roots.push(kind);
            } else if !function.is_local() {
                if !tcx.extern_crate(function.krate).is_some_and(|c| c.is_direct()) {
                    continue;
                }
                let key = endpoint(tcx, param);
                for kind in [Bound::Any, Bound::NotGeneric] {
                    if self.upstream.contains(&format!("{}\t{key}", kind.name())) {
                        roots.push(kind);
                    }
                }
                if roots.is_empty() {
                    continue;
                }
            }
            // Never silently replace the identity of P::Item by that of P.
            if arg.walk().any(|a| matches!(a.kind(),ty::GenericArgKind::Type(t) if matches!(t.kind(),ty::Alias(..)))) {
                self.projections.entry(callee).or_insert_with(|| location(tcx, span));
                for kind in roots {
                    self.required.insert((callee, kind));
                }
                continue;
            }
            // Rattle checks an Error downcast against the erased outline.
            // Only a nominal type with no type parameters can use it.
            if !matches!(value.kind(), ty::Param(_))
                && !matches!(value.kind(),ty::Adt(a,params)
                if (a.is_struct()||a.is_enum()) && params.types().next().is_none() && params.consts().next().is_none())
            {
                self.compound.entry(callee).or_insert_with(|| location(tcx, span));
                if roots.contains(&Bound::NotGeneric) {
                    self.required.insert((callee, Bound::NotGeneric));
                }
            }
            for nested in arg.walk() {
                if let ty::GenericArgKind::Type(t) = nested.kind()
                    && let ty::Param(p) = t.kind()
                    && (p.index as usize) < from.count()
                {
                    let caller = from.param_at(p.index as usize, tcx).def_id;
                    if roots.is_empty() {
                        self.edges.entry(callee).or_default().push(caller);
                    } else {
                        for &kind in &roots {
                            self.required.insert((caller, kind));
                        }
                    }
                }
            }
        }
    }

    pub fn finish(self, tcx: TyCtxt<'_>) {
        if self.required.is_empty() {
            return;
        }
        let mut occurrences = HashMap::new();
        for def in tcx.iter_local_def_id() {
            if tcx.def_kind(def) == DefKind::TyParam
                && let Some(span) = tcx.def_ident_span(def)
            {
                *occurrences.entry(location(tcx, span)).or_insert(0) += 1;
            }
        }
        let mut work: Vec<_> = self.required.iter().copied().collect();
        let mut done = HashSet::new();
        let mut rows = Vec::new();
        while let Some((id, kind)) = work.pop() {
            if !done.insert((id, kind)) {
                continue;
            }
            let bound = kind.name();
            if let Some(site) = self.projections.get(&id) {
                rows.push(format!("identity\t{site}\t_\tprojection\t{bound}\t_"));
                continue;
            }
            if kind == Bound::NotGeneric
                && let Some(site) = self.compound.get(&id)
            {
                rows.push(format!("identity\t{site}\t_\tcompound\t{bound}\t_"));
                continue;
            }
            if let Some(ancestors) = self.edges.get(&id) {
                work.extend(ancestors.iter().map(|a| (*a, kind)))
            }
            if !id.is_local() {
                continue;
            }
            let parent = tcx.parent(id);
            let generics = tcx.generics_of(parent);
            let Some(param) = generics.own_params.iter().find(|p| p.def_id == id) else { continue };
            let mut existing = false;
            let mut static_bound = false;
            let mut sized = false;
            let matches = |t: ty::Ty<'_>| matches!(t.kind(),ty::Param(p) if p.index==param.index);
            for c in tcx.param_env(parent).caller_bounds() {
                if let Some(clause) = c.as_trait_clause() {
                    let trait_bound = clause.skip_binder().trait_ref;
                    if matches(trait_bound.self_ty()) {
                        existing |= kind == Bound::Any
                            && tcx.item_name(trait_bound.def_id).as_str() == "Any"
                            && tcx
                                .lang_items()
                                .type_id()
                                .is_some_and(|key| tcx.parent(trait_bound.def_id) == tcx.parent(key));
                        sized |= Some(trait_bound.def_id) == tcx.lang_items().sized_trait();
                    }
                }
                if let Some(clause) = c.as_type_outlives_clause() {
                    let outlives = clause.skip_binder();
                    static_bound |= matches(outlives.0) && outlives.1.is_static();
                }
            }
            let site = tcx.def_ident_span(id).map(|s| location(tcx, s)).unwrap_or_else(|| "expanded".into());
            let reason = if existing {
                "existing"
            } else if !static_bound || !sized {
                "unsupported"
            } else if occurrences.get(&site) != Some(&1) || site == "expanded" {
                "ambiguous"
            } else if self.required.contains(&(id, kind)) {
                "direct"
            } else {
                "forwarded"
            };
            let name = if param.kind.is_synthetic() { "impl" } else { param.name.as_str() };
            let key = endpoint(tcx, param);
            rows.push(format!("identity\t{site}\t{name}\t{reason}\t{bound}\t{key}"));
        }
        rows.sort();
        for row in rows {
            println!("{row}")
        }
    }
}
