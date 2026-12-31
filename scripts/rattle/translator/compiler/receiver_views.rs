//! A C string view occupies the role of AsRef<CStr>. Only recognize
//! the standard predicate, and check every method selected after rewriting.
use super::*;
use rustc_span::Span;
use rustc_span::sym;

pub struct CStrings(pub bool);

fn standard(tcx: TyCtxt<'_>, tr: ty::TraitRef<'_>) -> bool {
    tcx.is_diagnostic_item(sym::AsRef, tr.def_id)
        && matches!(tr.args.type_at(1).kind(),ty::Adt(d,_) if tcx.is_diagnostic_item(sym::cstr_type,d.did()))
}

fn bounds(tcx: TyCtxt<'_>, id: DefId, generated: Option<DefId>, mut visit: impl FnMut(Span, Option<u32>)) {
    if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) || tcx.generics_of(id).own_params.is_empty() {
        return;
    }
    let args = ty::GenericArgs::identity_for_item(tcx, id);
    for (raw, span) in tcx.explicit_clauses_of(id).instantiate_own(tcx, args) {
        let Some(bound) = raw.skip_norm_wip().as_trait_clause() else { continue };
        let tr = bound.skip_binder().trait_ref;
        if generated.map_or_else(|| standard(tcx, tr), |item| tr.def_id == item) {
            let index = match *tr.self_ty().kind() {
                ty::Param(p) if tcx.generics_of(id).own_params.iter().any(|arg| arg.index == p.index) => Some(p.index),
                _ => None,
            };
            visit(span, index);
        }
    }
}

pub(crate) fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    bounds(tcx, id, None, |_, _| println!("c_string_view"));
}

fn declarations(tcx: TyCtxt<'_>, after: bool) -> Index {
    let mut idx = Index { after, ..Index::default() };
    for local in tcx.iter_local_def_id() {
        let id = local.to_def_id();
        if matches!(tcx.def_kind(id), DefKind::Mod)
            && !id.is_crate_root()
            && tcx.parent(id).is_crate_root()
            && tcx.item_name(id).as_str() == "__bald_c_str"
        {
            idx.helper = Some(id);
        }
    }
    if idx.helper.is_some() != after {
        println!("unsupported\texisting or missing C string helper\t-");
        return idx;
    }
    let generated = idx.helper.and_then(|module| {
        tcx.iter_local_def_id().map(|i| i.to_def_id()).find(|&id| {
            tcx.def_kind(id) == DefKind::Trait && tcx.parent(id) == module && tcx.item_name(id).as_str() == "AsCStr"
        })
    });
    if generated.is_some() != after {
        println!("unsupported\tmissing C string trait\t-");
        return idx;
    }
    if let Some(tr) = generated {
        idx.generated_method = method(tcx, tr);
    }
    for local in tcx.iter_local_def_id() {
        let id = local.to_def_id();
        if idx.helper.is_some_and(|m| tcx.is_descendant_of(id, m)) {
            continue;
        }
        if matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true })
            && standard(tcx, tcx.impl_trait_ref(id).skip_binder())
        {
            reject(tcx, id, "local AsRef<CStr> implementation requires its own translation");
        }
        bounds(tcx, id, generated, |span, index| {
            let Some(i) = index else {
                reject(tcx, id, "indirect C string bound");
                return;
            };
            let sized = tcx.param_env(id).caller_bounds().filter_map(|p| p.as_trait_clause()).any(|bound| {
                let tr = bound.skip_binder().trait_ref;
                Some(tr.def_id) == tcx.lang_items().sized_trait()
                    && matches!(tr.self_ty().kind(),ty::Param(p) if p.index==i)
            });
            if !sized || !idx.views.entry(id).or_default().insert(i) {
                reject(tcx, id, "repeated or unsized C string bound");
                return;
            }
            println!(
                "site\tview\t{}\t{}\t{}\t{i}",
                path(tcx, id),
                location(tcx, span),
                location(tcx, span.shrink_to_hi())
            );
        })
    }
    idx
}

fn method(tcx: TyCtxt<'_>, id: DefId) -> Option<DefId> {
    let mut names = tcx.associated_items(id).in_definition_order();
    let item = names.next()?;
    (names.next().is_none() && item.is_method() && tcx.item_name(item.def_id).as_str() == "as_ref")
        .then_some(item.def_id)
}

pub(super) fn original<'tcx>(
    body: &Body<'_, 'tcx>,
    e: &hir::Expr<'_>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<(DefId, ty::GenericArgsRef<'tcx>)> {
    let Shape { tcx, index, root, .. } = body.shape;
    let selected = index.views.get(&root)?;
    let first = args.first().copied()?;
    let ty::Param(p) = first.as_type()?.kind() else { return None };
    if !selected.contains(&p.index) || !matches!(e.kind, ExprKind::MethodCall(_, _, [], _)) {
        return None;
    }
    let converted = Some(def) == index.generated_method;
    if !converted
        && (tcx.def_kind(def) != DefKind::AssocFn
            || !tcx.is_diagnostic_item(sym::AsRef, tcx.trait_of_assoc(def)?)
            || args.len() != 2
            || !matches!(args.type_at(1).kind(),ty::Adt(d,_) if tcx.is_diagnostic_item(sym::cstr_type,d.did())))
    {
        return None;
    }
    let standard = method(tcx, tcx.get_diagnostic_item(sym::AsRef)?)?;
    if converted && args.len() != 1 || !converted && def != standard {
        return None;
    }
    let s = tcx.type_of(tcx.get_diagnostic_item(sym::cstr_type)?).instantiate_identity().skip_norm_wip();
    println!("view_call\t{}\t{}\t{}", body.key, body.next, p.index);
    Some((standard, tcx.mk_args(&[first, s.into()])))
}

impl Callbacks for CStrings {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let selection = declarations(tcx, self.0);
        selection.evidence(tcx);
        println!("complete");
        Compilation::Stop
    }
}
