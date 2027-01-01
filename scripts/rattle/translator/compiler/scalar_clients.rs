//! Ask rustc for *original* associated values on every concrete impl of
//! a subtrait. Client reads are recorded separately, before and after
//! editing. Do not infer a number from a type name or macro parameter.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::UnevaluatedConst;
use std::collections::BTreeSet;

pub struct Inspect(pub String);

fn concrete<'tcx>(tcx: TyCtxt<'tcx>, imp: DefId) -> Option<(ty::Ty<'tcx>, String)> {
    if !imp.is_local() || tcx.generics_of(imp).count() != 0 || tcx.impl_polarity(imp) != ty::ImplPolarity::Positive {
        return None;
    }
    let reference = tcx.impl_trait_ref(imp).skip_binder();
    let hir::ItemKind::Impl(item) = tcx.hir_expect_item(imp.as_local()?).kind else { return None };
    let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = item.self_ty.kind else { return None };
    let Res::Def(DefKind::Struct | DefKind::TyAlias, id) = path.res else { return None };
    let name = public_path::visible(tcx, id)?;
    let input = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let env = ty::TypingEnv::fully_monomorphized();
    let normalize = |ty| tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(ty)).ok();
    let ty = normalize(reference.self_ty())?;
    if normalize(input)? != ty {
        return None;
    }
    Some((ty, format!("::{}{name}", tcx.crate_name(id.krate))))
}
fn evaluate<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>, key: DefId) -> Option<(String, u128)> {
    let env = ty::TypingEnv::fully_monomorphized();
    let args = tcx.mk_args(&[ty.into()]);
    let output = tcx.type_of(key).instantiate(tcx, args).skip_norm_wip();
    if !output.is_integral() {
        return None;
    }
    let selected = ty::Instance::try_resolve(tcx, env, key, args).ok()??;
    if tcx.associated_item(selected.def_id()).trait_item_def_id() != Some(key) {
        return None;
    }
    let instance = UnevaluatedConst::new(key, args);
    let value = tcx.const_eval_resolve(env, instance, tcx.def_span(key)).ok()?.try_to_bits_for_ty(tcx, env, output)?;
    Some((output.to_string(), value))
}

fn gather(tcx: TyCtxt<'_>, tr: DefId, parent: DefId, fields: &[DefId]) -> Option<()> {
    let site = location(tcx, tcx.def_ident_span(tr)?);
    if tcx.def_span(tr).from_expansion() || tcx.generics_of(tr).count() != 1 || tcx.generics_of(parent).count() != 1 {
        return None;
    }
    let mut rows = BTreeSet::new();
    let mut types = BTreeSet::new();
    for imp in tcx.all_impls(tr) {
        let (ty, path) = concrete(tcx, imp)?;
        if !types.insert(path.clone()) {
            return None;
        }
        for &field in fields {
            let (width, bits) = evaluate(tcx, ty, field)?;
            let key = boolean::name(tcx, field);
            rows.insert(format!("{path}\t{key}\t{width}\t{bits}"));
        }
    }
    if types.is_empty() || rows.len() != types.len() * fields.len() {
        return None;
    }
    let base = boolean::name(tcx, parent);
    let target = boolean::name(tcx, tr);
    println!("finite_trait\t{target}\t{site}\t{base}\t{}", types.len());
    for row in rows {
        println!("finite_value\t{target}\t{row}");
    }
    Some(())
}

struct Use<'a, 'tcx> {
    targets: &'a BTreeSet<&'a str>,
    owner: LocalDefId,
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}
impl<'tcx> Visitor<'tcx> for Use<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if let ExprKind::Path(ref q) = e.kind
            && let Res::Def(_, id) = self.ck.qpath_res(q, e.hir_id)
            && let Some(key) = scalar_values::member(tcx, id)
        {
            let name = boolean::name(tcx, key);
            if self.targets.contains(name.as_str()) {
                let span = e.span.source_callsite();
                let args = self.ck.node_args(e.hir_id);
                let access = match args.first().and_then(|a| a.as_type()) {
                    Some(t) if matches!(t.kind(), ty::Param(_)) => "param",
                    Some(_) => "qualified",
                    None => "unknown",
                };
                let args = projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(args));
                let hash = tcx.def_path_hash(self.owner.to_def_id());
                let ty = self.ck.expr_ty(e);
                println!(
                    "finite_read\t{name}\t{hash:?}\t{}\t{}\t{ty}\t{args:?}\t{access}",
                    location(tcx, span),
                    location(tcx, span.shrink_to_hi())
                );
            }
        }
        intravisit::walk_expr(self, e);
    }
}

// Use rustc's own two-phase unused-trait-import check. Keep imports
// needed by explicit paths or other methods, even if a constant also
// relied on them. Report local macro definitions at their original bytes.
fn imports(tcx: TyCtxt<'_>, targets: &BTreeSet<&str>, root: Span, tree: &hir::UseTree<'_>, id: LocalDefId) {
    match tree.kind {
        hir::UseKind::Nested { items } => {
            for (part, _, child) in items {
                imports(tcx, targets, root, part, *child);
            }
        }
        hir::UseKind::Single(_) => {
            let Some(Res::Def(DefKind::Trait, tid)) = tree.prefix.res.type_ns else { return };
            let name = boolean::name(tcx, tid);
            if !targets.iter().any(|k| k.rsplit_once("::").is_some_and(|(owner, _)| owner == name)) {
                return;
            }
            let status =
                if tcx.visibility(id).is_public() || !tcx.resolutions(()).maybe_unused_trait_imports.contains(&id) {
                    "retain"
                } else if tcx.hir_body_owners().any(|owner| tcx.used_trait_imports(owner).contains(&id)) {
                    "used"
                } else {
                    "unused"
                };
            let strip = |span: Span| span.with_ctxt(rustc_span::SyntaxContext::root());
            let root = strip(root);
            let span = strip(tcx.def_span(id));
            println!(
                "finite_import\t{name}\t{}\t{}\t{}\t{}\t{status}",
                location(tcx, root),
                location(tcx, root.shrink_to_hi()),
                location(tcx, span),
                location(tcx, span.shrink_to_hi())
            );
        }
        _ => {}
    }
}
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let targets = self.0.lines().collect::<BTreeSet<_>>();
        for item in tcx.hir_free_items() {
            let tr = item.owner_id.to_def_id();
            if tcx.def_kind(tr) == DefKind::Use {
                let owner = tcx.hir_expect_item(item.owner_id.def_id);
                if let hir::ItemKind::Use(tree) = owner.kind {
                    imports(tcx, &targets, owner.span, &tree, item.owner_id.def_id);
                }
            }
            if tcx.def_kind(tr) == (DefKind::Impl { of_trait: true }) {
                let owner = tcx.impl_trait_ref(tr).skip_binder().def_id;
                if !owner.is_local()
                    && tcx.associated_items(owner).in_definition_order().any(|a| {
                        matches!(tcx.def_kind(a.def_id), DefKind::AssocConst { .. })
                            && targets.contains(boolean::name(tcx, a.def_id).as_str())
                    })
                {
                    println!("finite_foreign_impl\t{}", boolean::name(tcx, owner));
                }
            }
            if tcx.def_kind(tr) != DefKind::Trait {
                continue;
            }
            // A local target in a recheck is itself the generated trait.
            // Evaluate its emitted constants again. This checks the paths,
            // widths and literal representations against the original set.
            for parent in ty::elaborate::supertrait_def_ids(tcx, tr).filter(|t| !t.is_local() || *t == tr) {
                let fields = tcx
                    .associated_items(parent)
                    .in_definition_order()
                    .map(|a| a.def_id)
                    .filter(|id| {
                        matches!(tcx.def_kind(*id), DefKind::AssocConst { .. })
                            && targets.contains(boolean::name(tcx, *id).as_str())
                    })
                    .collect::<Vec<_>>();
                if !fields.is_empty() {
                    let _ = gather(tcx, tr, parent, &fields);
                }
            }
        }
        for owner in tcx.hir_body_owners() {
            let mut visitor = Use { targets: &targets, owner, tcx, ck: tcx.typeck(owner) };
            visitor.visit_expr(tcx.hir_body_owned_by(owner).value);
        }
        println!("finite_complete");
        Compilation::Stop
    }
}
