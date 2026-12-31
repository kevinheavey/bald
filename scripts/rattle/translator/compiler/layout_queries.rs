//! A generic associated constant can move to an inline query only when
//! every operation is total. Keep the compiler's choices of intrinsics,
//! type arguments, projections, callees and reads across the move.
use super::{DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, hir, intravisit, location, ty};
use hir::def_id::DefId;
use std::collections::{HashMap, HashSet};

const PREFIX: &str = "__rt_layout_query_";

fn layout(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    matches!(t.kind(),ty::Adt(adt,_) if Some(adt.did().krate) == tcx.lang_items().sized_trait().map(|d|d.krate)
        && tcx.def_path_str(adt.did()).ends_with("::alloc::Layout"))
}

fn scalar(t: ty::Ty<'_>) -> bool {
    t.is_bool() || t.is_integral()
}

struct Recipe<'tcx> {
    tcx: TyCtxt<'tcx>,
    visiting: HashSet<DefId>,
    facts: Vec<String>,
    queried: bool,
    drop_query: bool,
}

impl<'tcx> Recipe<'tcx> {
    fn body(&mut self, id: LocalDefId) -> Option<()> {
        if !self.visiting.insert(id.to_def_id()) {
            return None;
        }
        let tcx = self.tcx;
        let body = tcx.hir_body_owned_by(id);
        if !body.params.is_empty() || !tcx.has_typeck_results(id) {
            return None;
        }
        let ck = tcx.typeck(id);
        let t = ck.expr_ty(body.value);
        let env = ty::TypingEnv::post_analysis(tcx, id);
        if !scalar(t)
            && !matches!(t.kind(),ty::Adt(adt,args) if adt.did().is_local() && adt.is_struct()
            && args.is_empty() && tcx.type_is_copy_modulo_regions(env,t)
            && adt.all_fields().all(|f|scalar(f.ty(tcx,args).skip_norm_wip())))
        {
            return None;
        }
        self.eval(ck, body.value)?;
        self.visiting.remove(&id.to_def_id());
        Some(())
    }

    fn eval(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.tcx;
        if e.span.from_expansion() || !ck.expr_adjustments(e).is_empty() {
            return None;
        }
        let t = ck.expr_ty(e);
        match e.kind {
            ExprKind::Block(block, _) => {
                for stmt in block.stmts {
                    let hir::StmtKind::Let(local) = stmt.kind else { return None };
                    if !matches!(local.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None))
                        || local.els.is_some()
                        || stmt.span.from_expansion()
                    {
                        return None;
                    }
                    let value = local.init?;
                    if !layout(tcx, ck.expr_ty(value)) && !scalar(ck.expr_ty(value)) {
                        return None;
                    }
                    self.eval(ck, value)?;
                }
                self.eval(ck, block.expr?)
            }
            ExprKind::If(test, yes, Some(no)) => {
                self.eval(ck, test)?;
                self.eval(ck, yes)?;
                self.eval(ck, no)
            }
            ExprKind::Binary(op, a, b) => {
                use hir::BinOpKind::*;
                if !matches!(op.node, Eq | Ne | Lt | Le | Gt | Ge)
                    || !scalar(ck.expr_ty(a))
                    || !scalar(ck.expr_ty(b))
                    || ck.type_dependent_def_id(e.hir_id).is_some()
                {
                    return None;
                }
                self.eval(ck, a)?;
                self.eval(ck, b)
            }
            ExprKind::Struct(_, fields, hir::StructTailExpr::None) => {
                let ty::Adt(adt, args) = t.kind() else { return None };
                if !adt.is_struct() || !adt.did().is_local() || !args.is_empty() {
                    return None;
                }
                for f in fields {
                    if f.span.from_expansion() || !scalar(ck.expr_ty(f.expr)) {
                        return None;
                    }
                    self.eval(ck, f.expr)?;
                }
                Some(())
            }
            ExprKind::Lit(l) if matches!(l.node, rustc_ast::LitKind::Int(..) | rustc_ast::LitKind::Bool(_)) => Some(()),
            ExprKind::Path(ref q) if scalar(t) => match ck.qpath_res(q, e.hir_id) {
                Res::Local(_) => Some(()),
                Res::Def(DefKind::Const | DefKind::AssocConst { .. }, d) if tcx.generics_of(d).count() == 0 => {
                    let value = tcx.const_eval_poly(d).ok()?.try_to_bits_for_ty(
                        tcx,
                        ty::TypingEnv::fully_monomorphized(),
                        t,
                    )?;
                    self.facts.push(format!("{:?}={value}", tcx.def_path_hash(d)));
                    Some(())
                }
                _ => None,
            },
            ExprKind::MethodCall(_, receiver, [], _) => {
                let d = ck.type_dependent_def_id(e.hir_id)?;
                let ExprKind::Path(ref q) = receiver.kind else { return None };
                if !matches!(ck.qpath_res(q, receiver.hir_id), Res::Local(_))
                    || receiver.span.from_expansion()
                    || !layout(tcx, ck.expr_ty(receiver))
                    || !matches!(tcx.assoc_parent(d), Some((_, DefKind::Impl { of_trait: false })))
                    || d.krate != tcx.lang_items().sized_trait()?.krate
                    || !matches!(tcx.item_name(d).as_str(), "size" | "align")
                {
                    return None;
                }
                self.facts.push(format!("{:?}", tcx.def_path_hash(d)));
                Some(())
            }
            ExprKind::Call(fun, []) => {
                if fun.span.from_expansion() || !matches!(fun.kind, ExprKind::Path(_)) {
                    return None;
                }
                let ty::FnDef(d, args) = *ck.expr_ty(fun).kind() else { return None };
                let args = args.skip_binder();
                if args.len() != 1 || !matches!(args[0].as_type()?.kind(), ty::Param(_)) {
                    return None;
                }
                self.facts.push(format!("{:?}{args:?}", tcx.def_path_hash(d)));
                if d.is_local()
                    && tcx.is_const_fn(d)
                    && !tcx.def_span(d).from_expansion()
                    && (tcx.def_kind(d) == DefKind::Fn
                        || matches!(tcx.assoc_parent(d), Some((_, DefKind::Impl { of_trait: false }))))
                    && tcx.hir_maybe_body_owned_by(d.expect_local()).is_some()
                {
                    return self.body(d.expect_local());
                }
                if d.krate != tcx.lang_items().sized_trait()?.krate {
                    return None;
                }
                let path = tcx.def_path(d).to_string_no_crate_verbose();
                if !matches!(path.as_str(), "::mem::size_of" | "::mem::align_of" | "::mem::needs_drop")
                    && !(layout(tcx, t)
                        && tcx.item_name(d).as_str() == "new"
                        && matches!(tcx.assoc_parent(d), Some((_, DefKind::Impl { of_trait: false }))))
                {
                    return None;
                }
                self.queried = true;
                self.drop_query |= path == "::mem::needs_drop";
                Some(())
            }
            _ => None,
        }
    }
}

struct Query {
    key: String,
    after: bool,
    kind: &'static str,
    decl: String,
    uses: Vec<String>,
    unsupported: bool,
    drop_query: bool,
    observable: bool,
    parameter: Option<usize>,
}
fn query(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<Query> {
    let id = owner.to_def_id();
    let after = match tcx.def_kind(id) {
        DefKind::AssocConst { .. } => false,
        DefKind::AssocFn if tcx.item_name(id).as_str().starts_with(PREFIX) => true,
        _ => return None,
    };
    let spelling = tcx.item_name(id).to_string();
    let name = if after { spelling.strip_prefix(PREFIX)?.to_ascii_uppercase() } else { spelling };
    if name.is_empty()
        || !name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        || tcx.def_span(id).from_expansion()
        || tcx.effective_visibilities(()).is_reachable(owner)
        || !tcx.generics_of(id).own_params.is_empty()
    {
        return None;
    }
    let (parent, kind) = tcx.assoc_parent(id)?;
    let scope = tcx.def_path(parent).to_string_no_crate_verbose();
    let kind = match kind {
        DefKind::Impl { of_trait: false } if tcx.generics_of(parent).count() > 0 => "inherent",
        DefKind::Trait
            if tcx.generics_of(parent).count() == 1
                && !tcx.effective_visibilities(()).is_reachable(parent.expect_local())
                && tcx.all_impls(parent).all(|imp| {
                    imp.is_local()
                        && tcx.impl_polarity(imp) == ty::ImplPolarity::Positive
                        && !tcx.associated_items(imp).in_definition_order().any(|a| a.trait_item_def_id() == Some(id))
                }) =>
        {
            "trait"
        }
        _ => return None,
    };
    let mut recipe = Recipe { tcx, visiting: HashSet::new(), facts: vec![], queried: false, drop_query: false };
    recipe.body(owner)?;
    if !recipe.queried {
        return None;
    }
    let key = format!("{scope}::{name}");
    let site = location(tcx, tcx.def_ident_span(id)?);
    let value = tcx.hir_body_owned_by(owner).value;
    let ty = tcx.typeck(owner).expr_ty(value);
    let decl = format!(
        "layout_query\t{after}\t{key}\t{kind}\t{site}\t{ty:?}\t{:?}\t{:?}",
        tcx.def_path_hash(parent),
        recipe.facts
    );
    let direct = if after { value.peel_blocks() } else { value };
    let parameter = if let ExprKind::Call(fun, []) = direct.kind
        && let ty::FnDef(d, args) = *tcx.typeck(owner).expr_ty(fun).kind()
        && d.krate == tcx.lang_items().sized_trait()?.krate
        && tcx.def_path(d).to_string_no_crate_verbose() == "::mem::needs_drop"
        && let ty::Param(param) = args.skip_binder()[0].as_type()?.kind()
    {
        Some(param.index as usize)
    } else {
        None
    };
    Some(Query {
        key,
        after,
        kind,
        decl,
        uses: vec![],
        unsupported: false,
        drop_query: recipe.drop_query,
        observable: recipe.drop_query && parameter.is_none(),
        parameter,
    })
}

struct Uses<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    queries: &'a mut HashMap<DefId, Query>,
}
impl<'tcx> intravisit::Visitor<'tcx> for Uses<'_, 'tcx> {
    fn visit_pat_expr(&mut self, e: &'tcx hir::PatExpr<'tcx>) {
        if let hir::PatExprKind::Path(ref p) = e.kind
            && let Res::Def(_, id) = self.ck.qpath_res(p, e.hir_id)
            && let Some(q) = self.queries.get_mut(&id)
        {
            q.unsupported = true
        }
        intravisit::walk_pat_expr(self, e)
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if let ExprKind::Path(ref path) = e.kind
            && let Res::Def(_, id) = self.ck.qpath_res(path, e.hir_id)
            && let Some(q) = self.queries.get_mut(&id)
        {
            let owner = e.hir_id.owner.to_def_id();
            let end = if q.after {
                if let hir::Node::Expr(c) = tcx.parent_hir_node(e.hir_id)
                    && let ExprKind::Call(f, []) = c.kind
                    && f.hir_id == e.hir_id
                {
                    c
                } else {
                    q.unsupported = true;
                    e
                }
            } else {
                e
            };
            if e.span.from_expansion()
                || end.span.from_expansion()
                || !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                || (q.kind == "trait" && tcx.hir_body_const_context(e.hir_id.owner.def_id).is_some())
            {
                q.unsupported = true;
            }
            if q.drop_query
                && !q
                    .parameter
                    .and_then(|i| self.ck.node_args(e.hir_id).get(i)?.as_type())
                    .is_some_and(|expected| super::layout_cleanup::guard(tcx, self.ck, end, expected))
            {
                q.observable = true;
            }
            q.uses.push(format!(
                "layout_read\t{}\t{}\t{}\t{}\t{:?}\t{:?}\t{:?}",
                q.after,
                q.key,
                location(tcx, e.span),
                location(tcx, end.span.shrink_to_hi()),
                tcx.def_path_hash(owner),
                self.ck.node_args(e.hir_id),
                self.ck.expr_ty(end)
            ));
        }
        intravisit::walk_expr(self, e)
    }
}

pub fn inspect(tcx: TyCtxt<'_>) {
    let mut queries = HashMap::new();
    for owner in tcx.hir_body_owners() {
        if let Some(q) = query(tcx, owner) {
            queries.insert(owner.to_def_id(), q);
        }
    }
    if queries.is_empty() {
        return;
    }
    for owner in tcx.hir_body_owners() {
        if tcx.has_typeck_results(owner) {
            let mut v = Uses { tcx, ck: tcx.typeck(owner), queries: &mut queries };
            intravisit::Visitor::visit_expr(&mut v, tcx.hir_body_owned_by(owner).value)
        }
    }
    let mut ordered = queries.values().collect::<Vec<_>>();
    ordered.sort_by_key(|q| &q.decl);
    for q in ordered {
        if q.unsupported || q.uses.is_empty() {
            continue;
        }
        let kind = if q.observable {
            "observable"
        } else if q.drop_query {
            "guard"
        } else {
            "layout"
        };
        println!("{}\t{}", q.decl, kind);
        for site in &q.uses {
            println!("{site}")
        }
    }
}
