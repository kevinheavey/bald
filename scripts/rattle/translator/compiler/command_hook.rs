//! A multithreaded fork must not call back into Rattle. Identify a
//! move closure containing one external operation on the current thread
//! and a plain integer record. This describes a candidate for a native
//! comparison. No substitution is authorized by these facts alone.
use super::*;
use rustc_middle::hir::place::PlaceBase;
use std::collections::VecDeque;

// A definition can live in a private module and be re-exported publicly.
// Use an actual visible path to the exact definition in the comparison.
fn visible(tcx: TyCtxt<'_>, target: DefId) -> Option<String> {
    if target.is_local() || tcx.generics_of(target).count() != 0 {
        return None;
    }
    let mut visit = VecDeque::from([(target.krate.as_def_id(), String::new())]);
    let mut seen = HashSet::new();
    while let Some((module, prefix)) = visit.pop_front() {
        if !seen.insert(module) {
            continue;
        }
        for entry in tcx.module_children(module) {
            let Res::Def(kind, id) = entry.res else { continue };
            if id.krate != target.krate || !entry.vis.is_public() {
                continue;
            }
            let name = entry.ident.name;
            if id == target {
                return Some(format!("{prefix}::{name}"));
            }
            if kind == DefKind::Mod {
                visit.push_back((id, format!("{prefix}::{name}")));
            }
        }
    }
    None
}

fn initialized_words<'tcx>(tcx: TyCtxt<'tcx>, env: ty::TypingEnv<'tcx>, mut t: ty::Ty<'tcx>) -> Option<()> {
    if !tcx.type_is_copy_modulo_regions(env, t) || t.needs_drop(tcx, env) {
        return None;
    }
    loop {
        let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
        if layout.size.bytes() != 128 || layout.align.abi.bytes() != 8 {
            return None;
        }
        let ty::Adt(record, args) = *t.kind() else {
            return matches!(*t.kind(),ty::Array(elem,_) if elem==tcx.types.u64).then_some(());
        };
        let repr = record.repr();
        if !record.is_struct()
            || !args.is_empty()
            || !(repr.c() || repr.transparent())
            || repr.packed()
            || repr.align.is_some()
            || layout.fields.count() != 1
            || layout.fields.offset(0).bytes() != 0
        {
            return None;
        }
        t = record.non_enum_variant().fields.iter().next()?.ty(tcx, args).skip_norm_wip();
    }
}

fn plain_local<'tcx>(ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<(HirId, String)> {
    let ExprKind::Path(hir::QPath::Resolved(None, path)) = e.kind else { return None };
    let [seg] = path.segments else { return None };
    if e.span.from_expansion() || seg.ident.span.from_expansion() {
        return None;
    }
    Some((box_slice::binding(ck, e)?, seg.ident.name.to_string()))
}

impl<'tcx> Commands<'tcx> {
    pub(super) fn select_hook(
        &self,
        outer: &TypeckResults<'tcx>,
        call: &'tcx hir::Expr<'tcx>,
        receiver: &'tcx hir::Expr<'tcx>,
        arg: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        let (_, builder) = plain_local(outer, receiver)?;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
        if !matches!(stmt.kind,hir::StmtKind::Semi(e) if e.hir_id==call.hir_id) || arg.span.from_expansion() {
            return None;
        }
        let ExprKind::Closure(closure) = arg.kind else { return None };
        let [capture] = tcx.closure_captures(closure.def_id) else { return None };
        let PlaceBase::Upvar(key) = capture.place.base else { return None };
        if !matches!(capture.info.capture_kind, ty::UpvarCapture::ByValue) || !capture.place.projections.is_empty() {
            return None;
        }
        let captured = capture.place.base_ty;
        let owner = adt(captured)?;
        initialized_words(tcx, ty::TypingEnv::post_analysis(tcx, closure.def_id), captured)?;
        let body = tcx.hir_body(closure.body);
        let ck = tcx.typeck(closure.def_id);
        if !body.params.is_empty() {
            return None;
        }
        let ExprKind::Block(block, None) = body.value.kind else { return None };
        let [stmt] = block.stmts else { return None };
        let hir::StmtKind::Let(discard) = stmt.kind else { return None };
        if !matches!(discard.pat.kind, hir::PatKind::Wild)
            || discard.els.is_some()
            || discard.ty.is_some()
            || stmt.span.from_expansion()
        {
            return None;
        }
        let tail = block.expr?;
        let ExprKind::Call(ok, [unit]) = tail.kind else { return None };
        let ExprKind::Path(ref q) = ok.kind else { return None };
        let Res::Def(DefKind::Ctor(..), ok) = ck.qpath_res(q, ok.hir_id) else { return None };
        if tcx.opt_parent(ok)? != tcx.lang_items().result_ok_variant()?
            || !matches!(unit.kind, ExprKind::Tup([]))
            || tail.span.from_expansion()
        {
            return None;
        }

        let operation = discard.init?;
        let ExprKind::Call(f, [pid, addr]) = operation.kind else { return None };
        let ExprKind::Path(ref q) = f.kind else { return None };
        let Res::Def(DefKind::Fn, def) = ck.qpath_res(q, f.hir_id) else { return None };
        let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, local) = addr.kind else { return None };
        let (from, field) = plain_local(ck, local)?;
        if key.var_path.hir_id != from
            || def.krate != owner.krate
            || ck.expr_ty(local) != captured
            || !ck.expr_adjustments(local).is_empty()
            || !matches!(*ck.expr_ty_adjusted(addr).kind(),ty::Ref(_,t,hir::Mutability::Not) if t==captured)
        {
            return None;
        }
        let (zero, constructor) = if let ExprKind::Call(ctor, [raw]) = pid.kind {
            let ExprKind::Path(ref path @ hir::QPath::TypeRelative(..)) = ctor.kind else { return None };
            let Res::Def(DefKind::AssocFn, init) = ck.qpath_res(path, ctor.hir_id) else { return None };
            let id = adt(ck.expr_ty(pid))?;
            if id.krate != def.krate
                || !self.inherent(init, id)
                || tcx.generics_of(init).count() != 0
                || ctor.span.from_expansion()
            {
                return None;
            }
            (raw, format!("{}::{}", visible(tcx, id)?, tcx.item_name(init)))
        } else {
            (pid, "-".to_owned())
        };
        if !matches!(zero.kind, ExprKind::Lit(l) if matches!(l.node,rustc_ast::LitKind::Int(n,_) if n.get()==0))
            || ck.expr_ty(zero) != tcx.types.i32
            || !ck.expr_adjustments(pid).is_empty()
            || [operation, f, pid, addr, zero, unit].iter().any(|e| e.span.from_expansion())
        {
            return None;
        }
        println!(
            "command_hook\t{}\t{}\t{}\t{builder}\t{field}\t{}\t{}\t{}\t{constructor}",
            location(tcx, call.span),
            location(tcx, arg.span),
            location(tcx, call.span.shrink_to_hi()),
            tcx.crate_name(def.krate),
            visible(tcx, owner)?,
            visible(tcx, def)?
        );
        Some(())
    }
}
