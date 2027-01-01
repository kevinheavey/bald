//! An inherent method on a process owner can combine more than one
//! source of io::Result<ExitStatus>. Account for every successful arm
//! and every use of the intermediate result.
use super::*;

#[derive(Default)]
pub(super) struct Reaped {
    pub(super) raw: HashSet<HirId>,
    pub(super) waits: HashSet<HirId>,
    results: HashMap<HirId, HirId>,
    methods: HashSet<DefId>,
}

impl<'tcx> Commands<'tcx> {
    fn result_method(&self, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>, name: &str) -> bool {
        let ExprKind::MethodCall(_, base, _, _) = e.kind else { return false };
        let Some(method) = ck.type_dependent_def_id(e.hir_id) else { return false };
        let Some(result) = adt(ck.expr_ty(base)) else { return false };
        let tcx = self.types.tcx;
        tcx.is_diagnostic_item(rustc_span::sym::Result, result)
            && self.inherent(method, result)
            && tcx.item_name(method).as_str() == name
    }

    fn returned_wait(&mut self, ck: &'tcx TypeckResults<'tcx>, arm: &hir::Arm<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let e = arm.body.peel_blocks();
        if arm.guard.is_some() || e.span.from_expansion() || !ck.expr_adjustments(e).is_empty() {
            return None;
        }
        let ExprKind::MethodCall(_, base, args, _) = e.kind else {
            return (Returns { tcx, ck, ok: true }).failure(e);
        };
        let method = ck.type_dependent_def_id(e.hir_id)?;
        if args.is_empty() && self.inherent(method, self.types.child) && tcx.item_name(method).as_str() == "wait" {
            // child_use will also check the binding and the exact method.
            let local = box_slice::binding(ck, base)?;
            let hir::PatKind::TupleStruct(ref path, [field], _) = arm.pat.kind else { return None };
            let hir::PatKind::Binding(_, id, _, None) = field.kind else { return None };
            let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(path, arm.pat.hir_id) else { return None };
            if id != local || !self.store.has_slot(ctor) || !self.reaped.waits.insert(e.hir_id) {
                return None;
            }
            return Some(());
        }
        // map_err can observe the error, never the successful value.
        let mapped = if args.len() == 1 && self.result_method(ck, e, "map_err") { base } else { e };
        let ExprKind::MethodCall(_, _, [arg], _) = mapped.kind else { return None };
        if !self.result_method(ck, mapped, "map") || mapped.span.from_expansion() {
            return None;
        }
        let ExprKind::Closure(closure) = arg.kind else { return None };
        let inner = tcx.hir_body(closure.body);
        let expr = inner.value.peel_blocks();
        let mut returns = Returns { tcx, ck: tcx.typeck(closure.def_id), ok: true };
        returns.visit_body(inner);
        if !returns.ok || !matches!(expr.kind, ExprKind::Call(..)) || !self.reaped.raw.insert(expr.hir_id) {
            return None;
        }
        Some(())
    }

    fn declare_wait(&mut self, owner: hir::def_id::LocalDefId, body: &'tcx hir::Body<'tcx>, span: Span) -> Option<()> {
        let tcx = self.types.tcx;
        let def = owner.to_def_id();
        let sig = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
        if tcx.def_kind(owner) != DefKind::AssocFn
            || tcx.trait_of_assoc(def).is_some()
            || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            || sig.abi() != rustc_abi::ExternAbi::Rust
            || tcx.generics_of(owner).count() != 0
            || !matches!(sig.inputs(), [receiver] if matches!(*receiver.kind(),ty::Ref(_, t,hir::Mutability::Mut) if self.store.owner(t)))
            || !tcx.associated_item(def).is_method()
            || span.from_expansion()
        {
            return None;
        }
        let ck = tcx.typeck(owner);
        let mut returns = Returns { tcx, ck, ok: true };
        returns.visit_body(body);
        if !returns.ok {
            return None;
        }
        let ExprKind::Block(b, _) = body.value.kind else { return None };
        let tail = b.expr?.peel_blocks();
        let value = if let Some(local) = box_slice::binding(ck, tail) {
            let hir::Node::Pat(pat) = tcx.hir_node(local) else { return None };
            let hir::Node::LetStmt(binding) = tcx.parent_hir_node(pat.hir_id) else { return None };
            if !matches!(binding.pat.kind,hir::PatKind::Binding(hir::BindingMode::NONE,id,_,None) if id==local)
                || binding.span.from_expansion()
                || binding.ty.is_some()
                || binding.els.is_some()
                || !ck.expr_adjustments(tail).is_empty()
            {
                return None;
            }
            self.reaped.results.insert(local, tail.hir_id);
            binding.init?.peel_blocks()
        } else {
            tail
        };
        let ExprKind::Match(_, arms, hir::MatchSource::Normal) = value.kind else { return None };
        if value.span.from_expansion() || !ck.expr_adjustments(value).is_empty() || ck.expr_ty(value) != sig.output() {
            return None;
        }
        let before = self.reaped.waits.len();
        for arm in arms {
            self.returned_wait(ck, arm)?;
        }
        if self.reaped.waits.len() == before {
            return None;
        }
        self.reaped.methods.insert(def);
        self.path("wait_return", span);
        Some(())
    }

    pub(super) fn wait_signature(
        &mut self,
        owner: hir::def_id::LocalDefId,
        decl: &hir::FnDecl<'tcx>,
        body: &'tcx hir::Body<'tcx>,
    ) {
        if !self.store.active() {
            return;
        }
        let tcx = self.types.tcx;
        let sig = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
        if let ty::Adt(result, args) = *sig.output().kind()
            && tcx.is_diagnostic_item(rustc_span::sym::Result, result.did())
            && adt(args.type_at(0)) == Some(self.status)
            && adt(args.type_at(1)) == Some(self.io_error)
            && let hir::FnRetTy::Return(ret) = decl.output
            && let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = ret.kind
            && let Some(segment) = path.segments.last()
            && let [hir::GenericArg::Type(inner), ..] = segment.args().args
            && let Some(span) = self.types.take(inner.hir_id, self.status)
            && self.declare_wait(owner, body, span).is_none()
        {
            self.refuse("unsupported exit status result producer", span)
        }
    }

    fn consumed_result(&self, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>, tail: HirId) -> Option<()> {
        if e.hir_id == tail {
            return Some(());
        }
        let tcx = self.types.tcx;
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::MethodCall(_, receiver, [], _) = parent.kind else { return None };
        if receiver.hir_id != e.hir_id || tcx.hir_enclosing_body_owner(e.hir_id) != tcx.hir_enclosing_body_owner(tail) {
            return None;
        }
        if self.result_method(ck, parent, "is_ok") || self.result_method(ck, parent, "is_err") {
            return Some(());
        }
        if !self.result_method(ck, parent, "as_ref") {
            return None;
        }
        let hir::Node::Expr(check) = tcx.parent_hir_node(parent.hir_id) else { return None };
        let ExprKind::MethodCall(_, base, [_], _) = check.kind else { return None };
        (base.hir_id == parent.hir_id && self.result_method(ck, check, "is_err_and")).then_some(())
    }

    fn consumed_call(&self, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let parent = tcx.parent_hir_node(e.hir_id);
        if let hir::Node::LetStmt(local) = parent
            && matches!(local.pat.kind, hir::PatKind::Wild)
            && local.ty.is_none()
            && local.els.is_none()
            && local.init?.hir_id == e.hir_id
        {
            return Some(());
        }
        let hir::Node::Expr(parent) = parent else { return None };
        let ExprKind::MethodCall(_, receiver, [], _) = parent.kind else { return None };
        if receiver.hir_id != e.hir_id {
            return None;
        }
        if self.result_method(ck, parent, "is_ok") || self.result_method(ck, parent, "is_err") {
            return Some(());
        }
        if !self.result_method(ck, parent, "unwrap") {
            return None;
        }
        let hir::Node::Expr(read) = tcx.parent_hir_node(parent.hir_id) else { return None };
        let ExprKind::MethodCall(_, base, [], _) = read.kind else { return None };
        if base.hir_id != parent.hir_id || adt(ck.expr_ty(parent)) != Some(self.status) {
            return None;
        }
        let method = ck.type_dependent_def_id(read.hir_id)?;
        if self.inherent(method, self.status) && matches!(tcx.item_name(method).as_str(), "success" | "code") {
            return Some(());
        }
        self.unix_status_method(ck, method)?;
        Some(())
    }

    pub(super) fn result_use(&self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        if self.reaped.methods.is_empty() {
            return;
        }
        if let Some(local) = box_slice::binding(ck, e)
            && let Some(&tail) = self.reaped.results.get(&local)
            && self.consumed_result(ck, e, tail).is_none()
        {
            self.refuse("unchecked use of returned exit status result", e.span)
        }
        if let ExprKind::MethodCall(..) = e.kind
            && ck.type_dependent_def_id(e.hir_id).is_some_and(|d| self.reaped.methods.contains(&d))
            && self.consumed_call(ck, e).is_none()
        {
            self.refuse("unchecked consumer of returned exit status", e.span)
        }
        if let ExprKind::Path(ref q) = e.kind
            && let Res::Def(DefKind::AssocFn, method) = ck.qpath_res(q, e.hir_id)
            && self.reaped.methods.contains(&method)
        {
            self.refuse("indirect status method", e.span)
        }
    }
}
