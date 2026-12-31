//! A private function can configure a local builder with a noncapturing
//! callback, retry failures and return the successful Output. Follow every
//! use of the function and callback. Do not let the opaque result escape.
use super::*;
use hir::def_id::LocalDefId;

#[derive(Default)]
pub(super) struct Retries {
    factories: HashMap<DefId, (usize, Span, usize)>,
    callbacks: HashMap<HirId, (Span, usize)>,
    borrows: HashMap<HirId, Span>,
}

fn plain(pat: &hir::Pat<'_>) -> Option<HirId> {
    match pat.kind {
        hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) => Some(id),
        _ => None,
    }
}

struct Exits<'tcx>(Vec<&'tcx hir::Expr<'tcx>>);
impl<'tcx> Visitor<'tcx> for Exits<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if matches!(e.kind, ExprKind::Ret(..) | ExprKind::Become(..)) {
            self.0.push(e);
        }
        intravisit::walk_expr(self, e);
    }
}

impl<'tcx> Commands<'tcx> {
    // Only a single argument-position impl Fn(&mut Command) -> (). With
    // this form the caller cannot explicitly name a different parameter
    // type or use the parameter in another argument of the same signature.
    fn callback_parameter(&self, owner: LocalDefId) -> Option<usize> {
        let tcx = self.types.tcx;
        let signature = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
        let [param] = tcx.generics_of(owner).own_params.as_slice() else { return None };
        if tcx.def_kind(owner) != DefKind::Fn
            || tcx.visibility(owner).is_public()
            || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            || signature.abi() != rustc_abi::ExternAbi::Rust
            || !param.kind.is_synthetic()
            || adt(signature.output()) != Some(self.output)
        {
            return None;
        }
        let callback = |t: ty::Ty<'tcx>| matches!(t.kind(),ty::Param(p) if p.index==param.index);
        let index = signature.inputs().iter().position(|&arg| callback(arg))?;
        let identity = ty::GenericArgs::identity_for_item(tcx, owner);
        let (mut function, mut unit) = (false, false);
        for (clause, _) in tcx.explicit_clauses_of(owner).instantiate_own(tcx, identity) {
            let clause = clause.skip_norm_wip();
            if let Some(bound) = clause.as_trait_clause() {
                let tr = bound.skip_binder().trait_ref;
                if !callback(tr.self_ty()) {
                    return None;
                }
                if tr.def_id == tcx.lang_items().sized_trait()? {
                    continue;
                }
                if tr.def_id != tcx.lang_items().fn_trait()? || function {
                    return None;
                }
                let ty::Tuple(args) = tr.args.type_at(1).kind() else { return None };
                if args.len() != 1
                    || !matches!(args[0].kind(),ty::Ref(_,t,hir::Mutability::Mut) if adt(*t)==Some(self.types.command))
                {
                    return None;
                }
                function = true;
            } else if let Some(bound) = clause.as_projection_clause() {
                let projection = bound.skip_binder();
                if projection.def_id() != tcx.lang_items().fn_once_output()?
                    || unit
                    || !callback(projection.self_ty())
                    || !projection.term.as_type()?.is_unit()
                {
                    return None;
                }
                unit = true;
            } else {
                return None;
            }
        }
        (function && unit).then_some(index)
    }

    // The normal arm must return the complete successful result. The
    // preceding error pattern can inspect the I/O error, never the Output.
    fn retry_output(&self, owner: LocalDefId, body: &'tcx hir::Body<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
        let tcx = self.types.tcx;
        let ck = tcx.typeck(owner);
        let mut exits = Exits(Vec::new());
        exits.visit_body(body);
        let &[ret] = exits.0.as_slice() else { return None };
        let ExprKind::Ret(Some(value)) = ret.kind else { return None };
        let ExprKind::MethodCall(_, receiver, [], _) = value.kind else { return None };
        let method = ck.type_dependent_def_id(value.hir_id)?;
        let hir::Node::Arm(arm) = tcx.parent_hir_node(ret.hir_id) else { return None };
        let hir::Node::Expr(branch) = tcx.parent_hir_node(arm.hir_id) else { return None };
        let ExprKind::Match(call, [failed, other], hir::MatchSource::Normal) = branch.kind else { return None };
        let hir::PatKind::TupleStruct(ref path, [_], _) = failed.pat.kind else { return None };
        let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(path, failed.pat.hir_id) else { return None };
        let ExprKind::MethodCall(_, _, [], _) = call.kind else { return None };
        let output = ck.type_dependent_def_id(call.hir_id)?;
        if !ck.expr_ty(body.value.peel_blocks()).is_never()
            || arm.hir_id != other.hir_id
            || arm.guard.is_some()
            || arm.body.hir_id != ret.hir_id
            || tcx.lang_items().result_err_variant()? != tcx.opt_parent(ctor)?
            || plain(arm.pat)? != box_slice::binding(ck, receiver)?
            || !ck.expr_adjustments(receiver).is_empty()
            || !self.io_output(ck.expr_ty(call))
            || ck.expr_ty(call) != ck.expr_ty(receiver)
            || !self.inherent(method, adt(ck.expr_ty(receiver))?)
            || tcx.item_name(method).as_str() != "unwrap"
            || !self.inherent(output, self.types.command)
            || tcx.item_name(output).as_str() != "output"
            || [ret, value, branch, call, receiver].iter().any(|e| e.span.from_expansion())
        {
            return None;
        }
        Some(call)
    }

    pub(super) fn factory(
        &mut self,
        owner: LocalDefId,
        decl: &hir::FnDecl<'tcx>,
        body: &'tcx hir::Body<'tcx>,
    ) -> Option<()> {
        let hir::FnRetTy::Return(ret) = decl.output else { return None };
        let index = self.callback_parameter(owner)?;
        let param = body.params.get(index)?;
        let input = decl.inputs.get(index)?;
        let local = plain(param.pat)?;
        let mut commands =
            self.types.paths.iter().filter(|(_, (s, id))| *id == self.types.command && input.span.contains(*s));
        let (&key, &(span, _)) = commands.next()?;
        if commands.next().is_some() || [input.span, param.pat.span, span, ret.span].iter().any(|s| s.from_expansion())
        {
            return None;
        }
        let call = self.retry_output(owner, body)?;
        let result = self.types.take(ret.hir_id, self.output)?;
        self.types.take(key, self.types.command)?;
        self.path("result", result);
        self.path("callback", span);
        self.retries.factories.insert(owner.to_def_id(), (index, result, 0));
        self.retries.callbacks.insert(local, (param.pat.span, 0));
        self.return_sites.insert(call.hir_id, call.span);
        Some(())
    }

    fn invoke_callback(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<()> {
        let tcx = self.types.tcx;
        let hir::Node::Expr(call) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Call(f, [borrow]) = call.kind else { return None };
        let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, inner) = borrow.kind else { return None };
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
        if !matches!(stmt.kind, hir::StmtKind::Semi(_))
            || f.hir_id != e.hir_id
            || tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(e.hir_id)
            || tcx.trait_of_assoc(ck.type_dependent_def_id(call.hir_id)?) != tcx.lang_items().fn_trait()
            || !ck.expr_ty(call).is_unit()
            || adt(ck.expr_ty(inner)) != Some(self.types.command)
            || box_slice::binding(ck, inner).is_none()
            || [call, borrow, inner, e].iter().any(|x| x.span.from_expansion())
            || self.retries.borrows.insert(borrow.hir_id, borrow.span).is_some()
        {
            return None;
        }
        self.retries.callbacks.get_mut(&local)?.1 += 1;
        self.flow("configure", e.span);
        Some(())
    }

    fn flow(&self, kind: &str, span: Span) {
        let tcx = self.types.tcx;
        println!("command_flow\t{}\t{}\t{kind}", location(tcx, span), location(tcx, span.shrink_to_hi()));
    }

    fn invoke_factory(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, def: DefId) -> Option<()> {
        let tcx = self.types.tcx;
        let index = self.retries.factories.get(&def)?.0;
        let hir::Node::Expr(call) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Call(f, args) = call.kind else { return None };
        let arg = args.get(index)?;
        let ExprKind::Closure(closure) = arg.kind else { return None };
        let body = tcx.hir_body(closure.body);
        let [input] = body.params else { return None };
        if f.hir_id != e.hir_id
            || [call, e, arg].iter().any(|a| a.span.from_expansion())
            || input.pat.span.from_expansion()
            || !tcx.closure_captures(closure.def_id).is_empty()
            || !ck.expr_adjustments(arg).is_empty()
            || !matches!(ck.node_type(input.pat.hir_id).kind(),ty::Ref(_,t,hir::Mutability::Mut) if adt(*t)==Some(self.types.command))
        {
            return None;
        }
        if !matches!(input.pat.kind, hir::PatKind::Wild) {
            self.bindings.insert(plain(input.pat)?, (input.pat.span, 0));
        }
        self.record_output(ck, call)?;
        self.retries.factories.get_mut(&def)?.2 += 1;
        self.flow("receive", e.span);
        Some(())
    }

    pub(super) fn configured_borrow(&mut self, borrow: &hir::Expr<'_>) -> bool {
        self.retries.borrows.remove(&borrow.hir_id).is_some()
    }

    pub(super) fn check_remaining(&self) {
        for &span in self.retries.borrows.values() {
            self.refuse("unchecked command handed to callback", span);
        }
    }

    pub(super) fn retry_calls(&mut self) {
        if self.retries.factories.is_empty() {
            return;
        }
        struct Calls<'a, 'tcx> {
            c: &'a mut Commands<'tcx>,
            ck: &'tcx TypeckResults<'tcx>,
        }
        impl<'tcx> Visitor<'tcx> for Calls<'_, 'tcx> {
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let ExprKind::Path(ref p) = e.kind {
                    let c = &mut self.c;
                    match self.ck.qpath_res(p, e.hir_id) {
                        Res::Local(id) if c.retries.callbacks.contains_key(&id) => {
                            if c.invoke_callback(self.ck, e, id).is_none() {
                                c.refuse("command callback must receive a checked local", e.span);
                            }
                        }
                        Res::Def(DefKind::Fn, def) if c.retries.factories.contains_key(&def) => {
                            if c.invoke_factory(self.ck, e, def).is_none() {
                                c.refuse("retry helper requires a direct callback and local output", e.span);
                            }
                        }
                        _ => {}
                    }
                }
                intravisit::walk_expr(self, e);
            }
        }
        let tcx = self.types.tcx;
        for owner in tcx.hir_body_owners() {
            Calls { c: self, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner));
        }
        for &(_, span, count) in self.retries.factories.values() {
            if count == 0 {
                self.refuse("unused command retry helper", span);
            }
        }
        for &(span, count) in self.retries.callbacks.values() {
            if count == 0 {
                self.refuse("unused command callback", span);
            }
        }
    }
}
