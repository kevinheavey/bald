//! The translator carries the entire Unix wait word as a Copy value.
//! Check each source and consumer before changing its type. Layout
//! observations, indirect calls and type-erased escapes stay out of scope.
use super::*;
use rustc_span::sym;

#[derive(Default)]
pub(super) struct Flow {
    locals: HashMap<HirId, Status>,
    inputs: HashMap<(DefId, usize), HirId>,
    formats: HashMap<HirId, HashMap<usize, (Span, usize, DefId)>>,
}

struct Status {
    span: Span,
    parameter: bool,
    incoming: usize,
    reads: usize,
}

impl Status {
    fn new(span: Span, parameter: bool) -> Self {
        Self { span, parameter, incoming: 0, reads: 0 }
    }
}

fn result<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<ty::GenericArgsRef<'tcx>> {
    let ty::Adt(adt, args) = *ty.kind() else { return None };
    tcx.is_diagnostic_item(sym::Result, adt.did()).then_some(args)
}

fn literal_binding(p: &hir::Pat<'_>) -> Option<HirId> {
    if let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = p.kind { Some(id) } else { None }
}

impl<'tcx> Commands<'tcx> {
    pub(super) fn status_parameter(
        &mut self,
        owner: hir::def_id::LocalDefId,
        index: usize,
        param: &hir::Param<'tcx>,
        span: Span,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        let sig = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
        if tcx.def_kind(owner) != DefKind::Fn
            || tcx.visibility(owner).is_public()
            || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            || sig.abi() != rustc_abi::ExternAbi::Rust
            || tcx.generics_of(owner).count() != 0
            || span.from_expansion()
            || param.pat.span.from_expansion()
            || adt(*sig.inputs().get(index)?) != Some(self.status)
        {
            return None;
        }
        let id = literal_binding(param.pat)?;
        self.waits.locals.insert(id, Status::new(span, true));
        self.waits.inputs.insert((owner.to_def_id(), index), id);
        self.path("wait", span);
        Some(())
    }

    // Accept Result<T,E> -> Result<T,F> only with independent evidence
    // about the selected implementation. Its name has no significance.
    fn mapper(
        &self,
        ck: &TypeckResults<'tcx>,
        call: &'tcx hir::Expr<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        success: DefId,
    ) -> Option<&'static str> {
        let tcx = self.types.tcx;
        let ExprKind::MethodCall(seg, receiver, [_], _) = e.kind else { return None };
        if receiver.hir_id != call.hir_id
            || e.span.from_expansion()
            || seg.ident.span.from_expansion()
            || !ck.expr_adjustments(call).is_empty()
            || adt(result(tcx, ck.expr_ty(e))?.type_at(0)) != Some(success)
        {
            return None;
        }
        let def = ck.type_dependent_def_id(e.hir_id)?;
        if self.inherent(def, adt(ck.expr_ty(call))?) && tcx.item_name(def).as_str() == "map_err" {
            return Some("try_map_err");
        }
        tcx.trait_of_assoc(def)?;
        let owner = tcx.hir_enclosing_body_owner(e.hir_id);
        let env = ty::TypingEnv::post_analysis(tcx, owner);
        let target = ty::Instance::try_resolve(tcx, env, def, ck.node_args(e.hir_id)).ok()??.def_id();
        let (_, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(target)? else { return None };
        println!(
            "command_mapper\t{}\t{}\t{}\t{}",
            location(tcx, seg.ident.span),
            tcx.item_name(target),
            tcx.crate_name(target.krate),
            tcx.def_path(target).to_string_no_crate_verbose()
        );
        Some("try_adapter")
    }

    pub(super) fn try_binding(
        &self,
        ck: &TypeckResults<'tcx>,
        call: &'tcx hir::Expr<'tcx>,
        success: DefId,
    ) -> Option<(&'tcx hir::Pat<'tcx>, &'static str)> {
        let tcx = self.types.tcx;
        let output = result(tcx, ck.expr_ty(call))?;
        if adt(output.type_at(0)) != Some(success) || adt(output.type_at(1)) != Some(self.io_error) {
            return None;
        }
        let hir::Node::Expr(parent) = tcx.parent_hir_node(call.hir_id) else { return None };
        let (value, how) = if matches!(parent.kind, ExprKind::MethodCall(..)) {
            (parent, self.mapper(ck, call, parent, success)?)
        } else {
            (call, "try")
        };
        let hir::Node::Expr(branch) = tcx.parent_hir_node(value.hir_id) else { return None };
        let ExprKind::Call(_, [arg]) = branch.kind else { return None };
        let hir::Node::Expr(expr) = tcx.parent_hir_node(branch.hir_id) else { return None };
        let ExprKind::Match(scrutinee, _, hir::MatchSource::TryDesugar(_)) = expr.kind else { return None };
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(expr.hir_id) else { return None };
        if arg.hir_id != value.hir_id
            || scrutinee.hir_id != branch.hir_id
            || adt(ck.expr_ty(expr)) != Some(success)
            || !ck.expr_adjustments(value).is_empty()
            || !ck.expr_adjustments(expr).is_empty()
            || decl.init?.hir_id != expr.hir_id
            || decl.ty.is_some()
            || decl.els.is_some()
            || decl.span.from_expansion()
        {
            return None;
        }
        Some((decl.pat, how))
    }

    pub(super) fn try_status(&mut self, ck: &TypeckResults<'tcx>, call: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        let (pat, how) = self.try_binding(ck, call, self.status)?;
        let local = literal_binding(pat)?;
        self.waits.locals.insert(local, Status::new(pat.span, false));
        Some(how)
    }

    pub(super) fn unix_status_method(&self, ck: &TypeckResults<'tcx>, def: DefId) -> Option<&'static str> {
        let tcx = self.types.tcx;
        if tcx.trait_of_assoc(def) != Some(self.types.status_extension?)
            || !self.status_imports.iter().any(|import| ck.used_trait_imports.contains(import))
        {
            return None;
        }
        match tcx.item_name(def).as_str() {
            "from_raw" => Some("from_raw"),
            "signal" => Some("signal"),
            "continued" => Some("continued"),
            "core_dumped" => Some("core_dumped"),
            "stopped_signal" => Some("stopped_signal"),
            "into_raw" => Some("into_raw"),
            _ => None,
        }
    }

    pub(super) fn raw_status(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.types.tcx;
        let ExprKind::Call(f, [word]) = e.kind else { return None };
        let ExprKind::Path(ref path @ hir::QPath::TypeRelative(ty, method)) = f.kind else { return None };
        let Res::Def(DefKind::AssocFn, def) = ck.qpath_res(path, f.hir_id) else { return None };
        if self.unix_status_method(ck, def)? != "from_raw"
            || ck.expr_ty(word) != tcx.types.i32
            || e.span.from_expansion()
            || method.ident.span.from_expansion()
            || !ck.expr_adjustments(e).is_empty()
        {
            return None;
        }
        if !self.reaped.raw.remove(&e.hir_id) {
            let hir::Node::LetStmt(decl) = tcx.parent_hir_node(e.hir_id) else { return None };
            if decl.ty.is_some() || decl.els.is_some() || decl.init?.hir_id != e.hir_id || decl.span.from_expansion() {
                return None;
            }
            let local = literal_binding(decl.pat)?;
            self.waits.locals.insert(local, Status::new(decl.pat.span, false));
        }
        let span = self.types.take(ty.hir_id, self.status)?;
        self.path("wait", span);
        println!("command_method\t{}\tfrom_raw\ti32", location(tcx, method.ident.span));
        Some(())
    }

    fn use_status(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<&'static str> {
        let tcx = self.types.tcx;
        if e.span.from_expansion()
            || tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(e.hir_id)
            || adt(ck.expr_ty(e)) != Some(self.status)
        {
            return None;
        }
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        let kind = match parent.kind {
            ExprKind::MethodCall(_, receiver, [], _)
                if receiver.hir_id == e.hir_id && !parent.span.from_expansion() =>
            {
                let method = ck.type_dependent_def_id(parent.hir_id)?;
                if self.inherent(method, self.status) {
                    match tcx.item_name(method).as_str() {
                        "success" => "success",
                        "code" => "code",
                        _ => return None,
                    }
                } else {
                    self.unix_status_method(ck, method)?
                }
            }
            ExprKind::Call(f, args) if ck.expr_adjustments(e).is_empty() && !parent.span.from_expansion() => {
                let ExprKind::Path(ref path) = f.kind else { return None };
                let Res::Def(DefKind::Fn, target) = ck.qpath_res(path, f.hir_id) else { return None };
                let index = args.iter().position(|a| a.hir_id == e.hir_id)?;
                let to = *self.waits.inputs.get(&(target, index))?;
                if self.waits.locals.get(&local)?.parameter {
                    return None;
                }
                self.waits.locals.get_mut(&to)?.incoming += 1;
                "pass"
            }
            ExprKind::AddrOf(_, hir::Mutability::Not, _)
                if ck.expr_adjustments(e).is_empty() && parent.span.from_expansion() =>
            {
                self.register_display(e, parent, self.status)?;
                "display"
            }
            _ => return None,
        };
        self.waits.locals.get_mut(&local)?.reads += 1;
        Some(kind)
    }

    pub(super) fn register_display(
        &mut self,
        e: &hir::Expr<'tcx>,
        parent: &hir::Expr<'tcx>,
        expected: DefId,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        // rustc lowers format_args! to a tuple of references and
        // an array of calls to Argument::new_* on its fields.
        let hir::Node::Expr(tuple) = tcx.parent_hir_node(parent.hir_id) else { return None };
        let ExprKind::Tup(values) = tuple.kind else { return None };
        let hir::Node::LetStmt(def) = tcx.parent_hir_node(tuple.hir_id) else { return None };
        if !tuple.span.from_expansion() || def.init?.hir_id != tuple.hir_id {
            return None;
        }
        let slot = values.iter().position(|x| x.hir_id == parent.hir_id)?;
        let id = literal_binding(def.pat)?;
        self.waits.formats.entry(id).or_default().insert(slot, (e.span, 0, expected));
        Some(())
    }

    fn display_use(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<()> {
        let tcx = self.types.tcx;
        let hir::Node::Expr(field) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Field(_, name) = field.kind else { return None };
        let index = name.name.as_str().parse::<usize>().ok()?;
        let Some(&(_, _, expected)) = self.waits.formats.get(&local)?.get(&index) else {
            return Some(());
        };
        let hir::Node::Expr(call) = tcx.parent_hir_node(field.hir_id) else { return None };
        let ExprKind::Call(f, [arg]) = call.kind else { return None };
        let ExprKind::Path(ref q) = f.kind else { return None };
        let Res::Def(DefKind::AssocFn, def) = ck.qpath_res(q, f.hir_id) else { return None };
        if arg.hir_id != field.hir_id
            || !call.span.from_expansion()
            || !self.inherent(def, tcx.lang_items().format_argument()?)
            || tcx.item_name(def) != sym::new_display
            || adt(ck.expr_ty(field).peel_refs()) != Some(expected)
        {
            return None;
        }
        self.waits.formats.get_mut(&local)?.get_mut(&index)?.1 += 1;
        Some(())
    }

    fn known_source(&self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, index: usize) -> Option<()> {
        let tcx = self.types.tcx;
        let hir::Node::Expr(call) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Call(f, args) = call.kind else { return None };
        let binding = box_slice::binding(ck, args.get(index)?)?;
        (f.hir_id == e.hir_id && !call.span.from_expansion() && !self.waits.locals.get(&binding)?.parameter)
            .then_some(())
    }

    pub(super) fn inspect_waits(&mut self) {
        if self.waits.locals.is_empty() && self.texts.is_empty() {
            return;
        }
        struct Uses<'a, 'tcx> {
            commands: &'a mut Commands<'tcx>,
            ck: &'tcx TypeckResults<'tcx>,
        }
        impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                let c = &mut self.commands;
                let tcx = c.types.tcx;
                if let ExprKind::Path(ref q) = e.kind {
                    match self.ck.qpath_res(q, e.hir_id) {
                        Res::Local(id) if c.texts.contains_key(&id) => {
                            if c.read_text(self.ck, e, id).is_none() {
                                c.refuse("decoded output escapes or has an unsupported use", e.span);
                            }
                        }
                        Res::Local(id) if c.waits.locals.contains_key(&id) => {
                            if let Some(form) = c.use_status(self.ck, e, id) {
                                println!(
                                    "command_wait\t{}\t{}\t{form}",
                                    location(tcx, e.span),
                                    location(tcx, e.span.shrink_to_hi())
                                );
                            } else {
                                c.refuse("exit status escapes or has an unsupported use", e.span);
                            }
                        }
                        Res::Local(id) if c.waits.formats.contains_key(&id) => {
                            if c.display_use(self.ck, e, id).is_none() {
                                c.refuse("unsupported exit status formatting or decoded output formatting", e.span);
                            }
                        }
                        Res::Def(DefKind::Fn, target) if target.is_local() => {
                            for &(id, index) in c.waits.inputs.keys() {
                                if id == target && c.known_source(self.ck, e, index).is_none() {
                                    c.refuse("exit status helper must receive a checked local", e.span);
                                }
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
            Uses { commands: self, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner));
        }
        for s in self.waits.locals.values() {
            if s.parameter && s.incoming == 0 || s.reads == 0 {
                self.refuse("exit status needs a checked source and use", s.span);
            }
        }
        for &(span, count, _) in self.texts.values() {
            if count == 0 {
                self.refuse("unused decoded command output", span);
            }
        }
        for &(span, count, _) in self.waits.formats.values().flat_map(|t| t.values()) {
            if count == 0 {
                self.refuse("missing exit status or decoded output display argument", span);
            }
        }
    }
}

// A trait method may accept Result<ExitStatus, _> and return the same
// type while replacing the status. Inspect the selected implementation
// in its defining crate, where its typed body is available. Accept a
// direct map_err or a two-arm Result match. No part of the
// success value may enter the conversion.
pub(super) fn mappers(tcx: TyCtxt<'_>) {
    for local in tcx.hir_free_items() {
        let id = local.owner_id.to_def_id();
        if !matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true }) {
            continue;
        }
        let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        let Some(args) = result(tcx, ty) else {
            continue;
        };
        let ty::Param(success) = *args.type_at(0).kind() else {
            continue;
        };
        if args.type_at(1) == args.type_at(0) {
            continue;
        }
        for associated in tcx.associated_items(id).in_definition_order() {
            if associated.is_fn()
                && let Some(owner) = associated.def_id.as_local()
                && passthrough(tcx, owner, ty, success).is_some()
            {
                let name = tcx.def_path(associated.def_id).to_string_no_crate_verbose();
                println!("status_passthrough\t{name}");
                println!("status_origin\t{name}\t{}", location(tcx, tcx.def_span(owner)));
            }
        }
    }
}
fn passthrough<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: hir::def_id::LocalDefId,
    receiver: ty::Ty<'tcx>,
    success: ty::ParamTy,
) -> Option<()> {
    let sig = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
    let [first, context] = sig.inputs() else { return None };
    let output = result(tcx, sig.output())?;
    let ok = output.type_at(0);
    if *first != receiver
        || *ok.kind() != ty::Param(success)
        || [result(tcx, receiver)?.type_at(1), *context, output.type_at(1)]
            .into_iter()
            .any(|ty| ty.walk().any(|arg| arg.as_type() == Some(ok)))
    {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner);
    let [recv, param] = body.params else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let call = block.expr?;
    if block.stmts.is_empty() && matches!(call.kind, ExprKind::Match(..)) {
        return matched(tcx, tcx.typeck(owner), call, literal_binding(recv.pat)?, literal_binding(param.pat)?, ok);
    }
    let ExprKind::MethodCall(_, from, [argument], _) = call.kind else { return None };
    if !block.stmts.is_empty() || call.span.from_expansion() || argument.span.from_expansion() {
        return None;
    }
    let ck = tcx.typeck(owner);
    let def = ck.type_dependent_def_id(call.hir_id)?;
    if tcx.item_name(def).as_str() != "map_err"
        || tcx.trait_of_assoc(def).is_some()
        || !tcx.inherent_impls(adt(receiver)?).contains(&tcx.impl_of_assoc(def)?)
        || box_slice::binding(ck, from)? != literal_binding(recv.pat)?
        || !ck.expr_adjustments(from).is_empty()
    {
        return None;
    }
    let ExprKind::Closure(closure) = argument.kind else { return None };
    let inside = tcx.hir_body(closure.body);
    let [error] = inside.params else { return None };
    let ExprKind::Call(callee, [left, right]) = inside.value.kind else { return None };
    let ExprKind::Path(hir::QPath::Resolved(None, path)) = callee.kind else { return None };
    if !matches!(path.res, Res::Def(DefKind::Fn, _))
        || path.segments.iter().any(|seg| seg.args.is_some())
        || [left, right, callee, inside.value]
            .iter()
            .any(|e| e.span.from_expansion() || !ck.expr_adjustments(e).is_empty())
        || box_slice::binding(ck, left)? != literal_binding(param.pat)?
        || box_slice::binding(ck, right)? != literal_binding(error.pat)?
    {
        return None;
    }
    Some(())
}

// A direct Result match may hand only its error to another method. Both
// arms must return the genuine Result constructors, and the success arm
// must move its exact binding without any adjustments or extra statements.
fn matched<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    value: &'tcx hir::Expr<'tcx>,
    recv: HirId,
    context: HirId,
    success: ty::Ty<'tcx>,
) -> Option<()> {
    let ExprKind::Match(input, arms, hir::MatchSource::Normal) = value.kind else { return None };
    let plain = |e: &'tcx hir::Expr<'tcx>| !e.span.from_expansion() && ck.expr_adjustments(e).is_empty();
    if arms.len() != 2 || !plain(value) || !plain(input) || box_slice::binding(ck, input)? != recv {
        return None;
    }
    let ok = tcx.lang_items().result_ok_variant()?;
    let err = tcx.lang_items().result_err_variant()?;
    let mut seen = HashSet::new();
    for arm in arms {
        if arm.guard.is_some() || arm.span.from_expansion() || arm.pat.span.from_expansion() || !plain(arm.body) {
            return None;
        }
        let hir::PatKind::TupleStruct(ref path, [pat], _) = arm.pat.kind else { return None };
        let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(path, arm.pat.hir_id) else { return None };
        let variant = tcx.opt_parent(ctor)?;
        let binding = literal_binding(pat)?;
        let ExprKind::Call(callee, [arg]) = arm.body.kind else { return None };
        let ExprKind::Path(ref q) = callee.kind else { return None };
        if !plain(callee)
            || !plain(arg)
            || !seen.insert(variant)
            || !matches!(ck.qpath_res(q,callee.hir_id),Res::Def(DefKind::Ctor(..),id) if id==ctor)
        {
            return None;
        }
        if variant == ok {
            if ck.expr_ty(arg) != success || box_slice::binding(ck, arg)? != binding {
                return None;
            }
        } else if variant == err {
            let ExprKind::MethodCall(segment, from, [label], _) = arg.kind else { return None };
            let method = ck.type_dependent_def_id(arg.hir_id)?;
            if tcx.def_kind(method) != DefKind::AssocFn
                || segment.args.is_some()
                || !plain(from)
                || !plain(label)
                || box_slice::binding(ck, from)? != binding
                || box_slice::binding(ck, label)? != context
                || ck
                    .node_args(arg.hir_id)
                    .iter()
                    .any(|a| a.as_type().is_some_and(|ty| ty.walk().any(|x| x.as_type() == Some(success))))
            {
                return None;
            }
        } else {
            return None;
        }
    }
    Some(())
}
