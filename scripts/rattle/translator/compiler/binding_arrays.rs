//! Ordinary functions operating on a single, checked integer array.
//! Emit a body from typed HIR, never a foreign declaration for Rust code.
//! Re-check its operations and record through each consumer's rustc.
use super::{
    DefKind, ExprKind, Res, TyCtxt, TypeckResults,
    binding_inline::{self, primitive, settings},
    binding_records::record,
    bindings::{integer, modules},
    hir, projection, ty,
};
use hir::def_id::{DefId, LocalDefId};
use std::collections::{BTreeSet, HashSet};

struct Header<'tcx> {
    text: String,
    record: ty::Ty<'tcx>,
    index: usize,
}

fn header<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<Header<'tcx>> {
    let (inline, abi) = settings(tcx, id)?;
    if tcx.is_const_fn(id) {
        return None;
    }
    let binder = tcx.fn_sig(id).instantiate_identity().skip_norm_wip();
    let sig = binder.skip_binder();
    if !primitive(sig.output()) && !sig.output().is_unit() {
        return None;
    }
    let safety = if sig.safety().is_safe() { "safe" } else { "unsafe" };
    let mut args = vec![];
    let mut target = None;
    for (i, &t) in sig.inputs().iter().enumerate() {
        if primitive(t) {
            args.push(t.to_string());
            continue;
        }
        let (prefix, record) = match *t.kind() {
            ty::RawPtr(t, m) if binder.bound_vars().is_empty() => (if m.is_mut() { "*mut " } else { "*const " }, t),
            ty::Ref(r, t, m) if binder.bound_vars().len() == 1 && matches!(r.kind(), ty::ReBound(..)) => {
                (if m.is_mut() { "&mut " } else { "&" }, t)
            }
            _ => return None,
        };
        let ty::Adt(def, params) = *record.kind() else { return None };
        if def.did().krate != id.krate
            || !def.is_struct()
            || !params.is_empty()
            || def.non_enum_variant().fields.len() != 1
            || target.is_some()
        {
            return None;
        }
        let field = def.non_enum_variant().fields.iter().next()?;
        let t = field.ty(tcx, params).skip_norm_wip();
        if !matches!(*t.kind(),ty::Array(word,_) if integer(word)) {
            return None;
        }
        args.push(format!("{prefix}crate::{}", tcx.item_name(def.did())));
        target = Some((record, i, field.name));
    }
    let (record, index, field) = target?;
    let args = args.join(",");
    let text = format!(
        "{}\t{}\t{inline}\t{abi}\t{args}\t{}\t{safety}\t{field}",
        modules(tcx, id)?,
        tcx.item_name(id),
        sig.output()
    );
    Some(Header { text, record, index })
}

// A trial provider has its own crate disambiguator. Only in the cloned
// hash input, give the record argument a common nominal identity. The
// separately compared record row fixes its path, fields, visibility,
// layout and array type. Keep the argument position, pointer vs borrow,
// mutability, projections, other types, checks and instructions intact.
fn operations<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, header: &Header<'tcx>) -> Option<(String, bool)> {
    if !tcx.is_mir_available(id) || ty::InstanceKind::Item(id).requires_caller_location(tcx) {
        return None;
    }
    let mut body = tcx.optimized_mir(id).clone();
    if body.coroutine.is_some() || body.spread_arg.is_some() || !tcx.promoted_mir(id).is_empty() {
        return None;
    }
    let target = header.record;
    let ty::Adt(def, _) = *target.kind() else { return None };
    let marker = ty::Ty::new_param(tcx, 0, tcx.item_name(def.did()));
    let arg = body.args_iter().nth(header.index)?;
    let slot = &mut body.local_decls[arg];
    slot.ty = match *slot.ty.kind() {
        ty::Ref(region, t, m) if t == target => ty::Ty::new_ref(tcx, region, marker, m),
        ty::RawPtr(t, m) if t == target => ty::Ty::new_ptr(tcx, marker, m),
        _ => return None,
    };
    layout_operands(tcx, &mut body, target, marker);
    use rustc_middle::mir::{AssertKind, TerminatorKind};
    let checks = body.basic_blocks.iter().any(|block| {
        matches!(&block.terminator().kind,TerminatorKind::Assert{msg,..} if matches!(**msg,
            AssertKind::MisalignedPointerDereference{..}|AssertKind::NullPointerDereference))
    });
    Some((projection::body_hash(tcx, body)?, checks))
}

pub(super) fn demand(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
) -> Option<String> {
    let spec = header(tcx, id)?;
    let record_id = spec.record.ty_adt_def()?.did();
    if !names.contains(&record_id) {
        return None;
    }
    let (runtime, checks) = operations(tcx, id, &spec)?;
    let item = record(tcx, record_id, names, result)?;
    result.insert(item);
    Some(format!("array\t{}\t{checks}\t{runtime}", spec.text))
}

// Debug builds add raw-pointer assertions with type-dependent constants
// for this argument. Keep the exact lang item, assertion, operands and
// branch. Normalize only its single type argument, as for the slot above.
fn layout_operands<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut rustc_middle::mir::Body<'tcx>,
    target: ty::Ty<'tcx>,
    marker: ty::Ty<'tcx>,
) {
    use hir::attrs::lang_items::LangItem;
    use rustc_middle::mir::{Const, ConstOperand, Location, visit::MutVisitor};
    struct Layout<'tcx> {
        tcx: TyCtxt<'tcx>,
        original: ty::GenericArgsRef<'tcx>,
        replacement: ty::GenericArgsRef<'tcx>,
    }
    impl<'tcx> MutVisitor<'tcx> for Layout<'tcx> {
        fn tcx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn visit_const_operand(&mut self, operand: &mut ConstOperand<'tcx>, _: Location) {
            if let Const::Unevaluated(value, ty) = &mut operand.const_
                && *ty == self.tcx.types.usize
                && operand.user_ty.is_none()
                && value.promoted.is_none()
                && value.args == self.original
                && [LangItem::SizeOf, LangItem::AlignOf]
                    .iter()
                    .any(|&key| self.tcx.lang_items().get(key) == Some(value.def))
            {
                value.args = self.replacement;
            }
        }
    }
    Layout { tcx, original: tcx.mk_args(&[target.into()]), replacement: tcx.mk_args(&[marker.into()]) }
        .visit_body_preserves_cfg(body);
}

struct Body<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'a TypeckResults<'tcx>,
    spec: &'a Header<'tcx>,
    locals: Vec<hir::HirId>,
    core: hir::def_id::CrateNum,
}

impl<'tcx> Body<'_, 'tcx> {
    fn bind(&mut self, pat: &hir::Pat<'tcx>) -> Option<String> {
        let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = pat.kind else { return None };
        let i = self.locals.len();
        self.locals.push(binding);
        Some(format!("v{i}"))
    }

    fn array(&self, e: &hir::Expr<'tcx>) -> Option<String> {
        let ExprKind::Field(base, name) = e.kind else { return None };
        let index = self.spec.index;
        let (path, prefix) = match base.kind {
            ExprKind::Unary(hir::UnOp::Deref, arg)
                if matches!(*self.ck.expr_ty(arg).kind(),ty::RawPtr(t,_) if t==self.spec.record)
                    && self.ck.type_dependent_def_id(base.hir_id).is_none() =>
            {
                (arg, format!("(*v{index})"))
            }
            ExprKind::Path(_) if matches!(*self.ck.expr_ty(base).kind(),ty::Ref(_,t,_) if t==self.spec.record) => {
                (base, format!("v{index}"))
            }
            _ => return None,
        };
        let ExprKind::Path(ref p) = path.kind else { return None };
        if self.ck.qpath_res(p, path.hir_id) != Res::Local(*self.locals.get(index)?) {
            return None;
        }
        Some(format!("{prefix}.{}", name.name))
    }

    fn word(&self, e: &hir::Expr<'tcx>) -> Option<String> {
        let ExprKind::Index(field, i, _) = e.kind else { return None };
        if self.ck.type_dependent_def_id(e.hir_id).is_some() || !integer(self.ck.expr_ty(e)) {
            return None;
        }
        Some(format!("{}[{}]", self.array(field)?, self.value(i)?))
    }

    fn value(&self, e: &hir::Expr<'tcx>) -> Option<String> {
        let t = self.ck.expr_ty(e);
        if !primitive(t) || self.ck.type_dependent_def_id(e.hir_id).is_some() || !self.ck.expr_adjustments(e).is_empty()
        {
            return None;
        }
        match &e.kind {
            ExprKind::Index(..) => self.word(e),
            ExprKind::Call(callee, [arg]) => {
                let ExprKind::Path(ref path) = callee.kind else { return None };
                let Res::Def(DefKind::Fn, def) = self.ck.qpath_res(path, callee.hir_id) else { return None };
                let mem = super::external_module(self.tcx, self.core.as_def_id(), "mem")?;
                if !self.tcx.module_children(mem).iter().any(|child| {
                    child.vis.is_public()
                        && child.ident.name == rustc_span::sym::size_of_val
                        && child.res == Res::Def(DefKind::Fn, def)
                }) {
                    return None;
                }
                let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, word) = arg.kind else { return None };
                Some(format!("::core::mem::size_of_val(&{})", self.word(word)?))
            }
            ExprKind::Binary(op, left, right) => {
                Some(format!("({} {} {})", self.value(left)?, op.node.as_str(), self.value(right)?))
            }
            ExprKind::Unary(op @ (hir::UnOp::Neg | hir::UnOp::Not), x) => {
                Some(format!("({}{})", op.as_str(), self.value(x)?))
            }
            ExprKind::Cast(x, _) if integer(t) => Some(format!("({} as {t})", self.value(x)?)),
            _ => binding_inline::expr(self.ck, &self.locals, e),
        }
    }

    fn statement(&mut self, s: &hir::Stmt<'tcx>) -> Option<String> {
        match s.kind {
            hir::StmtKind::Let(local) if local.els.is_none() && local.ty.is_none() && local.super_.is_none() => {
                let init = local.init?;
                if let hir::PatKind::Tuple(pats, rest) = local.pat.kind {
                    let ExprKind::Tup(values) = init.kind else { return None };
                    if rest.as_opt_usize().is_some() || pats.len() < 2 || pats.len() != values.len() {
                        return None;
                    }
                    let values = values.iter().map(|v| self.value(v)).collect::<Option<Vec<_>>>()?;
                    let names = pats.iter().map(|p| self.bind(p)).collect::<Option<Vec<_>>>()?;
                    return Some(format!("let ({}) = ({});", names.join(", "), values.join(", ")));
                }
                let val = self.value(init)?;
                Some(format!("let {} = {val};", self.bind(local.pat)?))
            }
            hir::StmtKind::Semi(e) => match &e.kind {
                ExprKind::Ret(None) => Some("return;".to_owned()),
                ExprKind::Ret(Some(v)) => Some(format!("return {};", self.value(v)?)),
                ExprKind::AssignOp(op, l, r) if self.ck.type_dependent_def_id(e.hir_id).is_none() => {
                    Some(format!("{} {} {};", self.word(l)?, op.node.as_str(), self.value(r)?))
                }
                ExprKind::MethodCall(_, recv, [arg], _) => {
                    let id = self.ck.type_dependent_def_id(e.hir_id)?;
                    if id.krate != self.core
                        || self.tcx.trait_of_assoc(id).is_some()
                        || self.tcx.item_name(id).as_str() != "fill"
                        || !matches!(
                            self.tcx.type_of(self.tcx.impl_of_assoc(id)?).instantiate_identity().skip_norm_wip().kind(),
                            ty::Slice(_)
                        )
                    {
                        return None;
                    }
                    Some(format!("{}.fill({});", self.array(recv)?, self.value(arg)?))
                }
                _ => None,
            },
            _ => None,
        }
    }
}

pub(super) fn supply(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<String> {
    let spec = header(tcx, id.to_def_id())?;
    let body = tcx.hir_body_owned_by(id);
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    if !matches!(block.rules, hir::BlockCheckMode::DefaultBlock) {
        return None;
    }
    let mut state = Body {
        tcx,
        ck: tcx.typeck(id),
        spec: &spec,
        locals: vec![],
        core: tcx.get_diagnostic_item(rustc_span::sym::From)?.krate,
    };
    for p in body.params {
        state.bind(p.pat)?;
    }
    let mut code = block.stmts.iter().map(|s| state.statement(s)).collect::<Option<Vec<_>>>()?;
    if let Some(v) = block.expr {
        code.push(state.value(v)?);
    }
    Some(format!("array-body\t{}\t{{ {} }}", spec.text, code.join(" ")))
}
