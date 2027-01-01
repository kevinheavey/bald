//! Recover closed groups of immutable byte cursors. Integer positions
//! can only stand in for raw pointers when all origins, steps, reads
//! and calls are known. Leave any other pointer computation untouched.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, hir, intravisit, location, ty};
use hir::{HirId, Mutability::Not, def_id::DefId};
use rustc_span::{Span, sym};
use std::collections::{HashMap, HashSet};

fn raw_byte<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    matches!(*ty.kind(), ty::RawPtr(t, Not) if t == tcx.types.u8)
}

fn raw_word<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    matches!(*ty.kind(), ty::RawPtr(t, Not) if t == tcx.types.usize)
}

fn bytes<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    matches!(*ty.kind(), ty::Ref(_, s, Not) if matches!(*s.kind(),ty::Slice(t) if t == tcx.types.u8))
}

struct Function<'tcx> {
    body: &'tcx hir::Body<'tcx>,
    ident: Span,
    input: Option<(HirId, Span)>,
    raw: Vec<(usize, HirId, Span)>,
}

impl<'tcx> Function<'tcx> {
    fn read(tcx: TyCtxt<'tcx>, item: &'tcx hir::Item<'tcx>) -> Option<Self> {
        let hir::ItemKind::Fn { sig, ident, body, has_body: true, .. } = item.kind else {
            return None;
        };
        let body = tcx.hir_body(body);
        let ck = tcx.typeck(item.owner_id.def_id);
        let mut raw = Vec::new();
        let mut input = None;
        for (i, (param, ty)) in body.params.iter().zip(sig.decl.inputs).enumerate() {
            let t = ck.node_type(param.pat.hir_id);
            if bytes(tcx, t) {
                let hir::PatKind::Binding(hir::BindingMode::NONE, id, name, None) = param.pat.kind else {
                    return None;
                };
                if input.replace((id, name.span)).is_some() {
                    return None;
                }
            } else if raw_byte(tcx, t) {
                let hir::PatKind::Binding(_, id, _, None) = param.pat.kind else {
                    return None;
                };
                if !matches!(ty.kind, hir::TyKind::Ptr(_)) || !item.vis_span.is_empty() {
                    return None;
                }
                raw.push((i, id, ty.span));
            } else if t.is_raw_ptr() {
                return None;
            }
        }
        (input.is_some() == raw.is_empty()).then_some(Self { body, ident: ident.span, input, raw })
    }
}

#[derive(Default)]
struct Evidence {
    edits: Vec<(&'static str, Vec<Span>)>,
    calls: HashSet<(DefId, HirId)>,
    word: bool,
    unaligned: bool,
}

struct Check<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    helpers: &'a HashMap<DefId, Function<'tcx>>,
    input: Option<HirId>,
    locals: HashSet<HirId>,
    allowed: HashSet<HirId>,
    failed: bool,
    facts: Evidence,
}

type Expr<'a> = &'a hir::Expr<'a>;

impl<'tcx> Check<'_, 'tcx> {
    fn edit(&mut self, tag: &'static str, e: Expr<'tcx>, args: &[Expr<'tcx>]) -> Option<()> {
        let spans = std::iter::once(e.span).chain(args.iter().map(|a| a.span)).collect::<Vec<_>>();
        if spans.iter().any(|s| s.from_expansion() || s.is_empty()) {
            return None;
        }
        self.facts.edits.push((tag, spans));
        Some(())
    }

    fn local(&self, e: Expr<'tcx>) -> Option<HirId> {
        let ExprKind::Path(ref path) = e.kind else {
            return None;
        };
        let Res::Local(id) = self.ck.qpath_res(path, e.hir_id) else {
            return None;
        };
        Some(id)
    }

    fn permit(&mut self, p: Expr<'tcx>) -> Option<()> {
        if !raw_byte(self.tcx, self.ck.expr_ty(p)) || !self.ck.expr_adjustments(p).is_empty() {
            return None;
        }
        self.allowed.insert(p.hir_id);
        Some(())
    }

    fn inherent(&self, e: Expr<'tcx>) -> Option<&'static str> {
        let id = self.ck.type_dependent_def_id(e.hir_id)?;
        if !matches!(self.tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false })))
            || id.krate != self.tcx.get_diagnostic_item(sym::From)?.krate
        {
            return None;
        }
        match self.tcx.item_name(id).as_str() {
            "as_ptr" => Some("as_ptr"),
            "add" => Some("add"),
            "sub" => Some("sub"),
            "offset" => Some("offset"),
            "read_unaligned" => Some("read_unaligned"),
            _ => None,
        }
    }

    // A word pointer may only be the immediate operand of a word read.
    fn word(&mut self, e: Expr<'tcx>, ptr: Expr<'tcx>, aligned: bool) -> Option<()> {
        let ExprKind::Cast(base, _) = ptr.kind else {
            return None;
        };
        // A raw dereference can also name a place. A reference to a
        // freshly decoded usize could have a different address. Require
        // a plain by-value initializer for every aligned load.
        if aligned {
            let hir::Node::LetStmt(local) = self.tcx.parent_hir_node(e.hir_id) else {
                return None;
            };
            if !matches!(local.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None))
                || local.init.is_none_or(|v| v.hir_id != e.hir_id)
                || !self.ck.expr_adjustments(e).is_empty()
            {
                return None;
            }
        }
        if !raw_word(self.tcx, self.ck.expr_ty(ptr))
            || self.ck.expr_ty(e) != self.tcx.types.usize
            || !self.ck.expr_adjustments(ptr).is_empty()
        {
            return None;
        }
        self.allowed.insert(ptr.hir_id);
        self.permit(base)?;
        self.facts.word |= aligned;
        self.facts.unaligned |= !aligned;
        self.edit(if aligned { "word" } else { "unaligned" }, e, &[base])
    }

    fn cursor(&mut self, e: Expr<'tcx>) -> Option<()> {
        // No unconstrained raw binding, call returning a pointer,
        // integer-derived address or manufactured provenance.
        match e.kind {
            ExprKind::Path(_) => self.locals.contains(&self.local(e)?).then_some(()),
            ExprKind::MethodCall(_, recv, [], _) if self.inherent(e)? == "as_ptr" => {
                if self.local(recv)? != self.input? || !bytes(self.tcx, self.ck.expr_ty(recv)) {
                    return None;
                }
                self.edit("zero", e, &[])
            }
            ExprKind::MethodCall(_, base, [distance], _) => {
                let op = self.inherent(e)?;
                self.permit(base)?;
                let ty = self.ck.expr_ty(distance);
                if matches!(op, "add" | "sub") && ty == self.tcx.types.usize {
                    self.edit(op, e, &[base, distance])
                } else if op == "offset" && ty == self.tcx.types.isize {
                    self.edit("offset", e, &[base, distance])
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn check(&mut self, e: Expr<'tcx>) -> Option<()> {
        let t = self.ck.expr_ty(e);
        if t.is_raw_ptr() {
            if !self.allowed.remove(&e.hir_id) || e.span.from_expansion() {
                return None;
            }
            return if raw_byte(self.tcx, t) { self.cursor(e) } else { raw_word(self.tcx, t).then_some(()) };
        }
        match e.kind {
            ExprKind::Call(f, args) => {
                if let ty::FnDef(def, _) = *self.ck.expr_ty(f).kind()
                    && let Some(callee) = self.helpers.get(&def)
                {
                    if !matches!(f.kind, ExprKind::Path(_)) || args.len() != callee.body.params.len() {
                        return None;
                    }
                    for (index, _, _) in &callee.raw {
                        self.permit(&args[*index])?;
                    }
                    self.facts.calls.insert((def, f.hir_id));
                    self.facts.edits.push(("call", vec![e.span, args[0].span, callee.ident]));
                } else if let ty::FnDef(def, _) = *self.ck.expr_ty(f).kind()
                    && t == self.tcx.types.usize
                    && args.len() == 2
                    && args.iter().all(|a| self.ck.expr_ty(a) == t)
                    && self.tcx.get_diagnostic_item(sym::From).is_some_and(|core| core.krate == def.krate)
                    && self.tcx.def_path(def).to_string_no_crate_verbose() == "::cmp::min"
                    && !e.span.from_expansion()
                    && !f.span.from_expansion()
                {
                    // Only a resolved minimum of two native words has
                    // the same semantics as the direct primitive call.
                    self.facts.edits.push(("minimum", vec![f.span]));
                }
            }
            ExprKind::Assign(left, right, _) if self.ck.expr_ty(left).is_raw_ptr() => {
                self.permit(left)?;
                self.permit(right)?;
            }
            ExprKind::Binary(op, left, right) if self.ck.expr_ty(left).is_raw_ptr() => {
                if !op.node.is_comparison() || self.ck.type_dependent_def_id(e.hir_id).is_some() {
                    return None;
                }
                self.permit(left)?;
                self.permit(right)?;
            }
            ExprKind::Unary(hir::UnOp::Deref, p) if self.ck.expr_ty(p).is_raw_ptr() => {
                if raw_word(self.tcx, self.ck.expr_ty(p)) {
                    self.word(e, p, true)?;
                } else {
                    self.permit(p)?;
                    self.edit("read", e, &[p])?;
                }
            }
            ExprKind::MethodCall(_, recv, [], _) if self.ck.expr_ty(recv).is_raw_ptr() => {
                if self.inherent(e)? != "read_unaligned" {
                    return None;
                }
                self.word(e, recv, false)?;
            }
            ExprKind::Cast(p, _) if self.ck.expr_ty(p).is_raw_ptr() && t == self.tcx.types.usize => {
                self.permit(p)?;
                self.edit("address", e, &[p])?;
            }
            _ => (),
        }
        Some(())
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for Check<'_, 'tcx> {
    fn visit_local(&mut self, l: &'tcx hir::LetStmt<'tcx>) {
        if let Some(init) = l.init
            && self.ck.expr_ty(init).is_raw_ptr()
        {
            if let hir::PatKind::Binding(_, id, _, None) = l.pat.kind
                && l.ty.is_none()
                && l.els.is_none()
                && self.permit(init).is_some()
            {
                self.locals.insert(id);
            } else {
                self.failed = true;
            }
        }
        intravisit::walk_local(self, l);
    }

    fn visit_expr(&mut self, e: Expr<'tcx>) {
        if !self.failed {
            self.failed = self.check(e).is_none();
            intravisit::walk_expr(self, e);
        }
    }

    fn visit_nested_body(&mut self, id: hir::BodyId) {
        // Walk closure bodies too. A pointer can escape through a
        // capture without appearing in the expression for the closure.
        let body = self.tcx.hir_body(id);
        if self.ck.hir_owner != body.value.hir_id.owner {
            self.failed = true;
        } else {
            self.visit_body(body);
        }
    }
}

// Allow only direct calls from other selected functions. This also
// rules out a pointer helper used as a value anywhere else in the crate.
struct Uses<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    helpers: &'a HashMap<DefId, Function<'tcx>>,
    allowed: HashSet<(DefId, HirId)>,
    invalid: bool,
}
impl<'tcx> intravisit::Visitor<'tcx> for Uses<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_expr(&mut self, e: Expr<'tcx>) {
        if let ExprKind::Path(hir::QPath::Resolved(_, path)) = e.kind
            && let Res::Def(DefKind::Fn, id) = path.res
            && self.helpers.contains_key(&id)
            && !self.allowed.remove(&(id, e.hir_id))
        {
            self.invalid = true;
        }
        intravisit::walk_expr(self, e)
    }
}

fn group(tcx: TyCtxt<'_>, parent: DefId, items: &[hir::ItemId]) -> Option<()> {
    let mut helpers = HashMap::new();
    let mut entries = Vec::new();
    for id in items {
        let item = tcx.hir_item(*id);
        if let Some(f) = Function::read(tcx, item) {
            if f.input.is_some() {
                entries.push((id.owner_id.to_def_id(), f));
            } else {
                helpers.insert(id.owner_id.to_def_id(), f);
            }
        }
    }
    let mut evidence = Vec::new();
    let mut calls = HashSet::new();
    let mut words = (false, false);
    for (id, f) in helpers.iter().chain(entries.iter().map(|(id, f)| (id, f))) {
        let mut check = Check {
            tcx,
            ck: tcx.typeck(id.as_local()?),
            helpers: &helpers,
            input: f.input.map(|(id, _)| id),
            locals: f.raw.iter().map(|(_, id, _)| *id).collect(),
            allowed: HashSet::new(),
            failed: false,
            facts: Evidence::default(),
        };
        check.visit_body(f.body);
        if check.failed || !check.allowed.is_empty() {
            return None;
        }
        let mut facts = check.facts;
        if !facts.word {
            facts.edits.retain(|(kind, _)| *kind != "minimum");
        }
        if facts.edits.is_empty() {
            if f.input.is_some() {
                continue;
            }
            return None;
        }
        if let Some((_, span)) = f.input {
            if !facts.edits.iter().any(|(op, _)| *op == "zero") {
                return None;
            }
            evidence.push(("input", vec![f.ident, span]));
        } else {
            evidence.push(("helper", vec![f.ident]));
            for (_, _, span) in &f.raw {
                evidence.push(("pointer", vec![*span]));
            }
        }
        calls.extend(facts.calls);
        words.0 |= facts.word;
        words.1 |= facts.unaligned;
        evidence.extend(facts.edits);
    }
    if words != (true, true)
        || !evidence.iter().any(|(kind, _)| *kind == "input")
        || helpers.keys().any(|def| !calls.iter().any(|(id, _)| id == def))
    {
        return None;
    }
    let mut uses = Uses { tcx, helpers: &helpers, allowed: calls, invalid: false };
    tcx.hir_walk_toplevel_module(&mut uses);
    if uses.invalid || !uses.allowed.is_empty() {
        return None;
    }
    let source = tcx.sess.source_map();
    let first = evidence.first()?.1[0];
    let file = source.lookup_source_file(first.lo()).start_pos;
    let scope = tcx.def_path(parent).to_string_no_crate_verbose();
    let mut rows = Vec::new();
    for (op, spans) in evidence {
        let mut row = format!("word_cursor\t{scope}\t{op}");
        for s in spans {
            if s.from_expansion() || s.is_empty() || source.lookup_source_file(s.lo()).start_pos != file {
                return None;
            }
            row.push_str(&format!("\t{}\t{}", location(tcx, s), location(tcx, s.shrink_to_hi())));
        }
        rows.push(row);
    }
    rows.sort_unstable();
    for row in rows {
        println!("{row}");
    }
    Some(())
}

pub fn discover(tcx: TyCtxt<'_>) {
    // The common case has no reader. Avoid building per-module tables
    // for it, even when a crate contains many free functions.
    let mut readers = HashMap::new();
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        let def = id.owner_id.to_def_id();
        if let hir::ItemKind::Fn { sig, has_body: true, .. } = item.kind
            && item.vis_span.is_empty()
            && let [arg] = sig.decl.inputs
            && matches!(arg.kind, hir::TyKind::Ptr(_))
            && let signature = tcx.fn_sig(def).instantiate_identity().skip_binder()
            && raw_byte(tcx, signature.inputs()[0])
            && signature.output() == tcx.types.usize
            && let parent = tcx.parent(def)
            && tcx.def_kind(parent) == DefKind::Mod
        {
            readers.entry(parent).or_insert_with(Vec::new);
        }
    }
    if readers.is_empty() {
        return;
    }
    for id in tcx.hir_free_items() {
        let def = id.owner_id.to_def_id();
        if tcx.def_kind(def) == DefKind::Fn
            && let Some(group) = readers.get_mut(&tcx.parent(def))
        {
            group.push(id);
        }
    }
    for (parent, functions) in readers {
        group(tcx, parent, &functions);
    }
}
