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
        local(self.ck, e)
    }

    fn permit(&mut self, p: Expr<'tcx>) -> Option<()> {
        if !raw_byte(self.tcx, self.ck.expr_ty(p)) || !self.ck.expr_adjustments(p).is_empty() {
            return None;
        }
        self.allowed.insert(p.hir_id);
        Some(())
    }

    fn inherent(&self, e: Expr<'tcx>) -> Option<&'static str> {
        inherent(self.tcx, self.ck, e)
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
    emit(tcx, parent, "word_cursor", evidence)
}
fn emit(tcx: TyCtxt<'_>, parent: DefId, tag: &str, evidence: Vec<(&str, Vec<Span>)>) -> Option<()> {
    let source = tcx.sess.source_map();
    let first = evidence.first()?.1[0];
    let file = source.lookup_source_file(first.lo()).start_pos;
    let scope = tcx.def_path(parent).to_string_no_crate_verbose();
    let mut rows = Vec::new();
    for (op, spans) in evidence {
        let mut row = format!("{tag}\t{scope}\t{op}");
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
    let mut tails = HashMap::new();
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        let def = id.owner_id.to_def_id();
        if let hir::ItemKind::Fn { sig, has_body: true, .. } = item.kind
            && item.vis_span.is_empty()
            && matches!(sig.decl.inputs.len(), 1 | 3)
            && sig.decl.inputs.iter().all(|arg| matches!(arg.kind, hir::TyKind::Ptr(_)))
            && let signature = tcx.fn_sig(def).instantiate_identity().skip_binder()
            && signature.inputs().iter().all(|t| raw_byte(tcx, *t))
            && signature.output() == tcx.types.usize
            && let parent = tcx.parent(def)
            && tcx.def_kind(parent) == DefKind::Mod
        {
            readers.entry(parent).or_insert_with(Vec::new);
            if signature.inputs().len() == 3 && signature.safety().is_unsafe() {
                tails.entry(parent).or_insert_with(Vec::new).push(def);
            }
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
        if group(tcx, parent, &functions).is_none()
            && let Some([helper]) = tails.get(&parent).map(Vec::as_slice)
        {
            tail::inspect(tcx, parent, &functions, *helper);
        }
    }
}

fn local<'tcx>(ck: &TypeckResults<'tcx>, e: Expr<'tcx>) -> Option<HirId> {
    let ExprKind::Path(ref path) = e.kind else {
        return None;
    };
    let Res::Local(id) = ck.qpath_res(path, e.hir_id) else {
        return None;
    };
    Some(id)
}

fn inherent<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: Expr<'tcx>) -> Option<&'static str> {
    let id = ck.type_dependent_def_id(e.hir_id)?;
    if !matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false })))
        || id.krate != tcx.get_diagnostic_item(sym::From)?.krate
    {
        return None;
    }
    match tcx.item_name(id).as_str() {
        "len" => Some("len"),
        "as_ptr" => Some("as_ptr"),
        "add" => Some("add"),
        "sub" => Some("sub"),
        "offset" => Some("offset"),
        "read_unaligned" => Some("read_unaligned"),
        _ => None,
    }
}

// An unmodified wide scan can delegate the last few bytes to a
// private scalar function. Only the latter takes positions. Require
// a single base/end pair obtained from the same immutable slice, at
// every use of the helper. In particular a pointer which is passed by
// mutable reference or updated with a second origin is ineligible.
mod tail {
    use super::*;

    fn binding<'a>(s: &'a hir::Stmt<'a>, mode: hir::BindingMode) -> Option<(HirId, Expr<'a>)> {
        let hir::StmtKind::Let(l) = s.kind else {
            return None;
        };
        let hir::PatKind::Binding(m, id, _, None) = l.pat.kind else {
            return None;
        };
        (m == mode && l.els.is_none() && l.ty.is_none() && !s.span.from_expansion()).then_some((id, l.init?))
    }

    fn declaration<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<&'tcx hir::Item<'tcx>> {
        let hir::Node::Item(i) = tcx.hir_node_by_def_id(id.as_local()?) else {
            return None;
        };
        Some(i)
    }

    fn checked(tcx: TyCtxt<'_>, s: &hir::Stmt<'_>) -> Option<()> {
        let (hir::StmtKind::Semi(e) | hir::StmtKind::Expr(e)) = s.kind else {
            return None;
        };
        let x = e.span.ctxt().outer_expn_data();
        (tcx.is_diagnostic_item(sym::debug_assert_macro, x.macro_def_id?) && !x.call_site.from_expansion())
            .then_some(())
    }

    fn callee<'tcx>(ck: &TypeckResults<'tcx>, f: Expr<'tcx>) -> Option<DefId> {
        let ExprKind::Path(hir::QPath::Resolved(_, p)) = f.kind else {
            return None;
        };
        let Res::Def(DefKind::Fn, id) = p.res else {
            return None;
        };
        (ck.expr_adjustments(f).is_empty() && !f.span.from_expansion()).then_some(id)
    }

    // A resolved local shim is allowed only for the exact operation
    // and binding order of the inherent raw pointer add method.
    fn addition<'tcx>(tcx: TyCtxt<'tcx>, ck: &'tcx TypeckResults<'tcx>, cursor: HirId, rhs: Expr<'tcx>) -> Option<()> {
        if rhs.span.from_expansion() || !ck.expr_adjustments(rhs).is_empty() {
            return None;
        }
        if let ExprKind::MethodCall(_, p, [n], _) = rhs.kind {
            return (local(ck, p)? == cursor && inherent(tcx, ck, rhs)? == "add" && ck.expr_ty(n) == tcx.types.usize)
                .then_some(());
        }
        let ExprKind::Call(f, [p, n]) = rhs.kind else {
            return None;
        };
        if local(ck, p)? != cursor || ck.expr_ty(n) != tcx.types.usize {
            return None;
        }
        let id = callee(ck, f)?;
        let shim = Function::read(tcx, declaration(tcx, id)?)?;
        let [(_, base, _)] = shim.raw.as_slice() else {
            return None;
        };
        let [_, count] = shim.body.params else {
            return None;
        };
        let hir::PatKind::Binding(_, amount, _, None) = count.pat.kind else {
            return None;
        };
        let ExprKind::Block(block, None) = shim.body.value.kind else {
            return None;
        };
        let call = block.expr?;
        let ExprKind::MethodCall(_, a, [b], _) = call.kind else {
            return None;
        };
        let ck = tcx.typeck(id.as_local()?);
        (block.stmts.is_empty()
            && !call.span.from_expansion()
            && local(ck, a)? == *base
            && local(ck, b)? == amount
            && inherent(tcx, ck, call)? == "add")
            .then_some(())
    }

    struct Caller<'tcx> {
        tcx: TyCtxt<'tcx>,
        ck: &'tcx TypeckResults<'tcx>,
        helper: DefId,
        input: Span,
        input_name: rustc_span::Symbol,
        outer: HirId,
        caller: Span,
        origin: [HirId; 3],
        facts: Evidence,
        failed: bool,
    }

    impl<'tcx> Caller<'tcx> {
        fn read(tcx: TyCtxt<'tcx>, helper: DefId, item: &'tcx hir::Item<'tcx>) -> Option<Self> {
            let f = Function::read(tcx, item)?;
            let (data, input) = f.input?;
            let input_name = f.body.params.iter().find_map(|param| {
                if let hir::PatKind::Binding(_, id, name, None) = param.pat.kind
                    && id == data
                {
                    Some(name.name)
                } else {
                    None
                }
            })?;
            let ck = tcx.typeck(item.owner_id.def_id);
            let ExprKind::Block(block, None) = f.body.value.kind else {
                return None;
            };
            let mut stmts = block.stmts.iter().skip_while(|s| matches!(s.kind, hir::StmtKind::Item(_)));
            let (start, base) = binding(stmts.next()?, hir::BindingMode::NONE)?;
            let (end, limit) = binding(stmts.next()?, hir::BindingMode::NONE)?;
            let (cursor, init) = binding(stmts.next()?, hir::BindingMode::MUT)?;
            let ExprKind::MethodCall(_, xs, [], _) = base.kind else {
                return None;
            };
            let ExprKind::MethodCall(_, suffix, [], _) = limit.kind else {
                return None;
            };
            let ExprKind::Index(ys, range, _) = suffix.kind else {
                return None;
            };
            let ExprKind::Struct(_, [from], hir::StructTailExpr::None) = range.kind else {
                return None;
            };
            let ExprKind::MethodCall(_, zs, [], _) = from.expr.kind else {
                return None;
            };
            let ty::Adt(kind, _) = *ck.expr_ty(range).kind() else {
                return None;
            };
            if local(ck, xs)? != data
                || local(ck, ys)? != data
                || local(ck, zs)? != data
                || local(ck, init)? != start
                || kind.did() != tcx.lang_items().range_from_struct()?
                || inherent(tcx, ck, base)? != "as_ptr"
                || inherent(tcx, ck, limit)? != "as_ptr"
                || inherent(tcx, ck, from.expr)? != "len"
                || ![base, limit, init]
                    .iter()
                    .all(|e| raw_byte(tcx, ck.expr_ty(e)) && ck.expr_adjustments(e).is_empty())
            {
                return None;
            }
            Some(Self {
                tcx,
                ck,
                helper,
                input,
                input_name,
                outer: block.hir_id,
                caller: f.ident,
                origin: [start, end, cursor],
                facts: Evidence::default(),
                failed: false,
            })
        }

        fn observe(&mut self, e: Expr<'tcx>) -> Option<()> {
            if let ExprKind::Call(f, args) = e.kind
                && callee(self.ck, f) == Some(self.helper)
            {
                if args.len() != 3 {
                    return None;
                }
                for (arg, id) in args.iter().zip(self.origin) {
                    if local(self.ck, arg)? != id || !self.ck.expr_adjustments(arg).is_empty() {
                        return None;
                    }
                }
                self.facts.calls.insert((self.helper, f.hir_id));
                self.facts
                    .edits
                    .push(("site", vec![e.span, self.caller, self.input, args[0].span, args[1].span, args[2].span]));
            }
            if matches!(e.kind, ExprKind::Closure(_) | ExprKind::InlineAsm(_)) {
                return None;
            }
            let cursor = self.origin[2];
            if local(self.ck, e) != Some(cursor) {
                return Some(());
            }
            // Admit only value reads or a checked assignment. This
            // excludes let ref mut, implicit autoref, raw address-of,
            // destructuring assignments, and pattern or closure uses.
            if !self.ck.expr_adjustments(e).is_empty() {
                return None;
            }
            let (_, hir::Node::Expr(parent)) = self.tcx.hir_parent_iter(e.hir_id).next()? else {
                return None;
            };
            match parent.kind {
                ExprKind::Assign(lhs, rhs, _) if lhs.hir_id == e.hir_id && !parent.span.from_expansion() => {
                    addition(self.tcx, self.ck, cursor, rhs)
                }
                ExprKind::MethodCall(..)
                | ExprKind::Call(..)
                | ExprKind::Cast(..)
                | ExprKind::Binary(..)
                | ExprKind::Unary(..) => Some(()),
                _ => None,
            }
        }
    }

    impl<'tcx> Visitor<'tcx> for Caller<'tcx> {
        // We introduce a fresh use of the input at each tail call.
        // A block-local constant or import can hide it even when
        // there are no other pattern bindings of the same name.
        fn visit_stmt(&mut self, s: &'tcx hir::Stmt<'tcx>) {
            if let hir::StmtKind::Item(id) = s.kind
                && self.tcx.hir_parent_iter(s.hir_id).next().map(|(id, _)| id) != Some(self.outer)
                && !matches!(self.tcx.hir_item(id).kind, hir::ItemKind::Fn { ident, .. } if ident.name != self.input_name)
            {
                self.failed = true;
            }
            intravisit::walk_stmt(self, s)
        }
        fn visit_expr(&mut self, e: Expr<'tcx>) {
            if self.observe(e).is_none() {
                self.failed = true;
            }
            intravisit::walk_expr(self, e)
        }
        fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
            if let hir::PatKind::Binding(_, _, name, _) = p.kind
                && name.span != self.input
                && name.name == self.input_name
            {
                self.failed = true;
            }
            intravisit::walk_pat(self, p)
        }
    }

    struct Loop<'tcx> {
        tcx: TyCtxt<'tcx>,
        ck: &'tcx TypeckResults<'tcx>,
        difference: DefId,
        cursor: HirId,
        uses: usize,
        offsets: usize,
    }
    impl<'tcx> Visitor<'tcx> for Loop<'tcx> {
        fn visit_expr(&mut self, e: Expr<'tcx>) {
            match e.kind {
                ExprKind::Call(f, _) if callee(self.ck, f) == Some(self.difference) => self.uses += 1,
                ExprKind::MethodCall(_, p, [_], _)
                    if local(self.ck, p) == Some(self.cursor) && inherent(self.tcx, self.ck, e) == Some("offset") =>
                {
                    self.offsets += 1
                }
                _ => (),
            }
            intravisit::walk_expr(self, e)
        }
    }

    // Also check the two safety assertions and both uses of the
    // identical local pointer-difference function. The exact bodies
    // (including the predicate and the stride) are checked on source.
    pub(super) fn inspect(tcx: TyCtxt<'_>, parent: DefId, items: &[hir::ItemId], helper: DefId) -> Option<()> {
        let f = Function::read(tcx, declaration(tcx, helper)?)?;
        let [_, _, (_, cursor, _)] = f.raw.as_slice() else {
            return None;
        };
        let ExprKind::Block(block, None) = f.body.value.kind else {
            return None;
        };
        let [a, b, _] = block.stmts else {
            return None;
        };
        checked(tcx, a)?;
        checked(tcx, b)?;
        let ExprKind::Call(last, [_, _]) = block.expr?.kind else {
            return None;
        };
        let ck = tcx.typeck(helper.as_local()?);
        let difference = callee(ck, last)?;
        if tcx.parent(difference) != parent {
            return None;
        }
        let sub = Function::read(tcx, declaration(tcx, difference)?)?;
        let ExprKind::Block(distance, None) = sub.body.value.kind else {
            return None;
        };
        let [assertion] = distance.stmts else {
            return None;
        };
        checked(tcx, assertion)?;
        let mut body = Loop { tcx, ck, difference, cursor: *cursor, uses: 0, offsets: 0 };
        body.visit_body(f.body);
        if body.uses != 2 || body.offsets != 1 || sub.raw.len() != 2 || sub.body.params.len() != 2 {
            return None;
        }
        let mut evidence = vec![("helper", vec![f.ident, sub.ident])];
        let helpers = HashMap::from([(helper, f)]);
        let mut uses = Uses { tcx, helpers: &helpers, allowed: HashSet::new(), invalid: false };
        for id in items {
            let def = id.owner_id.to_def_id();
            let Some(mut caller) = Caller::read(tcx, helper, tcx.hir_item(*id)) else {
                continue;
            };
            caller.visit_body(tcx.hir_body_owned_by(def.as_local()?));
            if !caller.failed {
                evidence.extend(caller.facts.edits);
                uses.allowed.extend(caller.facts.calls);
            }
        }
        if uses.allowed.is_empty() {
            return None;
        }
        tcx.hir_walk_toplevel_module(&mut uses);
        if uses.invalid || !uses.allowed.is_empty() {
            return None;
        }
        emit(tcx, parent, "byte_tail", evidence)
    }
}
