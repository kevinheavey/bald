//! Work on a thread of its own that is waited for right away, for its deep stack.
//!
//! Blood's threads capture nothing, and what goes in and comes out holds no views. So the function
//! for the work gets copies of what the closure looks at: nothing can change that before the join.
use crate::exprs::{Clo, Cx, Var, braces, thir_of};
use crate::tr::{FnOut, R, Tr, no};
use rustc_hir::HirId;
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind, PatKind, StmtKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty, UpvarCapture};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::HashMap;
use std::rc::Rc;

/// What Linux takes for the least stack, which Blood refuses to go below.
const LEAST: u128 = 16384;

impl<'tcx> Tr<'tcx> {
    /// Whether a function that takes a closure runs a thread, for which the closure must be known.
    pub fn runs_thread(&self, def: DefId, inputs: &[Ty<'tcx>]) -> bool {
        let Some(id) = def.as_local() else { return false };
        if !inputs.iter().any(|t| matches!(t.kind(), ty::Closure(..) | ty::FnDef(..))) {
            return false;
        }
        if self.shares_work(def) {
            return true;
        }
        // A method that a trait only declares has no body.
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
        let thir = thir.borrow();
        thir.exprs.iter().any(|e| {
            let ExprKind::Call { fun, .. } = &e.kind else { return false };
            let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return false };
            matches!(self.path(*def).as_str(), "std::thread::scope" | "std::thread::Builder::spawn")
        })
    }

    /// Whether Blood lets a value of this type cross to another thread, and Rust sees only a value in it.
    pub fn crosses(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> bool {
        if seen.contains(&t) {
            return true;
        }
        seen.push(t);
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => true,
            ty::Tuple(ts) => ts.iter().all(|t| self.crosses(t, seen)),
            ty::Array(t, _) | ty::Slice(t) => self.crosses(*t, seen),
            ty::Adt(def, args) if def.did().is_local() => {
                def.destructor(self.tcx).is_none()
                    && def.all_fields().all(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        self.owned_text(*def, f) || self.owned_list(*def, f) || self.crosses(field, seen)
                    })
            }
            ty::Adt(_, args) => {
                ["Vec", "String", "Option", "Result"].iter().any(|n| self.adt_is(t, n))
                    && args.types().all(|t| self.adt_is(t, "Global") || self.crosses(t, seen))
            }
            _ => false,
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn thread_call(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if let Some(text) = self.scoped_call(name, args, span)? {
            return Ok(Some(text));
        }
        match name {
            "scoped::scope" => match self.scope_call(args[0], span)? {
                Some(text) => Ok(Some(text)),
                None => self.threads_scope(args[0], span).map(Some),
            },
            "Result::unwrap" | "Result::expect" => {
                let Some((join, joined)) = self.lookup_call(args[0]) else { return Ok(None) };
                if join != "JoinHandle::join" {
                    return Ok(None);
                }
                // The handle is made and used up here, so nothing runs beside the thread.
                let Some((ask, spawned)) = self.lookup_call(joined[0]) else { return Ok(None) };
                if !matches!(ask.as_str(), "Result::unwrap" | "Result::expect") {
                    return Ok(None);
                }
                let Some((spawn, parts)) = self.lookup_call(spawned[0]) else { return Ok(None) };
                if spawn != "Builder::spawn" {
                    return Ok(None);
                }
                let (started, output) = self.started(parts[0], parts[1], span)?;
                let shown = format!("Result<{}, rs.IoError>", self.tr.ty(output, span)?);
                let done = self.temp("done", &shown, &started);
                let failed = error_of(self.et(spawned[0])).unwrap();
                let asked = if ask.ends_with("expect") {
                    self.view(spawned[1])?
                } else {
                    "\"called `Result::unwrap()` on an `Err` value\"".to_owned()
                };
                let result = self.tr.ty(output, span)?;
                let (lines, value) = self.buffer(|cx| {
                    let message = cx.temp("message", "str", &asked);
                    cx.push(format!("std.text.push(mut {message}, \": \")"));
                    cx.show_plain("debug", "e", failed, &message, span)?;
                    Ok(format!("rs.panic<{result}>({message})"))
                })?;
                let failure = lines.into_iter().chain([value]).collect::<Vec<_>>();
                Ok(Some(format!("match move {done} {{\n.Ok(v) => move v\n.Err(e) => {}\n}}", braces(&failure))))
            }
            _ => Ok(None),
        }
    }

    /// `thread::scope(|s| { let h = builder.spawn_scoped(s, work)?; Ok(h.join().unwrap_or_else(|p| resume_unwind(p))) })`
    fn scope_call(&mut self, closure: ExprId, span: Span) -> R<Option<String>> {
        let Clo::Inline { def, args, env } = self.closure_of(closure)? else { return Ok(None) };
        let (thir, body) = thir_of(self.tr, def)?;
        self.inside(thir, args, (*env).clone(), |cx| {
            let thir = cx.thir.clone();
            let ExprKind::Block { block } = thir[cx.peel(body)].kind else { return Ok(None) };
            let block = &thir[block];
            let ([stmt], Some(tail)) = (&*block.stmts, block.expr) else { return Ok(None) };
            let StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &thir[*stmt].kind else {
                return Ok(None);
            };
            let PatKind::Binding { var: handle, subpattern: None, .. } = &pattern.kind else {
                return Ok(None);
            };
            let ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } =
                &thir[cx.peel(*init)].kind
            else {
                return Ok(None);
            };
            let ExprKind::Call { args: asked, .. } = &thir[cx.peel(*scrutinee)].kind else { return Ok(None) };
            let spawned = asked[0];
            let Some(("Builder::spawn_scoped", parts)) =
                cx.lookup_call(spawned).as_ref().map(|c| (c.0.as_str(), c.1.clone()))
            else {
                return Ok(None);
            };
            if !cx.waits(tail, handle.0) || error_of(cx.et(spawned)) != error_of(cx.et(tail)) {
                return Ok(None);
            }
            Ok(Some(cx.started(parts[0], parts[2], span)?.0))
        })
    }

    /// Whether this is `Ok(handle.join().unwrap_or_else(|panic| resume_unwind(panic)))`.
    fn waits(&self, e: ExprId, handle: HirId) -> bool {
        let given = match &self.thir[self.peel(e)].kind {
            ExprKind::Call { args, .. } if self.lookup_call(e).is_some_and(|c| c.0 == "Result::Ok") => args[0],
            ExprKind::Adt(adt) if adt.variant_index.as_u32() == 0 && self.tr.adt_is(self.et(e), "Result") => {
                adt.fields[0].expr
            }
            _ => return false,
        };
        let Some((name, args)) = self.lookup_call(given) else { return false };
        let Some((join, of)) = args.first().and_then(|&a| self.lookup_call(a)) else { return false };
        let named = |e: ExprId, id| matches!(&self.thir[self.peel(e)].kind, ExprKind::VarRef { id: of } if of.0 == id);
        name == "Result::unwrap_or_else"
            && join == "ScopedJoinHandle::join"
            && named(of[0], handle)
            && self.resumes(args[1])
    }

    /// Whether this is `|panic| resume_unwind(panic)`, or that function itself.
    pub fn resumes(&self, e: ExprId) -> bool {
        let is =
            |t: Ty<'tcx>| matches!(t.kind(), ty::FnDef(def, _) if self.tr.path(*def) == "std::panic::resume_unwind");
        let ExprKind::Closure(clo) = &self.thir[self.peel(e)].kind else { return is(self.et(e)) };
        let Ok((thir, body)) = self.tr.tcx.thir_body(clo.closure_id) else { return false };
        let thir = thir.borrow();
        let inner = |mut e: ExprId| loop {
            e = match &thir[e].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::NeverToAny { source } => *source,
                ExprKind::PointerCoercion { source, .. } if thir[*source].ty == thir[e].ty => *source,
                ExprKind::Block { block } if thir[*block].stmts.is_empty() && thir[*block].expr.is_some() => {
                    thir[*block].expr.unwrap()
                }
                _ => return e,
            }
        };
        let ExprKind::Call { fun, args, .. } = &thir[inner(body)].kind else { return false };
        let Some(Some(pat)) = thir.params.iter().nth(1).map(|p| p.pat.as_ref()) else { return false };
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else { return false };
        is(thir[*fun].ty) && matches!(&thir[inner(args[0])].kind, ExprKind::VarRef { id } if *id == *var)
    }

    /// The size that `Builder::new().stack_size(size)` asks for.
    fn stack_size(&mut self, builder: ExprId, span: Span) -> R<u128> {
        let refused = "a thread without a stack size that is known here, or with other options";
        let Some((name, args)) = self.lookup_call(builder) else { return no(span, refused) };
        if name != "Builder::stack_size" || !self.lookup_call(args[0]).is_some_and(|c| c.0 == "Builder::new") {
            return no(span, refused);
        }
        match self.known_size(args[1]) {
            Some(size) if (LEAST..1 << 40).contains(&size) => Ok(size),
            _ => no(span, refused),
        }
    }

    fn known_size(&mut self, e: ExprId) -> Option<u128> {
        match self.thir.clone()[self.peel(e)].kind {
            ExprKind::Binary { op, lhs, rhs } => {
                let (a, b) = (self.known_size(lhs)?, self.known_size(rhs)?);
                match op {
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Add => a.checked_add(b),
                    BinOp::Shl if b < 40 && a < 1 << 40 => Some(a << b),
                    _ => None,
                }
            }
            ExprKind::Literal { .. } | ExprKind::ConstParam { .. } | ExprKind::NamedConst { .. } => {
                let (lines, text) = self.buffer(|cx| cx.val(e)).ok()?;
                let digits: String = text.chars().take_while(char::is_ascii_digit).collect();
                digits.parse().ok().filter(|_| lines.is_empty())
            }
            _ => None,
        }
    }

    /// Runs `work` on a thread to its end: a `Result<T, io::Error>`, and `T`.
    fn started(&mut self, builder: ExprId, work: ExprId, span: Span) -> R<(String, Ty<'tcx>)> {
        let size = self.stack_size(builder, span)?;
        let clo = self.closure_of(work)?;
        let output = self.closure_sig(&clo, span)?.1;
        if !self.tr.crosses(output, &mut Vec::new()) {
            return no(span, format!("a thread that gives back `{output}`, which refers to something or is shared"));
        }
        let (def, args, env) = match clo {
            Clo::Inline { def, args, env } => (def, args, env),
            Clo::Item { def, args } if def.is_local() => {
                let made = self.item_function(def, args, output, "move given: ()", span)?;
                self.needs.insert("std.sys.Threads");
                return Ok((format!("rs.on_stack({size}, (), {made})"), output));
            }
            _ => return no(span, "a thread for a function of `std` or a parameter"),
        };
        let (mut texts, mut captures) = (Vec::new(), Vec::<(HirId, String, String)>::new());
        for capture in self.tr.tcx.closure_captures(def) {
            let root = capture.get_root_variable();
            let Some(Var::Text(text)) = env.get(&root).cloned() else {
                return no(span, "a thread that captures a function or an iterator");
            };
            if captures.iter().any(|c| c.0 == root)
                || !capture.place.projections.iter().all(|p| p.kind == rustc_middle::hir::place::ProjectionKind::Deref)
            {
                return no(span, "a thread that captures a part of a variable");
            }
            let saved = std::mem::replace(&mut self.args, args);
            let t = self.mono(capture.place.base_ty);
            self.args = saved;
            let given = match capture.info.capture_kind {
                UpvarCapture::ByRef(kind) if kind != ty::BorrowKind::Immutable => {
                    return no(span, "a thread that changes a variable of the function around it");
                }
                UpvarCapture::ByRef(_) => self.given_copy(&text, t, span),
                _ if t.is_ref() || self.tr.is_copy(t) => self.given_copy(&text, t, span),
                _ if self.tr.crosses(t, &mut Vec::new()) => Some((format!("move {text}"), self.tr.ty(t, span)?)),
                _ => None,
            };
            let Some((given, shown)) = given else {
                return no(span, format!("a thread that captures a `{t}`"));
            };
            texts.push(given);
            captures.push((root, capture.var_ident.to_string(), shown));
        }
        let made = self.work_function(def, args, output, &captures, span)?;
        self.calls.insert(made.clone());
        self.needs.insert("std.sys.Threads");
        let given = match &texts[..] {
            [] => "()".to_owned(),
            [text] => text.clone(),
            _ => format!("({})", texts.join(", ")),
        };
        Ok((format!("rs.on_stack({size}, {given}, {made})"), output))
    }

    /// A function with the parameters `given` that calls one that the program names.
    pub fn item_function(
        &mut self,
        def: DefId,
        args: GenericArgsRef<'tcx>,
        output: Ty<'tcx>,
        given: &str,
        span: Span,
    ) -> R<String> {
        let title = format!("{}_thread", self.tr.tcx.item_name(def));
        let made = self.tr.helper(format!("thread {def:?} {args:?} {given}"), title, |tr, name| {
            let (thir, _) = thir_of(tr, def.expect_local())?;
            let mut cx = Cx::new(tr, thir, args);
            let (mut lines, value) = cx.buffer(|cx| cx.apply(&Clo::Item { def, args }, Vec::new(), span))?;
            lines.push(value);
            cx.place_holders(&mut lines);
            lines.splice(0..0, std::mem::take(&mut cx.tops));
            let result = if output.is_unit() { String::new() } else { format!(" -> {}", cx.tr.ty(output, span)?) };
            let (calls, needs) = (std::mem::take(&mut cx.calls), std::mem::take(&mut cx.needs));
            let head = format!("@overflow(wrap)\npub fn {name}({given})");
            Ok(FnOut { name: name.to_owned(), head, result, body: braces(&lines), calls, needs })
        })?;
        self.calls.insert(made.clone());
        Ok(made)
    }

    /// An own copy of what a reference or a variable leads to, and its type.
    fn given_copy(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> Option<(String, String)> {
        let of = t.peel_refs();
        let shown = |cx: &mut Self, t| cx.tr.ty(t, span).ok();
        let plain = |t: Ty<'tcx>| {
            t.walk().filter_map(|part| part.as_type()).all(|t| match t.kind() {
                ty::Adt(def, _) => !def.did().is_local() || self.tr.is_copy(t),
                _ => true,
            })
        };
        if t.ref_mutability() == Some(ty::Mutability::Mut) || !plain(of) || !self.tr.crosses(of, &mut Vec::new()) {
            return None;
        }
        Some(match of.kind() {
            ty::Str => (format!("rs.own_text({text})"), "str".into()),
            ty::Slice(item) if self.tr.is_copy(*item) => {
                (format!("std.slice.to_vec({text})"), format!("Vec<{}>", shown(self, *item)?))
            }
            ty::Slice(_) => return None,
            _ if of.is_scalar() => (text.to_owned(), shown(self, of)?),
            _ => (self.copy_of(text), shown(self, of)?),
        })
    }

    /// The function that the thread runs. It is given the variables `captures`.
    fn work_function(
        &mut self,
        def: LocalDefId,
        args: GenericArgsRef<'tcx>,
        output: Ty<'tcx>,
        captures: &[(HirId, String, String)],
        span: Span,
    ) -> R<String> {
        let root = self.tr.tcx.typeck_root_def_id(def.to_def_id());
        let title = format!("{}_thread", self.tr.tcx.item_name(root));
        self.tr.helper(format!("thread {def:?} {args:?}"), title, |tr, name| {
            let (thir, _) = thir_of(tr, def)?;
            let mut cx = Cx::new(tr, thir, args);
            let mut env = HashMap::new();
            let mut names = Vec::new();
            for (var, hint, _) in captures {
                let name = cx.fresh(hint);
                env.insert(*var, Var::Text(name.clone()));
                names.push(name);
            }
            let clo = Clo::Inline { def, args, env: Rc::new(env) };
            let (mut lines, value) = cx.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
            if !output.is_unit() || value != "()" {
                lines.push(value);
            }
            cx.place_holders(&mut lines);
            lines.splice(0..0, std::mem::take(&mut cx.tops));
            let given = match (&names[..], captures) {
                ([], _) => format!("move {}: ()", cx.fresh("given")),
                ([name], [(.., t)]) => format!("move {name}: {t}"),
                _ => {
                    let given = cx.fresh("given");
                    lines.insert(0, format!("let ({}) = move {given}", names.join(", ")));
                    let types: Vec<_> = captures.iter().map(|c| c.2.as_str()).collect();
                    format!("move {given}: ({})", types.join(", "))
                }
            };
            let result = if output.is_unit() { String::new() } else { format!(" -> {}", cx.tr.ty(output, span)?) };
            let (calls, needs) = (std::mem::take(&mut cx.calls), std::mem::take(&mut cx.needs));
            let head = format!("@overflow(wrap)\npub fn {name}({given})");
            Ok(FnOut { name: name.to_owned(), head, result, body: braces(&lines), calls, needs })
        })
    }
}

/// The error type of a `Result`.
pub fn error_of(t: Ty<'_>) -> Option<Ty<'_>> {
    let ty::Adt(_, args) = t.kind() else { return None };
    args.types().nth(1)
}
