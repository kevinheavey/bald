//! Iterators inside a `Result`, an `Option` or a tuple, as `fn commands(..) -> Result<impl Iterator>` gives.
//!
//! Blood has no value for them. The function is written out where its result is looked at, and what it
//! returns early goes to the place for a failure there: the `return` of a `?`, the block of a `let else`.
use crate::exprs::{Clo, Cx, Env, Target, Var, is_literal, is_name};
use crate::iters::Pipe;
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::MatchSource;
use rustc_middle::thir::{BlockId, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use std::rc::Rc;

/// Writes what happens to an error, or to `None`, and a jump.
pub type Fail<'tcx> = Rc<dyn for<'c, 'a> Fn(&'c mut Cx<'a, 'tcx>, Option<String>) -> R<()> + 'tcx>;

pub enum Part<'tcx> {
    Pipe(Pipe<'tcx>),
    /// An `Option` of an iterator, as one that gives nothing for `None`.
    Perhaps(Pipe<'tcx>),
    Text(String, Ty<'tcx>),
    Tuple(Vec<Part<'tcx>>),
}

/// The function that the text belongs to.
#[derive(Clone)]
pub struct Frame<'tcx> {
    pub thir: Rc<Thir<'tcx>>,
    pub args: GenericArgsRef<'tcx>,
    pub vars: Env<'tcx>,
    pub returns: Option<u32>,
    pub in_closure: bool,
    pub output: Option<Ty<'tcx>>,
    pub never: String,
}

const HERE: &str = "an iterator inside a value here";

impl<'tcx> Tr<'tcx> {
    /// Whether this is a `Result`, `Option` or tuple with an iterator in it that is no Blood value.
    pub fn holds_pipe(&self, t: Ty<'tcx>) -> bool {
        let is = |t: Ty<'tcx>| !t.is_ref() && self.is_iterator(t) && !self.stored_iterator(t) || self.holds_pipe(t);
        match t.kind() {
            ty::Tuple(ts) => ts.iter().any(is),
            ty::Adt(_, args) if self.adt_is(t, "Option") || self.adt_is(t, "Result") => is(args.type_at(0)),
            _ => false,
        }
    }
}

/// The other variant's value, and whether this is the one with the iterator.
fn variant(thir: &Thir<'_>, e: ExprId) -> Option<(bool, Option<ExprId>)> {
    let ExprKind::Adt(adt) = &thir[e].kind else { return None };
    let good = match adt.adt_def.variant(adt.variant_index).name.as_str() {
        "Ok" | "Some" => true,
        "Err" | "None" => false,
        _ => return None,
    };
    Some((good, adt.fields.first().map(|f| f.expr)))
}

fn error_type(t: Ty<'_>) -> Option<Ty<'_>> {
    match t.kind() {
        ty::Adt(_, args) => args.types().nth(1),
        _ => None,
    }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// What `swap` needs to come back to the function that is written now.
    pub fn frame(&self) -> Frame<'tcx> {
        Frame {
            thir: self.thir.clone(),
            args: self.args,
            vars: self.vars.clone(),
            returns: self.returns,
            in_closure: self.in_closure,
            output: self.output,
            never: self.never.clone(),
        }
    }

    pub fn swap(&mut self, frame: Frame<'tcx>) -> Frame<'tcx> {
        Frame {
            thir: std::mem::replace(&mut self.thir, frame.thir),
            args: std::mem::replace(&mut self.args, frame.args),
            vars: std::mem::replace(&mut self.vars, frame.vars),
            returns: std::mem::replace(&mut self.returns, frame.returns),
            in_closure: std::mem::replace(&mut self.in_closure, frame.in_closure),
            output: std::mem::replace(&mut self.output, frame.output),
            never: std::mem::replace(&mut self.never, frame.never),
        }
    }

    /// `f`, for the function that is written now, wherever it is called.
    fn failure(&self, f: impl for<'c, 'b> Fn(&'c mut Cx<'b, 'tcx>, Option<String>) -> R<()> + 'tcx) -> Fail<'tcx> {
        let (thir, args, vars) = (self.thir.clone(), self.args, self.vars.clone());
        let (returns, in_closure, output) = (self.returns, self.in_closure, self.output);
        Rc::new(move |cx, error| {
            // A panic stands for the value that is missing where the error is found.
            let never = cx.never.clone();
            let frame = Frame { thir: thir.clone(), args, vars: vars.clone(), returns, in_closure, output, never };
            let before = cx.swap(frame);
            let done = f(cx, error);
            cx.swap(before);
            done
        })
    }

    /// `return` in a function that is written out for its iterator.
    pub fn fails(&mut self, value: Option<&str>, span: Span) -> R<bool> {
        let Some(returns) = self.returns else { return Ok(false) };
        let Some(fail) = self.failures.iter().rfind(|f| f.0 == returns).map(|f| f.1.clone()) else {
            return Ok(false);
        };
        let value = value.unwrap_or("");
        let error = match value.strip_prefix(".Err(").and_then(|v| v.strip_suffix(')')) {
            Some(error) => Some(error.to_owned()),
            None if value == ".None" => None,
            None => return no(span, "an early `return` of an iterator"),
        };
        fail(self, error)?;
        Ok(true)
    }

    /// Rust makes an error that nobody looks at too.
    fn error_unused(&mut self, error: Option<String>) {
        if let Some(error) = error.filter(|e| !is_name(e.trim_start_matches("move ")) && !is_literal(e)) {
            self.push(format!("let _ = {error}"));
        }
    }

    /// The value of a `return` of such a type.
    pub fn returned_failure(&mut self, e: ExprId, span: Span) -> R<Option<String>> {
        if !self.tr.holds_pipe(self.et(e)) {
            return Ok(None);
        }
        match variant(&self.thir, self.peel(e)) {
            Some((false, Some(error))) => Ok(Some(format!(".Err({})", unsuffixed(&self.val(error)?)))),
            Some((false, None)) => Ok(Some(".None".into())),
            _ => no(span, "an early `return` of an iterator"),
        }
    }

    /// What is in the `Ok` or `Some` of `e`; `fail` writes what happens otherwise.
    fn carried(&mut self, e: ExprId, fail: &Fail<'tcx>) -> R<Part<'tcx>> {
        let (span, t, e) = (self.span(e), self.et(e), self.peel(e));
        if self.drops {
            return no(span, "an iterator inside a value, beside one that must be dropped");
        }
        let thir = self.thir.clone();
        if let Some((good, value)) = variant(&thir, e) {
            return if good { self.part(value.unwrap()) } else { no(span, HERE) };
        }
        match &thir[e].kind {
            ExprKind::Block { block } => {
                self.statements(&thir[*block].stmts, thir[*block].span)?;
                match thir[*block].expr {
                    Some(e) => self.carried(e, fail),
                    None => no(span, HERE),
                }
            }
            ExprKind::Call { fun, args, .. } => {
                let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return no(span, HERE) };
                let generic = generic.no_bound_vars().unwrap();
                let (found, found_args) = self.resolve(def, generic, span)?;
                if !found.is_local() {
                    return self.carried_call(def, generic, args, t, fail, span);
                }
                self.expand_call(found, found_args, args, span, |cx, body| cx.carried_body(body, t, fail))
            }
            _ => no(span, HERE),
        }
    }

    /// The body of a function or closure whose errors go to `fail`.
    fn carried_body(&mut self, body: ExprId, output: Ty<'tcx>, fail: &Fail<'tcx>) -> R<Part<'tcx>> {
        self.made += 1;
        let id = self.made;
        self.failures.push((id, fail.clone()));
        let returns = self.returns.replace(id);
        let in_closure = std::mem::replace(&mut self.in_closure, true);
        let output = self.output.replace(output);
        let done = self.carried(body, fail);
        (self.returns, self.in_closure, self.output) = (returns, in_closure, output);
        self.failures.pop();
        done
    }

    /// A method of `Result` or `Option` that leaves the iterator alone.
    fn carried_call(
        &mut self,
        def: rustc_hir::def_id::DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        t: Ty<'tcx>,
        fail: &Fail<'tcx>,
        span: Span,
    ) -> R<Part<'tcx>> {
        let name = self.std_name(def);
        let from = args.first().map(|&a| self.et(a));
        if !from.is_some_and(|t| self.tr.holds_pipe(t)) {
            return no(span, format!("`{name}` with an iterator inside a value"));
        }
        let (given, error) = (args[0], error_type(from.unwrap()));
        let next = fail.clone();
        match name.as_str() {
            "Result::ok" => {
                let fail = self.failure(move |cx, error| {
                    cx.error_unused(error);
                    next(cx, None)
                });
                self.carried(given, &fail)
            }
            // Its argument is made in any case, which nothing may show.
            "Option::ok_or" | "Context::context" if self.effects(args[1]) && !self.plain_text(args[1]) => {
                no(span, format!("`{name}` with a computed error, after an iterator inside a value"))
            }
            "Option::ok_or" | "Option::ok_or_else" | "Context::context" | "Context::with_context" => {
                let (lazy, other) = (name.ends_with("_else") || name.ends_with("with_context"), args[1]);
                let of = name.starts_with("Context::").then(|| generic.type_at(3));
                let fail = self.failure(move |cx, found| {
                    // The error exists before its context does.
                    let inner = match (found, error) {
                        (Some(found), Some(error)) => Some(cx.error_converted(&found, error, span)?),
                        _ => None,
                    };
                    let made = if lazy {
                        let clo = cx.closure_of(other)?;
                        cx.apply(&clo, Vec::new(), span)?
                    } else {
                        cx.val(other)?
                    };
                    let Some(of) = of else { return next(cx, Some(made)) };
                    let (text, cause) = cx.cause_of(&made, of, span)?;
                    next(
                        cx,
                        Some(match inner {
                            Some(inner) => format!("rs.Error.context({inner}, {text}, {cause})"),
                            None => format!("rs.Error.msg({text}, {cause})"),
                        }),
                    )
                });
                self.carried(given, &fail)
            }
            "Result::map_err" => {
                let other = args[1];
                let fail = self.failure(move |cx, found| {
                    let clo = cx.closure_of(other)?;
                    let error = error.unwrap();
                    let found = cx.hold(&found.unwrap(), error, "error", span)?;
                    let made = cx.apply(&clo, vec![(cx.passed(&found, error), error)], span)?;
                    next(cx, Some(made))
                });
                self.carried(given, &fail)
            }
            "Option::map" | "Result::map" => {
                let part = self.carried(given, fail)?;
                let clo = self.closure_of(args[1])?;
                self.apply_part(&clo, part, span, |cx, body| {
                    if crate::exprs::has_return(&cx.thir) {
                        return no(span, "an early `return` of an iterator");
                    }
                    cx.part(body)
                })
            }
            "Option::and_then" | "Result::and_then" => {
                let part = self.carried(given, fail)?;
                let clo = self.closure_of(args[1])?;
                self.apply_part(&clo, part, span, |cx, body| cx.carried_body(body, t, fail))
            }
            _ => no(span, format!("`{name}` with an iterator inside a value")),
        }
    }

    /// A text that is written out and made into an error.
    fn plain_text(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Literal { .. } => true,
            ExprKind::Call { args, .. } if args.len() == 1 => {
                self.lookup_call(e).is_some_and(|c| {
                    matches!(c.0.as_str(), "ToOwned::to_owned" | "ToString::to_string" | "From::from" | "Into::into")
                }) && self.plain_text(args[0])
            }
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.plain_text(*arg),
            _ => false,
        }
    }

    /// Run `f` on the body of a closure that takes `part`.
    fn apply_part<T>(
        &mut self,
        clo: &Clo<'tcx>,
        part: Part<'tcx>,
        span: Span,
        f: impl FnOnce(&mut Self, ExprId) -> R<T>,
    ) -> R<T> {
        if !matches!(clo, Clo::Inline { .. }) {
            return no(span, "a function value for an iterator inside a value");
        }
        self.apply_with(clo, Vec::new(), span, |cx, body| {
            let pat = cx.thir.params.iter().nth(1).and_then(|p| p.pat.clone());
            if let Some(pat) = pat {
                cx.bind_part(&pat, part)?;
            }
            f(cx, body)
        })
    }

    /// An iterator, a tuple with one, or a value beside it.
    pub fn part(&mut self, e: ExprId) -> R<Part<'tcx>> {
        let (span, t) = (self.span(e), self.et(e));
        if self.tr.is_iterator(t) && !self.tr.stored_iterator(t) {
            return self.pipeline(e).map(Part::Pipe);
        }
        if !self.tr.holds_pipe(t) {
            let text = self.val(e)?;
            let name = self.hold(&text, t, "part", span)?;
            return Ok(Part::Text(self.passed(&name, t), t));
        }
        if self.drops {
            return no(span, "an iterator inside a value, beside one that must be dropped");
        }
        if let Some(part) = self.unwrapped(e)? {
            return Ok(part);
        }
        let thir = self.thir.clone();
        match &thir[self.peel(e)].kind {
            ExprKind::Tuple { fields } => fields.iter().map(|&f| self.part(f)).collect::<R<_>>().map(Part::Tuple),
            ExprKind::If { cond, then, else_opt: Some(other), .. } => self.either(*cond, [*then, *other], span),
            ExprKind::Block { block } => {
                self.statements(&thir[*block].stmts, thir[*block].span)?;
                match thir[*block].expr {
                    Some(e) => self.part(e),
                    None => no(span, HERE),
                }
            }
            ExprKind::Call { fun, args, .. } if matches!(t.kind(), ty::Tuple(_)) => {
                let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return no(span, HERE) };
                let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
                if !def.is_local() {
                    return no(span, HERE);
                }
                self.expand_call(def, generic, args, span, |cx, body| match crate::exprs::has_return(&cx.thir) {
                    true => no(span, "an early `return` of an iterator"),
                    false => cx.part(body),
                })
            }
            _ => no(span, HERE),
        }
    }

    /// `e?`, `e.unwrap()` or `e.expect(..)` for such an `e`.
    pub fn unwrapped(&mut self, e: ExprId) -> R<Option<Part<'tcx>>> {
        let thir = self.thir.clone();
        let ExprKind::Match { scrutinee, match_source: MatchSource::TryDesugar(_), .. } = &thir[self.peel(e)].kind
        else {
            return self.expected(e);
        };
        let ExprKind::Call { args, .. } = &thir[self.peel(*scrutinee)].kind else { return Ok(None) };
        let (given, t, span) = (args[0], self.et(args[0]), self.span(e));
        if !self.tr.holds_pipe(t) {
            return Ok(None);
        }
        let fail = self.failure(move |cx, error| {
            let Some(error) = error else { return cx.return_(Some(".None".into()), span) };
            let (from, to) = (error_type(t).unwrap(), cx.output.and_then(error_type));
            let Some(to) = to else { return no(span, "`?` in this function") };
            let made = if from == to { error } else { cx.convert(&error, from, to, span)? };
            cx.return_(Some(format!(".Err({made})")), span)
        });
        self.carried(given, &fail).map(Some)
    }

    fn expected(&mut self, e: ExprId) -> R<Option<Part<'tcx>>> {
        let Some((name, args)) = self.lookup_call(e) else { return Ok(None) };
        let known = matches!(name.as_str(), "Option::unwrap" | "Option::expect" | "Result::unwrap" | "Result::expect");
        if !known || !self.tr.holds_pipe(self.et(args[0])) {
            return Ok(None);
        }
        let (given, span, error) = (args[0], self.span(e), error_type(self.et(args[0])));
        if args.len() > 1 && self.effects(args[1]) {
            return no(span, format!("`{name}` with a computed text, on an iterator inside a value"));
        }
        let fail = self.failure(move |cx, found| {
            let message = match args.get(1) {
                Some(&text) => cx.view(text)?,
                None if found.is_none() => "\"called `Option::unwrap()` on a `None` value\"".into(),
                None => "\"called `Result::unwrap()` on an `Err` value\"".into(),
            };
            let message = match (found, error) {
                (Some(found), Some(error)) => {
                    let found = cx.hold(&found, error, "error", span)?;
                    let text = cx.temp("message", "str", &message);
                    cx.push(format!("std.text.push(mut {text}, \": \")"));
                    cx.show_plain("debug", &found, error, &text, span)?;
                    text
                }
                _ => message,
            };
            let text = cx.panic(&message);
            cx.push(text);
            Ok(())
        });
        self.carried(given, &fail).map(Some)
    }

    pub fn bind_part(&mut self, pat: &Pat<'tcx>, part: Part<'tcx>) -> R<()> {
        let span = pat.span.source_callsite();
        match (&pat.kind, part) {
            (PatKind::Binding { var, subpattern: None, .. }, Part::Pipe(mut pipe)) => {
                self.keep_pipe(&mut pipe, self.is_mutable(var.0))?;
                self.vars.insert(var.0, Var::Pipe(pipe));
                Ok(())
            }
            (PatKind::Binding { var, subpattern: None, .. }, Part::Perhaps(pipe)) if self.used_once(var.0) => {
                self.vars.insert(var.0, Var::Perhaps(pipe));
                Ok(())
            }
            (PatKind::Leaf { subpatterns }, Part::Tuple(parts)) => {
                let mut parts: Vec<_> = parts.into_iter().map(Some).collect();
                for sub in subpatterns {
                    self.bind_part(&sub.pattern, parts[sub.field.as_usize()].take().unwrap())?;
                }
                Ok(())
            }
            (_, Part::Text(text, t)) => self.bind(pat, &text, t),
            (PatKind::Wild, Part::Pipe(mut pipe)) => self.found_now(&mut pipe, pat.span),
            (PatKind::Wild, _) => Ok(()),
            _ => no(span, "this pattern for an iterator inside a value"),
        }
    }

    /// `let (n, items) = f()`
    pub fn bind_carried(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        if !matches!(self.et(init).kind(), ty::Tuple(_)) || !self.tr.holds_pipe(self.et(init)) {
            return Ok(false);
        }
        let part = self.part(init)?;
        self.bind_part(pat, part)?;
        Ok(true)
    }

    /// `let Ok(items) = f() else { .. }`
    pub fn let_else_carried(&mut self, pat: &Pat<'tcx>, init: ExprId, other: BlockId) -> R<bool> {
        if !self.tr.holds_pipe(self.et(init)) {
            return Ok(false);
        }
        let PatKind::Variant { adt_def, variant_index, subpatterns, .. } = &pat.kind else {
            return no(pat.span, "this pattern for an iterator inside a value");
        };
        if !matches!(adt_def.variant(*variant_index).name.as_str(), "Ok" | "Some") {
            return no(pat.span, "this pattern for an iterator inside a value");
        }
        let fail = self.failure(move |cx, error| {
            cx.error_unused(error);
            cx.block(other, true).map(|_| ())
        });
        let part = self.carried(init, &fail)?;
        if let Some(sub) = subpatterns.first() {
            self.bind_part(&sub.pattern, part)?;
        }
        Ok(true)
    }

    /// Look at `e` in a loop of one turn, which `good` and `bad` leave with a value.
    fn looked_at(
        &mut self,
        e: ExprId,
        shown: Option<&str>,
        span: Span,
        good: impl FnOnce(&mut Self, Part<'tcx>) -> R<Option<String>>,
        bad: impl for<'c, 'b> Fn(&'c mut Cx<'b, 'tcx>, Option<String>) -> R<Option<String>> + 'tcx,
    ) -> R<String> {
        self.made += 1;
        let target = Target::Made(self.made);
        let vars = self.vars.clone();
        let done = self.enclosed("loop", vec![target], None, shown, |cx| {
            let leave = move |cx: &mut Cx<'_, 'tcx>, value: Option<String>| {
                let last = cx.out.last().and_then(|l| l.lines().last()).unwrap_or("");
                match ["return", "break", "continue"].iter().any(|k| last.starts_with(k)) {
                    true => Ok(()),
                    false => cx.leave(target, false, value, span),
                }
            };
            let fail = cx.failure(move |cx, error| {
                let value = bad(cx, error)?;
                leave(cx, value)
            });
            let part = cx.carried(e, &fail)?;
            let value = good(cx, part)?;
            leave(cx, value)
        });
        self.vars = vars;
        done
    }

    /// `if c { (Some(a), None) } else { (None, Some(b)) }`: which of the two gives anything is a
    /// variable, so both can be written where they are used.
    fn either(&mut self, cond: ExprId, sides: [ExprId; 2], span: Span) -> R<Part<'tcx>> {
        let thir = self.thir.clone();
        let fields = |cx: &Self, e: ExprId| {
            let mut e = cx.peel(e);
            while let ExprKind::Block { block } = &thir[e].kind
                && let (true, Some(last)) = (thir[*block].stmts.is_empty(), thir[*block].expr)
            {
                e = cx.peel(last);
            }
            let ExprKind::Tuple { fields } = &thir[e].kind else { return None };
            fields.iter().map(|&f| variant(&thir, cx.peel(f))).collect::<Option<Vec<_>>>()
        };
        let (Some(yes), Some(other)) = (fields(self, sides[0]), fields(self, sides[1])) else { return no(span, HERE) };
        let cond = self.val(cond)?;
        let chosen = self.temp("chosen", "bool", &cond);
        let mut parts = Vec::new();
        for (a, b) in yes.into_iter().zip(other) {
            let (inner, counts) = match (a, b) {
                ((true, Some(x)), (false, None)) => (x, "std.u64.MAX } else { 0"),
                ((false, None), (true, Some(x))) => (x, "0 } else { std.u64.MAX"),
                _ => return no(span, HERE),
            };
            if !self.tr.is_iterator(self.et(inner)) {
                return no(span, HERE);
            }
            let (lines, mut pipe) = self.buffer(|cx| cx.pipeline(inner))?;
            // Rust makes only one of them.
            let quiet = |l: &String| {
                let value = l.strip_prefix("let ").and_then(|l| l.split_once(" = ")).map(|l| l.1);
                value.is_some_and(|v| self.is_path(v) || is_literal(v))
            };
            if !lines.iter().all(quiet) {
                return no(span, "a choice between iterators that take steps to make");
            }
            self.out.extend(lines);
            let left = self.temp("left", "u64", &format!("if {chosen} {{ {counts} }}"));
            pipe.stages.push(crate::iters::Stage::Take(left));
            parts.push(Part::Perhaps(pipe));
        }
        Ok(Part::Tuple(parts))
    }

    /// The iterator of `x.into_iter().flatten()` for such an `x`.
    pub fn perhaps_pipe(&self, e: ExprId) -> Option<Pipe<'tcx>> {
        let ExprKind::VarRef { id } = &self.thir[self.peel(self.flattened(e)?)].kind else { return None };
        match self.vars.get(&id.0) {
            Some(Var::Perhaps(pipe)) => Some(pipe.clone()),
            _ => None,
        }
    }

    /// The `x` of `x.into_iter().flatten()`.
    pub fn flattened(&self, e: ExprId) -> Option<ExprId> {
        let (outer, args) = self.lookup_call(e)?;
        let (inner, given) = self.lookup_call(*args.first()?)?;
        let of = *given.first()?;
        let holds =
            outer == "Iterator::flatten" && inner == "IntoIterator::into_iter" && self.tr.holds_pipe(self.et(of));
        holds.then_some(of)
    }

    /// Run `turns` on the iterator in `e`, if it is there.
    pub fn each_carried(&mut self, e: ExprId, span: Span, turns: impl FnOnce(&mut Self, Pipe<'tcx>) -> R<()>) -> R<()> {
        let good = |cx: &mut Self, part| match part {
            Part::Pipe(pipe) => turns(cx, pipe).map(|()| None),
            _ => no(span, HERE),
        };
        let text = self.looked_at(e, None, span, good, |cx, error| {
            cx.error_unused(error);
            Ok(None)
        })?;
        self.push(text);
        Ok(())
    }

    /// `if let` and `match` with an arm for each of the two variants.
    pub fn choose_carried(
        &mut self,
        e: ExprId,
        arms: &[(Option<&Pat<'tcx>>, Option<ExprId>)],
        whole: Ty<'tcx>,
        discard: bool,
        span: Span,
    ) -> R<Option<String>> {
        let of = self.et(e);
        let mut found = [None, None];
        for (pat, body) in arms {
            let (sides, sub) = match pat.map(|p| &p.kind) {
                None | Some(PatKind::Wild) => (vec![0, 1], None),
                Some(PatKind::Variant { adt_def, variant_index, subpatterns, .. }) => {
                    let name = adt_def.variant(*variant_index).name;
                    (
                        vec![usize::from(matches!(name.as_str(), "Err" | "None"))],
                        subpatterns.first().map(|s| s.pattern.clone()),
                    )
                }
                _ => return no(span, "this pattern for an iterator inside a value"),
            };
            for side in sides {
                found[side].get_or_insert((sub.clone(), *body));
            }
        }
        let [Some((good, yes)), Some((bad, other))] = found else { return no(span, HERE) };
        let value = !discard && !whole.is_unit() && !whole.is_never();
        let shown = if value { Some(self.tr.ty(whole, span)?) } else { None };
        let run = move |cx: &mut Cx<'_, 'tcx>, body: Option<ExprId>| match body {
            Some(body) if value => cx.val(body).map(Some),
            Some(body) => cx.discard(body).map(|()| None),
            None => Ok(None),
        };
        let text = self.looked_at(
            e,
            shown.as_deref(),
            span,
            |cx, part| {
                if let Some(pat) = &good {
                    cx.bind_part(pat, part)?;
                }
                run(cx, yes)
            },
            move |cx, error| {
                match (&bad, error, error_type(of)) {
                    (Some(pat), Some(error), Some(t)) => {
                        let error = cx.hold(&error, t, "error", span)?;
                        cx.bind(pat, &cx.passed(&error, t), t)?;
                    }
                    (_, error, _) => cx.error_unused(error),
                }
                run(cx, other)
            },
        )?;
        let Some(shown) = shown else {
            self.push(text);
            return Ok(if discard { None } else { Some("()".into()) });
        };
        let name = self.temp("chosen", &shown, &text);
        Ok(Some(self.passed(&name, whole)))
    }

    /// A method that gives something else than the iterator.
    pub fn ask_carried(&mut self, e: ExprId, args: &[ExprId], span: Span) -> R<Option<String>> {
        let Some(&first) = args.first() else { return Ok(None) };
        let given = match &self.thir[self.peel(first)].kind {
            ExprKind::Borrow { arg, .. } => *arg,
            _ => first,
        };
        let t = self.et(e);
        if !self.tr.holds_pipe(self.et(given)) || self.tr.holds_pipe(t) {
            return Ok(None);
        }
        let Some((name, _)) = self.lookup_call(e) else { return Ok(None) };
        let method = name.split_once("::").map_or("", |n| n.1);
        let closed = |cx: &mut Self, part, t| {
            let clo = cx.closure_of(args[1])?;
            cx.apply_part(&clo, part, span, |cx, body| {
                let returns = crate::exprs::has_return(&cx.thir);
                cx.expanded(body, returns, t, span)
            })
        };
        let shown = self.tr.ty(t, span)?;
        let (text, hint) = match method {
            "is_some" | "is_ok" | "is_none" | "is_err" => {
                let good = matches!(method, "is_some" | "is_ok");
                let of = |is: bool| Ok(Some(is.to_string()));
                (
                    self.looked_at(
                        given,
                        Some(&shown),
                        span,
                        |_, _| of(good),
                        move |cx, error| {
                            cx.error_unused(error);
                            of(!good)
                        },
                    )?,
                    "is",
                )
            }
            "is_some_and" | "is_ok_and" => {
                let good = |cx: &mut Self, part| closed(cx, part, t).map(Some);
                (
                    self.looked_at(given, Some(&shown), span, good, |cx, error| {
                        cx.error_unused(error);
                        Ok(Some("false".into()))
                    })?,
                    "holds",
                )
            }
            "map" => {
                let of = crate::models::generic_first(t);
                let (good, option) = (if self.tr.adt_is(t, "Option") { "Some" } else { "Ok" }, error_type(t).is_none());
                let yes = |cx: &mut Self, part| Ok(Some(format!(".{good}({})", unsuffixed(&closed(cx, part, of)?))));
                let bad = move |_: &mut Cx<'_, 'tcx>, error: Option<String>| {
                    Ok(Some(if option { ".None".into() } else { format!(".Err({})", error.unwrap()) }))
                };
                (self.looked_at(given, Some(&shown), span, yes, bad)?, "mapped")
            }
            _ => return no(span, format!("`{name}` on an iterator inside a value")),
        };
        let name = self.temp(hint, &shown, &text);
        Ok(Some(self.passed(&name, t)))
    }
}
