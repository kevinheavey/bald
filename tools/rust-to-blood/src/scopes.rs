//! `std::thread::scope` as Blood's `scope`, with a `fork` for each thread.
//!
//! What a thread runs becomes a function that gets what the closure captures. The order in which
//! threads run must not show: they read what they share, call no service, and may change something
//! shared only alone, or by operations that give the same in any order.
use crate::exprs::{Clo, Cx, Var, braces, thir_of};
use crate::iters::{Pipe, Src};
use crate::tr::{FnOut, R, Tr, no};
use rustc_hir::HirId;
use rustc_middle::hir::place::ProjectionKind;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{self, ExprId, ExprKind, PatKind, StmtKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef, Ty, UpvarCapture};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

const TASKS: &str = "std.tasks.Tasks";
const FILES: &str = "std.sys.Fs";

/// How a value that threads share can change.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Shares {
    Nothing,
    /// By atomics and locks, which Blood's threads can share too.
    Changes,
    Unknown,
}

/// The thread scope at hand.
#[derive(Clone, Default)]
pub struct Scope<'tcx> {
    /// Whether its threads may share something that changes.
    may_change: bool,
    /// Whether all that is done to files here is to read them at a given place.
    reads_at: bool,
    /// Tasks and lists of tasks that no `join` has used up: the name, and what a thread gives.
    live: HashMap<HirId, (String, Ty<'tcx>)>,
    /// The list for threads that nothing in the program joins, if one may start several times.
    list: Option<String>,
    /// The statements that join the others of them.
    ends: Vec<String>,
}

fn task(shown: &str) -> String {
    format!("std.tasks.Task<{shown}, std.tasks.NoError>")
}

/// `T` of a `ScopedJoinHandle<T>`.
fn handle_of<'tcx>(tr: &Tr<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(_, args) = t.kind() else { return None };
    if tr.adt_is(t, "ScopedJoinHandle") { args.types().next() } else { None }
}

/// `T` of a `Vec<ScopedJoinHandle<T>>`.
fn handles_of<'tcx>(tr: &Tr<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(_, args) = t.kind() else { return None };
    if tr.adt_is(t, "Vec") { handle_of(tr, args.type_at(0)) } else { None }
}

impl<'tcx> Tr<'tcx> {
    /// A thread that calls a service could show when it runs.
    pub fn check_quiet(&mut self) {
        for (span, thread) in std::mem::take(&mut self.quiet) {
            let mut seen = BTreeSet::from([thread.clone()]);
            loop {
                let known = seen.len();
                let more: Vec<_> =
                    self.fns.iter().filter(|f| seen.contains(&f.name)).flat_map(|f| f.calls.clone()).collect();
                seen.extend(more);
                if seen.len() == known {
                    break;
                }
            }
            let reached = self.fns.iter().filter(|f| seen.contains(&f.name));
            let still = |n: &str| n == TASKS || n == FILES && self.reads_at.contains(&thread);
            let loud = reached.flat_map(|f| &f.needs).find(|n| !still(n)).copied();
            if let Some(service) = loud {
                self.errors.push((span, format!("a thread that uses `{service}`, whose effects could show its order")));
                self.failed.insert(thread);
            }
        }
        self.fns.retain(|f| !self.failed.contains(&f.name));
        self.drop_failed();
    }

    /// If `known`, only types that threads are sure to be able to share are.
    fn shares(&self, t: Ty<'tcx>, known: bool, seen: &mut HashSet<Ty<'tcx>>) -> Shares {
        let mut most = Shares::Nothing;
        if !seen.insert(t) {
            return most;
        }
        let mut parts: Vec<Ty<'tcx>> = Vec::new();
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never | ty::FnDef(..) => {}
            ty::Ref(_, t, ty::Mutability::Not) | ty::Slice(t) | ty::Array(t, _) => parts.push(*t),
            ty::Ref(_, t, _) if !known => parts.push(*t),
            ty::Tuple(ts) => parts.extend(ts.iter()),
            ty::Closure(_, args) => parts.extend(args.as_closure().upvar_tys()),
            ty::Adt(def, args) if def.did().is_local() => parts
                .extend(def.all_fields().map(|f| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)))),
            ty::Adt(def, args) => match self.path(def.did()).as_str() {
                "std::sync::atomic::Atomic" => most = Shares::Changes,
                "std::sync::Mutex" if self.is_receiver_lock(t) => {}
                "std::sync::Mutex" if self.cell_lock(t).is_none() => {
                    most = Shares::Changes;
                    parts.push(args.type_at(0));
                }
                "std::string::String"
                | "std::vec::Vec"
                | "std::boxed::Box"
                | "std::option::Option"
                | "std::result::Result"
                | "std::collections::VecDeque"
                | "std::collections::BTreeMap"
                | "std::collections::BTreeSet"
                | "std::collections::HashMap"
                | "std::collections::HashSet"
                | "std::path::PathBuf"
                | "std::ffi::OsString"
                | "std::borrow::Cow"
                | "std::ops::Range"
                | "std::ops::RangeInclusive"
                | "std::num::NonZero"
                | "std::cmp::Ordering"
                | "std::marker::PhantomData" => {
                    let plain = ["Global", "FxBuildHasher", "RandomState", "BuildHasherDefault"];
                    parts.extend(args.types().filter(|t| !plain.iter().any(|n| self.adt_is(*t, n))));
                }
                // `thread` looks at what is done to it.
                "std::fs::File" => {}
                _ if known || !t.is_freeze(self.tcx, self.env()) => return Shares::Unknown,
                // Such as an iterator, which shows in its type what it goes over.
                _ => parts.extend(args.types()),
            },
            _ => return Shares::Unknown,
        }
        for part in parts {
            let of = self.shares(part, known, seen);
            if of > most {
                most = of;
            }
        }
        most
    }

    /// Whether a change of something shared can be seen or made through a value.
    fn may_see(&self, t: Ty<'tcx>) -> bool {
        self.shares(t, false, &mut HashSet::new()) != Shares::Nothing
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Calls about threads whose scope is Blood's.
    pub fn scoped_call(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        match name {
            "Scope::spawn" => no(span, "a thread that is not a statement, a `let` or collected into a list"),
            "ScopedJoinHandle::join" => no(span, "a `join` whose failure is looked at"),
            "functions::sleep" => {
                self.needs.insert("std.sys.Clock");
                let time = crate::exprs::atom(&self.val(args[0])?);
                Ok(Some(format!("std.sys.Clock.sleep(std.time.Duration {{ ns: {time}.to_i64() }})")))
            }
            "Result::unwrap" | "Result::expect" | "Result::unwrap_or_else" => {
                let Some((join, of)) = self.lookup_call(args[0]) else { return Ok(None) };
                if join != "ScopedJoinHandle::join" || name.ends_with("else") && !self.resumes(args[1]) {
                    return Ok(None);
                }
                let ExprKind::VarRef { id } = self.thir[self.peel(of[0])].kind else { return Ok(None) };
                let Some(given) = handle_of(self.tr, self.et(of[0])) else { return Ok(None) };
                if let Some((task, _)) = self.scope.as_mut().and_then(|s| s.live.remove(&id.0)) {
                    return Ok(Some(format!("std.tasks.Task.join_ok(move {task})")));
                }
                // One of a list, which `joined_list` has joined.
                match self.vars.get(&id.0) {
                    Some(Var::Text(text)) => Ok(Some(self.passed(text, given))),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    pub fn threads_scope(&mut self, closure: ExprId, span: Span) -> R<String> {
        let clo = self.closure_of(closure)?;
        let output = self.closure_sig(&clo, span)?.1;
        let Clo::Inline { def, args, env } = clo else { return no(span, "a thread scope for a function by its name") };
        if self.tr.refers(output) {
            return no(span, format!("a thread scope that gives `{output}`"));
        }
        let (thir, body) = thir_of(self.tr, def)?;
        let loops = std::mem::take(&mut self.loops);
        let refills = std::mem::take(&mut self.refills);
        let returns = self.returns.take();
        let outer = self.scope.take();
        let vars = (*env).clone();
        let done = self.inside(thir, args, vars, |cx| cx.buffer(|cx| cx.scope_body(body, output, span)));
        self.loops = loops;
        self.refills = refills;
        self.returns = returns;
        self.scope = outer;
        let (mut lines, value) = done?;
        self.needs.insert(TASKS);
        let Some(value) = value else {
            self.push(format!("scope {}", braces(&lines)));
            return Ok("()".into());
        };
        lines.push(value);
        let shown = self.tr.ty(output, span)?;
        let result = self.temp("scoped", &shown, &format!("scope {}", braces(&lines)));
        Ok(self.passed(&result, output))
    }

    fn scope_body(&mut self, body: ExprId, output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let thir = self.thir.clone();
        if let Some(e) = thir.exprs.iter().find(|e| matches!(e.kind, ExprKind::Return { .. })) {
            return no(e.span, "a `return` or `?` in a thread scope");
        }
        let spawns: Vec<ExprId> =
            thir.exprs.indices().filter(|&e| self.is_spawn(e).is_some() && self.peel(e) == e).collect();
        let straight = spawns.iter().all(|&e| !self.sometimes(e));
        let alone = straight && spawns.len() == 1 && self.quiet_beside(spawns[0]);
        let mut kind = None;
        let mut scope = Scope {
            may_change: alone || self.commutes(&thir, self.args, &mut kind, &mut Vec::new()),
            reads_at: self.reads_at(&thir, self.args, &mut Vec::new()),
            ..Default::default()
        };
        // Only a thread that nothing joins needs the list.
        let loose = thir.stmts.iter().any(|s| match s.kind {
            StmtKind::Expr { expr, .. } => self.is_spawn(expr).is_some(),
            _ => false,
        }) || thir.blocks.iter().any(|b| b.expr.is_some_and(|e| self.is_spawn(e).is_some()));
        if loose && !straight {
            let shown = task("()");
            let list = self.temp("threads", &format!("Vec<{shown}>"), &format!("Vec.new_linear<{shown}>()"));
            let thread = self.fresh("thread");
            let end =
                format!("Vec.drain_with(move {list}) {{ move {thread} => std.tasks.Task.join_ok(move {thread}) }}");
            scope.ends.push(end);
            scope.list = Some(list);
        }
        self.scope = Some(scope);
        let value = if output.is_unit() || output.is_never() {
            self.discard(body)?;
            None
        } else {
            Some((self.val(body)?, body))
        };
        let scope = self.scope.take().unwrap();
        if let Some((name, _)) = scope.live.values().next() {
            return no(span, format!("the thread `{name}`, which is joined nowhere here"));
        }
        self.refills.extend(scope.ends.into_iter().map(|end| (0, end)));
        self.close(0, 0, value)
    }

    /// What a `scope.spawn(work)` runs.
    fn is_spawn(&self, e: ExprId) -> Option<ExprId> {
        let (name, args) = self.lookup_call(e)?;
        (name == "Scope::spawn").then(|| args[1])
    }

    /// Whether an expression may run not at all, or more than once.
    fn sometimes(&self, of: ExprId) -> bool {
        let thir = &self.thir;
        let mut parts: Vec<ExprId> = Vec::new();
        for expr in &thir.exprs {
            match &expr.kind {
                ExprKind::If { then, else_opt, .. } => {
                    parts.push(*then);
                    parts.extend(else_opt);
                }
                ExprKind::Match { arms, .. } => {
                    for arm in arms.iter().map(|a| &thir[*a]) {
                        parts.push(arm.body);
                        parts.extend(arm.guard);
                    }
                }
                ExprKind::Loop { body } => parts.push(*body),
                ExprKind::LogicalOp { rhs, .. } => parts.push(*rhs),
                _ => {}
            }
        }
        let lets = thir.stmts.iter().filter_map(|s| match s.kind {
            StmtKind::Let { else_block, .. } => else_block,
            _ => None,
        });
        parts.into_iter().any(|part| self.under(part).contains(&of))
            || lets.into_iter().any(|b| {
                let block = &thir[b];
                block.expr.is_some_and(|e| self.under(e).contains(&of))
            })
    }

    /// The expressions in this one, but not those of closures.
    fn under(&self, e: ExprId) -> HashSet<ExprId> {
        let mut all = Under { thir: &self.thir, seen: HashSet::new() };
        all.visit_expr(&self.thir[e]);
        let spans: HashSet<*const thir::Expr<'tcx>> = all.seen;
        self.thir.exprs.indices().filter(|&e| spans.contains(&std::ptr::from_ref(&self.thir[e]))).collect()
    }

    /// Whether nothing beside the only thread uses a value that can change under it.
    fn quiet_beside(&self, spawn: ExprId) -> bool {
        let own = self.under(spawn);
        self.thir.exprs.indices().filter(|e| !own.contains(e)).all(|e| !self.tr.may_see(self.et(e)))
    }

    /// Whether all changes of shared values that this code can reach are atomic operations of one
    /// kind whose results nobody looks at, so that their order does not matter.
    fn commutes(
        &self,
        thir: &Thir<'tcx>,
        args: GenericArgsRef<'tcx>,
        kind: &mut Option<&'static str>,
        seen: &mut Vec<(DefId, GenericArgsRef<'tcx>)>,
    ) -> bool {
        let tcx = self.tr.tcx;
        let mono = |t: Ty<'tcx>| {
            tcx.instantiate_and_normalize_erasing_regions(args, self.tr.env(), ty::EarlyBinder::bind(tcx, t))
        };
        let peel = |mut e: ExprId| {
            while let ExprKind::Scope { value, .. } = thir[e].kind {
                e = value;
            }
            e
        };
        let dropped: HashSet<ExprId> = thir
            .stmts
            .iter()
            .filter_map(|s| match s.kind {
                StmtKind::Expr { expr, .. } => Some(peel(expr)),
                _ => None,
            })
            .collect();
        thir.exprs.iter_enumerated().all(|(id, e)| match &e.kind {
            ExprKind::Closure(clo) => match tcx.thir_body(clo.closure_id) {
                Ok((inner, _)) => self.commutes(&inner.borrow(), args, kind, seen),
                Err(_) => false,
            },
            ExprKind::Call { fun, args: given, .. } => {
                if given.iter().all(|a| !self.tr.may_see(mono(thir[*a].ty))) {
                    return true;
                }
                let ty::FnDef(def, generic) = *mono(thir[*fun].ty).kind() else { return false };
                let name = self.std_name(def);
                let one = match name.as_str() {
                    "Atomic::fetch_add" | "Atomic::fetch_sub" => "add",
                    "Atomic::fetch_and" => "and",
                    "Atomic::fetch_or" => "or",
                    "Atomic::fetch_xor" => "xor",
                    "Atomic::fetch_max" => "max",
                    "Atomic::fetch_min" => "min",
                    "Scope::spawn" | "Index::index" | "Deref::deref" | "slice::iter" | "Vec::len" | "slice::len"
                        if !def.is_local() =>
                    {
                        return true;
                    }
                    _ => {
                        let Ok((def, generic)) = self.resolve(def, generic.no_bound_vars().unwrap(), e.span) else {
                            return false;
                        };
                        let Some(local) = def.as_local() else { return false };
                        if seen.contains(&(def, generic)) {
                            return true;
                        }
                        seen.push((def, generic));
                        let Ok((inner, _)) = tcx.thir_body(local) else { return false };
                        return self.commutes(&inner.borrow(), generic, kind, seen);
                    }
                };
                dropped.contains(&id) && *kind.get_or_insert(one) == one
            }
            _ => true,
        })
    }

    /// Whether this code, and all it can reach, asks nothing of the system but to read files at places
    /// that it gives. The order of such reads can't be seen.
    fn reads_at(
        &self,
        thir: &Thir<'tcx>,
        args: GenericArgsRef<'tcx>,
        seen: &mut Vec<(DefId, GenericArgsRef<'tcx>)>,
    ) -> bool {
        let tcx = self.tr.tcx;
        thir.exprs.iter().all(|e| {
            if let ExprKind::Closure(clo) = &e.kind {
                return tcx
                    .thir_body(clo.closure_id)
                    .is_ok_and(|(inner, _)| self.reads_at(&inner.borrow(), args, seen));
            }
            let t =
                tcx.instantiate_and_normalize_erasing_regions(args, self.tr.env(), ty::EarlyBinder::bind(tcx, e.ty));
            let ty::FnDef(def, generic) = *t.kind() else {
                return !matches!(t.kind(), ty::FnPtr(..) | ty::Dynamic(..) | ty::RawPtr(..));
            };
            let Ok((def, generic)) = self.resolve(def, generic.no_bound_vars().unwrap(), e.span) else { return false };
            if let Some(local) = def.as_local() {
                if seen.contains(&(def, generic)) || tcx.is_constructor(def) {
                    return true;
                }
                seen.push((def, generic));
                return tcx.thir_body(local).is_ok_and(|(inner, _)| self.reads_at(&inner.borrow(), generic, seen));
            }
            if generic.types().any(|t| t.is_fn() || t.is_closure() && !self.reads_closure(t, seen)) {
                return false;
            }
            let path = self.tr.path(def);
            let asks = ["std::fs", "std::io", "std::os", "std::sys", "std::net", "std::env", "std::process"];
            let place = ["::read_at", "::read_exact_at"].iter().any(|n| path.ends_with(n));
            place
                || path.contains("io::error::")
                || path.contains("io::Error")
                || !asks.iter().any(|a| path.contains(a))
        })
    }

    fn reads_closure(&self, t: Ty<'tcx>, seen: &mut Vec<(DefId, GenericArgsRef<'tcx>)>) -> bool {
        let ty::Closure(def, args) = t.kind() else { return false };
        let body = def.as_local().and_then(|def| self.tr.tcx.thir_body(def).ok());
        body.is_some_and(|(inner, _)| self.reads_at(&inner.borrow(), args, seen))
    }

    /// Whether this statement or value starts a thread that nothing joins; it is started here.
    pub fn loose_thread(&mut self, e: ExprId) -> R<bool> {
        if self.scope.is_none() {
            return Ok(false);
        }
        let Some(work) = self.is_spawn(e) else { return Ok(false) };
        let (call, output) = self.thread(work, self.span(e))?;
        let call = if output.is_unit() { call } else { format!("let _ = {call}") };
        let fork = format!("fork {{ {call} }}");
        let list = self.scope.as_ref().unwrap().list.clone();
        if let Some(list) = list {
            self.push(format!("{list}.push_linear({fork})"));
        } else {
            let thread = self.temp("thread", &task("()"), &fork);
            self.scope.as_mut().unwrap().ends.push(format!("std.tasks.Task.join_ok(move {thread})"));
        }
        Ok(true)
    }

    /// `let handle = scope.spawn(work)`, or a list of them collected from `items.map(|x| scope.spawn(work))`.
    pub fn let_thread(&mut self, pat: &thir::Pat<'tcx>, init: ExprId) -> R<bool> {
        let t = self.et(init);
        if self.scope.is_none() || handle_of(self.tr, t).or(handles_of(self.tr, t)).is_none() {
            return Ok(false);
        }
        let span = self.span(init);
        let PatKind::Binding { var, name, subpattern: None, .. } = &pat.kind else {
            return no(span, "a thread in a pattern");
        };
        self.joined_once(var.0, span)?;
        if let Some(work) = self.is_spawn(init) {
            let (call, output) = self.thread(work, span)?;
            let shown = task(&self.tr.ty(output, span)?);
            let thread = self.temp(name.as_str(), &shown, &format!("fork {{ {call} }}"));
            self.scope.as_mut().unwrap().live.insert(var.0, (thread, output));
            return Ok(true);
        }
        let refused = "threads that are made in another way than by `scope.spawn`, or `map` with it and `collect`";
        let Some(output) = handles_of(self.tr, self.et(init)) else { return no(span, refused) };
        let Some((collect, of)) = self.lookup_call(init) else { return no(span, refused) };
        let Some((map, parts)) = self.lookup_call(of[0]) else { return no(span, refused) };
        if collect != "Iterator::collect" || map != "Iterator::map" {
            return no(span, refused);
        }
        let clo = self.closure_of(parts[1])?;
        let pipe = self.pipeline(parts[0])?;
        let shown = task(&self.tr.ty(output, span)?);
        let list = self.temp(name.as_str(), &format!("Vec<{shown}>"), &format!("Vec.new_linear<{shown}>()"));
        let item = pipe.item;
        self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
            cx.apply_with(&clo, vec![(x, item)], span, |cx, body| {
                let thir = cx.thir.clone();
                let mut last = cx.peel(body);
                if let ExprKind::Block { block } = &thir[last].kind {
                    cx.statements(&thir[*block].stmts, thir[*block].span)?;
                    let Some(e) = thir[*block].expr else { return no(span, refused) };
                    last = e;
                }
                let Some(work) = cx.is_spawn(last) else { return no(span, refused) };
                let (call, _) = cx.thread(work, span)?;
                cx.push(format!("{list}.push_linear(fork {{ {call} }})"));
                Ok(())
            })
        })?;
        self.scope.as_mut().unwrap().live.insert(var.0, (list, output));
        Ok(true)
    }

    /// Joins the threads of a list that is iterated over, which gives what they gave. Threads do
    /// nothing else that shows, so it is the same as joining each when its turn comes.
    pub fn joined_list(&mut self, e: ExprId) -> R<Option<Pipe<'tcx>>> {
        if self.scope.is_none() || handles_of(self.tr, self.et(e)).is_none() {
            return Ok(None);
        }
        let span = self.span(e);
        let ExprKind::VarRef { id } = self.thir[self.peel(e)].kind else { return no(span, "a list of threads here") };
        let Some((list, item)) = self.scope.as_mut().unwrap().live.remove(&id.0) else {
            return no(span, "a list of threads here");
        };
        let shown = self.tr.ty(item, span)?;
        let vec = self.temp("joined", &format!("Vec<{shown}>"), "[]");
        let thread = self.fresh("thread");
        self.push(format!(
            "Vec.drain_with(move {list}) {{ move {thread} => {vec}.push(std.tasks.Task.join_ok(move {thread})) }}"
        ));
        let src = if self.tr.is_copy(item) {
            Src::Slice { base: vec, lo: String::new(), hi: String::new(), back: false }
        } else {
            Src::Owned { vec }
        };
        Ok(Some(Pipe { src, stages: Vec::new(), item, from: item, live: false }))
    }

    /// Blood asks that each task is used up exactly once.
    fn joined_once(&self, var: HirId, span: Span) -> R<()> {
        if self.used_once(var) {
            return Ok(());
        }
        no(span, "a thread that is not joined exactly once by its name, on every path")
    }

    /// Whether a variable is named once, on every path and by no closure.
    pub fn used_once(&self, var: HirId) -> bool {
        let is = |e: ExprId| matches!(self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var);
        let uses: Vec<ExprId> = self.thir.exprs.indices().filter(|&e| is(e)).collect();
        let captured = self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Closure(clo) => clo.upvars.iter().any(|&u| self.under(u).iter().any(|&e| is(e))),
            _ => false,
        });
        matches!(uses[..], [one] if !captured && !self.sometimes(one))
    }

    /// The call that a thread runs, and what it gives.
    fn thread(&mut self, work: ExprId, span: Span) -> R<(String, Ty<'tcx>)> {
        let clo = self.closure_of(work)?;
        let output = self.closure_sig(&clo, span)?.1;
        if !self.tr.crosses(output, &mut Vec::new()) {
            return no(span, format!("a thread that gives back `{output}`, which refers to something or is shared"));
        }
        let (def, args, env) = match clo {
            Clo::Inline { def, args, env } => (def, args, env),
            Clo::Item { def, args } if def.is_local() => {
                let made = self.item_function(def, args, output, "", span)?;
                self.tr.quiet.push((span, made.clone()));
                return Ok((format!("{made}()"), output));
            }
            _ => return no(span, "a thread for a function of `std` or a parameter"),
        };
        let (mut texts, mut captures) = (Vec::new(), Vec::<(HirId, String, Ty<'tcx>)>::new());
        for capture in self.tr.tcx.closure_captures(def) {
            let root = capture.get_root_variable();
            let Some(Var::Text(text)) = env.get(&root).cloned() else {
                return no(span, "a thread that captures a function, an iterator or a thread");
            };
            let part = !capture.place.projections.iter().all(|p| p.kind == ProjectionKind::Deref);
            if part && self.is_mutable(root) {
                return no(span, "a thread that captures a part of a variable that can change");
            }
            if captures.iter().any(|c| c.0 == root) {
                continue;
            }
            let saved = std::mem::replace(&mut self.args, args);
            let (t, own) = (self.mono(capture.place.base_ty), self.mono(capture.place.ty()));
            self.args = saved;
            match capture.info.capture_kind {
                UpvarCapture::ByRef(ty::BorrowKind::Immutable) => {}
                UpvarCapture::ByRef(_) => {
                    return no(span, "a thread that changes a variable of the function around it");
                }
                _ if self.tr.is_copy(own) => {}
                _ => return no(span, format!("a thread that takes a `{own}`, which Blood lets it only borrow")),
            }
            let mut parts = HashSet::new();
            let shares = self.tr.shares(t, true, &mut parts);
            let reads = self.scope.as_ref().is_some_and(|s| s.reads_at);
            if !reads && parts.iter().any(|&t| self.tr.adt_is(t, "File")) {
                return no(span, "threads that share a file and don't only read it at given places");
            }
            if shares == Shares::Unknown {
                return no(span, format!("a thread that captures a `{t}`"));
            }
            if shares == Shares::Changes && !self.scope.as_ref().is_some_and(|s| s.may_change) {
                return no(span, format!("threads whose order could show in the `{t}` that they share"));
            }
            let tcx = self.tr.tcx;
            let t = if t.is_ref() || self.tr.is_copy(t) { t } else { Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t) };
            texts.push(self.passed(&text, t));
            captures.push((root, capture.var_ident.to_string(), t));
        }
        let made = self.thread_function(def, args, output, &captures, span)?;
        self.calls.insert(made.clone());
        self.tr.quiet.push((span, made.clone()));
        if self.scope.as_ref().is_some_and(|s| s.reads_at) {
            self.tr.reads_at.insert(made.clone());
        }
        Ok((format!("{made}({})", texts.join(", ")), output))
    }

    fn thread_function(
        &mut self,
        def: LocalDefId,
        args: GenericArgsRef<'tcx>,
        output: Ty<'tcx>,
        captures: &[(HirId, String, Ty<'tcx>)],
        span: Span,
    ) -> R<String> {
        let root = self.tr.tcx.typeck_root_def_id(def.to_def_id());
        let title = format!("{}_thread", self.tr.tcx.item_name(root));
        self.tr.helper(format!("scoped thread {def:?} {args:?}"), title, |tr, name| {
            let (thir, _) = thir_of(tr, def)?;
            let mut cx = Cx::new(tr, thir, args);
            let (mut env, mut params) = (HashMap::new(), Vec::new());
            for (var, hint, t) in captures {
                let name = cx.fresh(hint);
                let (mode, shown) = cx.param(*t, span)?;
                if mode.is_empty() {
                    cx.fixed.insert(name.clone());
                }
                if shown == "view str" {
                    cx.see_view(&format!("{name}: str"));
                }
                params.push(format!("{mode}{name}: {shown}"));
                cx.params.push((name.clone(), *t));
                env.insert(*var, Var::Text(name));
            }
            let clo = Clo::Inline { def, args, env: Rc::new(env) };
            let (mut lines, value) = cx.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
            if !output.is_unit() || value != "()" {
                lines.push(value);
            }
            cx.place_holders(&mut lines);
            lines.splice(0..0, std::mem::take(&mut cx.tops));
            let result = if output.is_unit() { String::new() } else { format!(" -> {}", cx.tr.ty(output, span)?) };
            let (calls, needs) = (std::mem::take(&mut cx.calls), std::mem::take(&mut cx.needs));
            let head = format!("@overflow(wrap)\npub fn {name}({})", params.join(", "));
            Ok(FnOut { name: name.to_owned(), head, result, body: braces(&lines), calls, needs })
        })
    }
}

struct Under<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    seen: HashSet<*const thir::Expr<'tcx>>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Under<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'a thir::Expr<'tcx>) {
        self.seen.insert(std::ptr::from_ref(e));
        if let ExprKind::Closure(clo) = &e.kind {
            for &upvar in &clo.upvars {
                self.visit_expr(&self.thir[upvar]);
            }
        }
        walk_expr(self, e);
    }
}
