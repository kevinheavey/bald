//! Rayon, and with it `bald_par`, whose own code is translated like any other.
//!
//! A parallel iterator is the `Pipe` of the sequential one. What ends it runs the closures on Blood's
//! workers, if Blood lets a task do what they do, and puts the results together in the order of the
//! items. Otherwise it is a loop: Rayon promises no more than that every item is visited, so it could
//! have run all of them on one thread.
use crate::exprs::{Clo, Cx, Target, Var, atom, braces};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::def::DefKind;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, ClosureKind, Ty, UpvarCapture};
use rustc_span::def_id::{CrateNum, DefId};
use rustc_span::{Span, sym};
use std::collections::{BTreeSet, HashSet};

/// The mark, among a function's calls, of what Rayon refuses in a blocking section.
const ASKS: &str = "parallel work";
const TASKS: &str = "std.tasks.Tasks";

/// Rayon's name for what the standard library has too.
pub fn serial_name(name: &str) -> String {
    let Some((owner, method)) = name.split_once("::") else { return name.to_owned() };
    match owner {
        "ParallelIterator" | "IndexedParallelIterator" => {
            let method = match method {
                "map" | "filter" | "filter_map" | "enumerate" | "zip" | "copied" | "cloned" | "chain" | "rev"
                | "skip" | "take" | "step_by" | "inspect" | "collect" | "sum" | "product" | "count" | "min" | "max"
                | "min_by" | "min_by_key" | "max_by" | "max_by_key" | "any" | "all" | "len" | "unzip" | "partition"
                | "eq" => method,
                "flat_map" | "flat_map_iter" => "flat_map",
                "flatten" | "flatten_iter" => "flatten",
                "find_first" => "find",
                "find_map_first" => "find_map",
                "position_first" => "position",
                _ => return name.to_owned(),
            };
            format!("Iterator::{method}")
        }
        "IntoParallelIterator" | "IntoParallelRefIterator" | "IntoParallelRefMutIterator" => {
            "IntoIterator::into_iter".into()
        }
        "ParallelExtend" => "Extend::extend".into(),
        "ParallelSlice" | "ParallelSliceMut" => match method {
            "par_chunks"
            | "par_chunks_exact"
            | "par_windows"
            | "par_sort"
            | "par_sort_by"
            | "par_sort_by_key"
            | "par_sort_by_cached_key"
            | "par_sort_unstable"
            | "par_sort_unstable_by"
            | "par_sort_unstable_by_key" => {
                format!("slice::{}", &method["par_".len()..])
            }
            _ => name.to_owned(),
        },
        _ => name.to_owned(),
    }
}

/// What a task gives for one item of the source.
#[derive(Clone, Copy, PartialEq)]
enum Gives {
    One,
    AtMostOne,
    Many,
}

/// What is left of a state that lasts for several items.
#[derive(Clone, Copy, PartialEq)]
enum Keeps {
    Nothing,
    State,
    Results,
}

/// Where a task finds its item.
#[derive(Clone, Copy)]
struct At<'s> {
    /// The index, or the item itself.
    text: &'s str,
    whole: bool,
    /// The place that the task may change.
    place: &'s str,
}

fn is_mut(t: Ty<'_>) -> bool {
    t.ref_mutability() == Some(ty::Mutability::Mut)
}

/// A call whose last argument is a task.
fn task_call(call: &str, params: &str, gives: &str, lines: &[String]) -> String {
    match lines {
        [line] if !line.contains('\n') => format!("{call}{{ ({params}) -> {gives} => {line} }})"),
        _ => {
            let (name, before) = call.split_once('(').unwrap();
            let before = before.trim_end();
            format!("{name}(\n{before}\n{{ ({params}) -> {gives} =>\n{}\n}}\n)", lines.join("\n"))
        }
    }
}

impl<'tcx> Tr<'tcx> {
    pub fn is_rayon(&self, krate: CrateNum) -> bool {
        matches!(self.tcx.crate_name(krate).as_str(), "rayon" | "rayon_core")
    }

    /// The trait of all parallel iterators, if `t` is one.
    fn parallel_trait(&self, t: Ty<'tcx>) -> Option<DefId> {
        let ty::Adt(def, _) = t.kind() else { return None };
        let of = |id: &DefId| self.tcx.item_name(*id).as_str() == "ParallelIterator";
        if self.is_runs(t) {
            let rayon = self.tcx.crates(()).iter().find(|c| self.tcx.crate_name(**c).as_str() == "rayon")?;
            return self.tcx.traits(*rayon).iter().copied().find(of);
        }
        if !self.is_rayon(def.did().krate) {
            return None;
        }
        let found = self.tcx.traits(def.did().krate).iter().copied().find(of)?;
        let holds = self.tcx.all_impls(found).any(|i| {
            matches!(self.tcx.type_of(i).instantiate_identity().skip_norm_wip().kind(), ty::Adt(of, _) if of.did() == def.did())
        });
        holds.then_some(found)
    }

    pub fn is_parallel(&self, t: Ty<'tcx>) -> bool {
        self.parallel_trait(t).is_some()
    }

    pub fn parallel_item(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let of = self.parallel_trait(t)?;
        let item = self.tcx.associated_items(of).in_definition_order().find(|i| !i.is_fn())?.def_id;
        let projected = Ty::new_projection(self.tcx, ty::IsRigid::No, item, [t]);
        self.tcx.try_normalize_erasing_regions(self.env(), ty::Unnormalized::new_wip(projected)).ok()
    }

    pub fn rayon_type(&self, path: &str) -> Option<&'static str> {
        Some(match path {
            "rayon::ThreadPool" => "rs.ThreadPool",
            "rayon::ThreadPoolBuildError" => "rs.ThreadPoolBuildError",
            "rayon::Scope" | "rayon::ScopeFifo" => "()",
            _ => return None,
        })
    }

    /// Whether a function, or one that it calls, shares out work or opens a blocking section. A closure that it
    /// is given must be known for that.
    pub fn shares_work(&self, def: DefId) -> bool {
        !self.recurs(def) && self.starts_tasks(def)
    }

    fn starts_tasks(&self, def: DefId) -> bool {
        if self.is_rayon(def.krate) {
            let of = self.tcx.opt_parent(def).filter(|p| self.tcx.def_kind(*p) == DefKind::Trait);
            let parallel = of.is_some_and(|of| self.tcx.item_name(of).as_str().contains("Parallel"));
            return parallel || matches!(self.tcx.item_name(def).as_str(), "join" | "install" | "enter");
        }
        let Some(id) = def.as_local() else { return false };
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        if let Some(&known) = self.sharing.borrow().get(&def) {
            return known;
        }
        // Until it is known, for a call that leads back here.
        self.sharing.borrow_mut().insert(def, false);
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
        let called: Vec<DefId> = thir
            .borrow()
            .exprs
            .iter()
            .filter_map(|e| match (&e.kind, e.ty.kind()) {
                (ExprKind::Closure(of), _) => Some(of.closure_id.to_def_id()),
                (_, ty::FnDef(def, _)) => Some(*def),
                _ => None,
            })
            .collect();
        let shares = called.into_iter().any(|d| self.starts_tasks(d));
        self.sharing.borrow_mut().insert(def, shares);
        shares
    }

    /// Whether Blood lets several tasks read a value of this type.
    fn shareable(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if !seen.insert(t) {
            return true;
        }
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => true,
            ty::Ref(_, t, ty::Mutability::Not) | ty::Array(t, _) | ty::Slice(t) => self.shareable(*t, seen),
            ty::Tuple(ts) => ts.iter().all(|t| self.shareable(t, seen)),
            // It must be dropped once, by its owner.
            ty::Adt(def, _) if def.destructor(self.tcx).is_some() && def.did().is_local() => false,
            ty::Adt(def, args) if def.did().is_local() => def.all_fields().all(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                self.shareable(field, seen)
            }),
            ty::Adt(def, args) => {
                let name = self.tcx.item_name(def.did());
                let known = [
                    "Vec",
                    "String",
                    "Option",
                    "Result",
                    "Box",
                    "VecDeque",
                    "HashMap",
                    "HashSet",
                    "BTreeMap",
                    "BTreeSet",
                    "Arc",
                    "Rc",
                    "Cow",
                    "Range",
                    "RangeInclusive",
                    "PathBuf",
                    "Path",
                    "OsString",
                    "OsStr",
                    "NonZero",
                    "Atomic",
                    "Ordering",
                    "Reverse",
                    "Duration",
                    "Instant",
                    "Global",
                    "RandomState",
                    "BuildHasherDefault",
                    "FxHasher",
                    "CStr",
                    "CString",
                    "Error",
                    "ThreadPool",
                    "TryFromIntError",
                    "Utf8Error",
                    "ParseIntError",
                    "FxBuildHasher",
                ];
                name.as_str() == "PhantomData"
                    || (known.contains(&name.as_str()) || name.as_str().starts_with("Atomic"))
                        && args.types().all(|t| self.shareable(t, seen))
            }
            _ => false,
        }
    }

    /// Whether a task can give this back: Blood lets nothing that views something cross.
    fn crosses_back(&self, t: Ty<'tcx>) -> bool {
        !t.is_ref() && !self.holds_view(t) && !self.lends(t) && self.shareable(t, &mut HashSet::new())
    }

    /// Whether a call in a task could lead back to the function that starts it, which Blood refuses.
    fn leads_back(&self, from: DefId) -> bool {
        let home = self.tcx.typeck_root_def_id(from);
        let starts = self.writing.as_ref().map(|w| w.0);
        from.is_local() && (self.leads_to(from, home, true) || starts.is_some_and(|w| self.leads_to(from, w, true)))
    }

    /// Whether a task may run this closure: it reads what it captures, and changes no more of it
    /// than atomics.
    fn runs_in_task(&self, clo: &Clo<'tcx>) -> bool {
        let (def, args, env) = match clo {
            Clo::Param { .. } | Clo::Runs { .. } => return false,
            Clo::Item { def, .. } => return !self.leads_back(*def),
            Clo::Inline { def, args, env } => (*def, *args, env),
        };
        if self.leads_back(def.to_def_id()) {
            return false;
        }
        let ty::Closure(_, of) = self.tcx.type_of(def).instantiate_identity().skip_norm_wip().kind() else {
            return false;
        };
        let reads = of.as_closure().kind() == ClosureKind::Fn;
        self.tcx.closure_captures(def).iter().all(|capture| {
            let t = ty::EarlyBinder::bind(self.tcx, capture.place.ty());
            let t = self.tcx.instantiate_and_normalize_erasing_regions(args, self.env(), t);
            match env.get(&capture.get_root_variable()) {
                Some(Var::Closure(clo)) => self.runs_in_task(clo),
                Some(Var::Text(_)) => {
                    let kept = match capture.info.capture_kind {
                        UpvarCapture::ByRef(kind) => kind == ty::BorrowKind::Immutable,
                        _ => reads || self.is_copy(t),
                    };
                    kept && self.shareable(t.peel_refs(), &mut HashSet::new())
                }
                _ => false,
            }
        })
    }

    /// Rayon panics where a root `Par` or parallel work starts in a blocking section. Whether a call
    /// is in one is known only at the section.
    pub fn check_blocked(&mut self) {
        for (span, name, calls) in std::mem::take(&mut self.blocked) {
            let mut seen = calls;
            loop {
                let more: Vec<String> =
                    self.fns.iter().filter(|f| seen.contains(&f.name)).flat_map(|f| f.calls.clone()).collect();
                let known = seen.len();
                seen.extend(more);
                if seen.len() == known {
                    break;
                }
            }
            if seen.contains(ASKS) {
                self.errors.push((span, "parallel work in a blocking section, which panics".into()));
                self.failed.insert(name);
            }
        }
        self.fns.retain(|f| !self.failed.contains(&f.name));
        self.drop_failed();
    }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Whether this is `rayon::BlockingSection::enter()`, whose section lasts to the end of the block.
    pub fn opens_section(&self, init: Option<ExprId>) -> R<bool> {
        let Some(init) = init else { return Ok(false) };
        let opens = self.lookup_call(init).is_some_and(|c| c.0 == "BlockingSection::enter");
        if opens && self.vars.values().any(|v| matches!(v, Var::Closure(Clo::Param { .. }))) {
            return no(self.thir.exprs[init].span, "a blocking section beside a closure that isn't known");
        }
        Ok(opens)
    }

    pub fn end_section(&mut self, outer: BTreeSet<String>, span: Span) {
        let name = self.tr.writing.as_ref().map(|w| w.1.clone()).unwrap_or_default();
        self.tr.blocked.push((span, name, self.calls.clone()));
        self.calls.extend(outer);
    }

    /// Adapters that only parallel iterators have.
    pub fn rayon_pipe(&mut self, name: &str, args: &[ExprId], item: Ty<'tcx>, span: Span) -> R<Option<Pipe<'tcx>>> {
        Ok(Some(match name {
            // How the items are shared out can't be seen.
            "IndexedParallelIterator::with_min_len" | "IndexedParallelIterator::with_max_len" => {
                let pipe = self.pipeline(args[0])?;
                self.val(args[1])?;
                pipe
            }
            "ParallelSliceMut::par_chunks_mut" | "ParallelSliceMut::par_chunks_exact_mut" => {
                let place = self.mut_place(args[0])?;
                let base = self.settled_place(&place)?;
                let size = self.sized(args[1])?;
                let exact = name.ends_with("exact_mut");
                let src = Src::Pieces { base, size, windows: false, exact, back: false, at: String::new() };
                Pipe { src, stages: Vec::new(), item, from: item, live: false }
            }
            "ParallelSlice::par_chunks" | "ParallelSlice::par_chunks_exact" => {
                let base = self.steady(args[0])?;
                let size = self.sized(args[1])?;
                let exact = name.ends_with("exact");
                let src = Src::Pieces { base, size, windows: false, exact, back: false, at: String::new() };
                Pipe { src, stages: Vec::new(), item, from: item, live: false }
            }
            "ParallelIterator::map_init" => {
                let src = self.stateful(args, Keeps::Results, item, span)?;
                Pipe { src, stages: Vec::new(), item, from: item, live: false }
            }
            "ParallelIterator::fold" => {
                let src = self.stateful(args, Keeps::State, item, span)?;
                Pipe { src, stages: Vec::new(), item, from: item, live: false }
            }
            _ => return Ok(None),
        }))
    }

    /// The length of pieces, which Rayon checks with other words than the standard library.
    fn sized(&mut self, size: ExprId) -> R<String> {
        let size = self.val(size)?;
        if crate::exprs::is_literal(&size) && unsuffixed(&size) != "0" {
            return Ok(unsuffixed(&size));
        }
        let size = self.temp("size", "u64", &size);
        self.push(format!("if {size} == 0 {{ rs.panic<()>(\"chunk_size must not be zero\") }}"));
        Ok(size)
    }

    pub fn rayon_call(
        &mut self,
        name: &str,
        def: DefId,
        args: &[ExprId],
        t: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        if !self.tr.is_rayon(def.krate) {
            return Ok(None);
        }
        let method = name.split_once("::").map_or(name, |n| n.1);
        if method == "current_num_threads" {
            if let Some(&pool) = args.first() {
                return Ok(Some(format!("{}.threads", self.place(pool)?)));
            }
            self.needs.insert(TASKS);
            return Ok(Some("std.tasks.Tasks.width()".into()));
        }
        if name == "ThreadPoolBuilder::build" {
            return self.pool(args[0], t, span).map(Some);
        }
        self.calls.insert(ASKS.into());
        Ok(Some(match name {
            // Refused elsewhere, see `check_blocked`.
            "registry::in_blocking_section" => "false".into(),
            "ThreadPool::install" => {
                let pool = self.place(args[0])?;
                let clo = self.closure_of(args[1])?;
                self.needs.insert(TASKS);
                let (mut lines, value) = self.task(span, |cx| cx.apply_whole(&clo, t, span))?;
                let head = format!("provide {{ std.tasks.Tasks = rs.Threads({pool}.threads) }}");
                if t.is_unit() || t.is_never() {
                    self.push(format!("{head} {}", braces(&lines)));
                    return Ok(Some("()".into()));
                }
                lines.push(value);
                let shown = self.tr.ty(t, span)?;
                let result = self.temp("result", &shown, &format!("{head} {}", braces(&lines)));
                self.passed(&result, t)
            }
            "join::join" => {
                let tasks = self.trial(|cx| cx.join(args, t, true, span)).is_ok();
                self.join(args, t, tasks, span)?
            }
            // A task may run as soon as it is spawned. Most change what they borrow, which Blood's may not.
            "scope::scope" | "scope::in_place_scope" | "scope::scope_fifo" | "scope::in_place_scope_fifo" => {
                let clo = self.closure_of(args[0])?;
                let given = self.closure_sig(&clo, span)?.0;
                self.apply(&clo, vec![("()".into(), given[0])], span)?
            }
            "Scope::spawn" | "ScopeFifo::spawn_fifo" => {
                let clo = self.closure_of(args[1])?;
                let given = self.closure_sig(&clo, span)?.0;
                let text = self.apply(&clo, vec![("()".into(), given[0])], span)?;
                if text != "()" {
                    self.push(text);
                }
                "()".into()
            }
            "ParallelIterator::for_each" => {
                let pipe = self.pipeline(args[0])?;
                let clo = self.closure_of(args[1])?;
                let tasks = self.trial(|cx| cx.each_in_tasks(&pipe, &clo, span)).is_ok_and(|done| done);
                if tasks {
                    self.each_in_tasks(&pipe, &clo, span)?;
                } else {
                    let item = pipe.item;
                    self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                        let text = cx.apply(&clo, vec![(x, item)], span)?;
                        if text != "()" {
                            cx.push(text);
                        }
                        Ok(())
                    })?;
                }
                "()".into()
            }
            "ParallelIterator::try_for_each" => {
                let mut pipe = self.pipeline(args[0])?;
                pipe.stages.push(Stage::Map(self.closure_of(args[1])?, t));
                pipe.item = t;
                let pipe = self.in_tasks(pipe, span)?;
                self.collect(pipe, t, span)?
            }
            "ParallelIterator::for_each_init" => {
                self.stateful(args, Keeps::Nothing, t, span)?;
                "()".into()
            }
            "ParallelIterator::try_for_each_init" => {
                let src = self.stateful(args, Keeps::Results, t, span)?;
                let pipe = Pipe { src, stages: Vec::new(), item: t, from: t, live: false };
                self.collect(pipe, t, span)?
            }
            "ParallelIterator::reduce" => {
                let pipe = self.pipeline(args[0])?;
                let pipe = self.in_tasks(pipe, span)?;
                let first = self.closure_of(args[1])?;
                let clo = self.closure_of(args[2])?;
                let shown = self.tr.ty(t, span)?;
                let first = self.apply(&first, Vec::new(), span)?;
                let acc = self.temp("acc", &shown, &first);
                let copy = self.tr.is_copy(t);
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                    let given = if copy { acc.clone() } else { cx.temp("before", &shown, &format!("move {acc}")) };
                    let text = cx.apply(&clo, vec![(given, t), (x, t)], span)?;
                    cx.push(format!("{acc} = {}", unsuffixed(&text)));
                    Ok(())
                })?;
                self.passed(&acc, t)
            }
            "IndexedParallelIterator::collect_into_vec" => {
                let pipe = self.pipeline(args[0])?;
                let place = self.mut_place(args[1])?;
                let place = self.settled_place(&place)?;
                let pipe = self.in_tasks(pipe, span)?;
                let list = self.collected(pipe, span)?;
                self.push(format!("{place} = move {list}"));
                "()".into()
            }
            "ParallelSlice::par_chunks" | "ParallelSlice::par_chunks_exact" => return Ok(None),
            "ParallelIterator::sum" | "ParallelIterator::product" if t.is_floating_point() => {
                return no(span, "a parallel sum of floats, which depends on how Rayon splits it");
            }
            _ if serial_name(name) == name => return no(span, format!("`rayon::{name}`")),
            _ => return Ok(None),
        }))
    }

    /// `ThreadPoolBuilder::new().num_threads(n).build()`
    fn pool(&mut self, builder: ExprId, t: Ty<'tcx>, span: Span) -> R<String> {
        let refused = "a thread pool with other options than its number of threads";
        let shown = self.tr.ty(t, span)?;
        let count = match self.lookup_call(builder) {
            Some((name, args)) if name == "ThreadPoolBuilder::num_threads" => {
                if !self.lookup_call(args[0]).is_some_and(|c| c.0 == "ThreadPoolBuilder::new") {
                    return no(span, refused);
                }
                unsuffixed(&self.val(args[1])?)
            }
            Some((name, _)) if name == "ThreadPoolBuilder::new" => "0".into(),
            _ => return no(span, refused),
        };
        self.needs.insert(TASKS);
        Ok(self.temp("built", &shown, &format!(".Ok(rs.ThreadPool.new({count}))")))
    }

    /// Two arms of `all` if both can be tasks, else one after the other.
    fn join(&mut self, args: &[ExprId], t: Ty<'tcx>, tasks: bool, span: Span) -> R<String> {
        let ty::Tuple(ts) = t.kind() else { return no(span, "`join`") };
        let clos = [self.closure_of(args[0])?, self.closure_of(args[1])?];
        let tasks = tasks && clos.iter().all(|c| self.tr.runs_in_task(c)) && ts.iter().all(|t| self.tr.crosses_back(t));
        let mut names = Vec::new();
        let mut arms = Vec::new();
        for (clo, (hint, t)) in clos.iter().zip(["left", "right"].into_iter().zip(ts.iter())) {
            if !tasks {
                let text = self.apply(clo, Vec::new(), span)?;
                if t.is_unit() {
                    names.push("()".into());
                    continue;
                }
                let shown = self.tr.ty(t, span)?;
                let name = self.temp(hint, &shown, &text);
                names.push(self.passed(&name, t));
                continue;
            }
            let (mut lines, value) = self.task(span, |cx| cx.apply_whole(clo, t, span))?;
            lines.push(if t.is_unit() { "()".into() } else { value });
            arms.push(braces(&lines));
            let name = self.fresh(hint);
            names.push(name);
        }
        if tasks {
            self.needs.insert(TASKS);
            let shown = self.tr.ty(t, span)?;
            self.push(format!("let ({}): {shown} = all {{\n{}\n}}", names.join(", "), arms.join(",\n")));
            names = names.iter().zip(ts.iter()).map(|(n, t)| self.passed(n, t)).collect();
        }
        Ok(format!("({})", names.join(", ")))
    }

    // Tasks for the items of an iterator

    /// What each item of the source gives, if the items can be found by their index.
    fn plan(&self, pipe: &Pipe<'tcx>, changed: &mut usize) -> Option<Gives> {
        if pipe.live {
            return None;
        }
        let mut gives = match &pipe.src {
            Src::Slice { base, back: false, .. } if !base.starts_with("rs.") => Gives::One,
            Src::Range { inclusive: false, back: false, .. } if pipe.from.is_integral() => Gives::One,
            Src::Pieces { back: false, at, .. } if at.is_empty() => Gives::One,
            Src::Owned { .. } if self.tr.is_copy(pipe.from) => Gives::One,
            Src::Zip(a, b) => {
                if self.plan(a, changed)? != Gives::One || self.plan(b, changed)? != Gives::One {
                    return None;
                }
                Gives::One
            }
            Src::Flat(outer, _) => self.plan(outer, changed).map(|_| Gives::Many)?,
            _ => return None,
        };
        if !matches!(pipe.src, Src::Zip(..) | Src::Flat(..)) {
            let of = pipe.from.peel_refs();
            if is_mut(pipe.from) {
                *changed += 1;
                if !self.tr.crosses_back(of.builtin_index().filter(|_| of.is_slice()).unwrap_or(of)) {
                    return None;
                }
            } else if !self.tr.shareable(of, &mut HashSet::new()) {
                return None;
            }
        }
        for (i, stage) in pipe.stages.iter().enumerate() {
            gives = match stage {
                Stage::StepBy(..) if i == 0 && gives == Gives::One && !is_mut(pipe.from) => gives,
                Stage::Enumerate(var, false) if gives == Gives::One && var.is_empty() => gives,
                Stage::Together(left) if left.is_empty() => gives,
                Stage::Map(..) | Stage::Array(..) | Stage::Wide | Stage::Cloned | Stage::Lent | Stage::Inspect(_) => {
                    gives
                }
                Stage::Filter(_) | Stage::FilterMap(..) | Stage::Present(_) if gives != Gives::Many => Gives::AtMostOne,
                Stage::Filter(_) | Stage::FilterMap(..) | Stage::Present(_) => gives,
                _ => return None,
            };
        }
        Some(gives)
    }

    /// Whether all closures of an iterator can run in tasks, and how many there are.
    fn closures_run(&self, pipe: &Pipe<'tcx>, count: &mut usize) -> bool {
        let mut check = |clo: &Clo<'tcx>| {
            *count += 1;
            self.tr.runs_in_task(clo)
        };
        let own = pipe.stages.iter().all(|s| match s {
            Stage::Map(clo, _) | Stage::Filter(clo) | Stage::FilterMap(clo, _) | Stage::Inspect(clo) => check(clo),
            _ => true,
        });
        own && match &pipe.src {
            Src::Flat(outer, clo) => clo.as_ref().is_none_or(check) && self.closures_run(outer, count),
            Src::Zip(a, b) => self.closures_run(a, count) && self.closures_run(b, count),
            _ => true,
        }
    }

    /// The number of items of the source.
    fn count_of(&mut self, pipe: &Pipe<'tcx>) -> R<Option<String>> {
        let mut bare = pipe.clone();
        let mut outer = &pipe.src;
        while let Src::Flat(of, _) = outer {
            bare = (**of).clone();
            outer = &of.src;
        }
        if let Src::Zip(a, b) = &bare.src {
            let (Some(a), Some(b)) = (self.count_of(a)?, self.count_of(b)?) else { return Ok(None) };
            let count = if a == b { a } else { format!("rs.min_u64({a}, {b})") };
            return self.stepped(&pipe.clone(), count).map(Some);
        }
        let stages = std::mem::take(&mut bare.stages);
        let Some(count) = self.length(&bare)? else { return Ok(None) };
        bare.stages = stages;
        self.stepped(&bare, count).map(Some)
    }

    fn stepped(&mut self, pipe: &Pipe<'tcx>, count: String) -> R<String> {
        let Some(Stage::StepBy(wait, step)) = pipe.stages.first() else { return Ok(count) };
        let unused = format!("let {wait}: u64 = 0");
        self.out.retain(|l| *l != unused);
        Ok(format!("rs.chunk_count({}, {step})", crate::exprs::in_parentheses(&count).unwrap_or(&count)))
    }

    /// The item at an index, through the stages before any that gives several.
    fn item_at(&mut self, pipe: &Pipe<'tcx>, at: At<'_>, skip: Target, span: Span) -> R<(String, Ty<'tcx>)> {
        let stepped = match pipe.stages.first() {
            Some(Stage::StepBy(_, step)) => Some(format!("{} * {step}", at.text)),
            _ => None,
        };
        let index = stepped.as_deref().unwrap_or(at.text);
        let from = pipe.from;
        let mut t = from;
        let mut item = match &pipe.src {
            Src::Zip(a, b) => {
                let index = At { text: index, ..at };
                let (x, _) = self.item_at(a, index, skip, span)?;
                let (y, _) = self.item_at(b, index, skip, span)?;
                format!("({x}, {y})")
            }
            _ if is_mut(from) => at.place.to_owned(),
            _ if at.whole => at.text.to_owned(),
            Src::Slice { base, lo, .. } => {
                let place = if lo.is_empty() || lo == "0" { index.to_owned() } else { format!("{lo} + {index}") };
                let texts = from.is_ref() && self.tr.adt_is(from.peel_refs(), "String");
                let text = if texts { format!("rs.text_at({base}, {place})") } else { format!("{base}[{place}]") };
                self.hold(&text, from, "x", span)?
            }
            Src::Owned { vec } => self.hold(&format!("{vec}[{index}]"), from, "x", span)?,
            Src::Range { lo, t: shown, .. } => {
                if lo == "0" && shown == "u64" {
                    if stepped.is_some() { self.temp("i", "u64", index) } else { index.to_owned() }
                } else {
                    let index = self.cast(self.tr.tcx.types.usize, from, &atom(index), span)?;
                    let text = if lo == "0" { index } else { format!("{} + {}", atom(lo), atom(&index)) };
                    self.temp("i", shown, &text)
                }
            }
            Src::Pieces { base, size, windows, exact, .. } => {
                let start = if *windows { index.to_owned() } else { format!("{} * {size}", atom(index)) };
                let end = if *windows || *exact {
                    format!("{start} + {size}")
                } else {
                    format!("rs.min_u64({start} + {size}, {base}.len())")
                };
                self.hold(&format!("{base}[{start}..{end}]"), from, "chunk", span)?
            }
            _ => return no(span, "an item by its index"),
        };
        // An index is counted here and not by the stage.
        for stages in pipe.stages.split_inclusive(|s| matches!(s, Stage::Enumerate(..))) {
            let (counts, plain) = match stages.split_last() {
                Some((Stage::Enumerate(..), before)) => (true, before),
                _ => (false, stages),
            };
            let plain: Vec<_> = plain.iter().filter(|s| !matches!(s, Stage::StepBy(..))).cloned().collect();
            let part = Pipe { src: Src::Maybe { value: String::new() }, stages: plain, item: t, from: t, live: false };
            (item, t) = self.through(&part, item, t, skip, skip, "x", span)?;
            if counts {
                item = format!("({}, {item})", at.text);
                t = Ty::new_tup(self.tr.tcx, &[self.tr.tcx.types.usize, t]);
            }
        }
        Ok((item, t))
    }

    /// Runs `body` for what the item at an index gives.
    fn at_index(
        &mut self,
        pipe: &Pipe<'tcx>,
        at: At<'_>,
        skip: Target,
        span: Span,
        body: &mut dyn FnMut(&mut Cx<'a, 'tcx>, String) -> R<()>,
    ) -> R<()> {
        let Src::Flat(outer, clo) = &pipe.src else {
            let (item, _) = self.item_at(pipe, at, skip, span)?;
            return body(self, item);
        };
        self.at_index(outer, at, skip, span, &mut |cx, item| {
            let inner = match clo {
                Some(clo) => cx.flat_inner(clo, item, outer.item, span)?,
                None => cx.item_pipe(item, outer.item, span)?,
            };
            cx.each(inner, Vec::new(), Some(skip), "x", span, &mut |cx, item| {
                let (item, _) = cx.through(pipe, item, pipe.from, skip, skip, "x", span)?;
                body(cx, item)
            })
        })
    }

    /// Statements of a task, which can't jump out of it.
    fn task<T>(&mut self, span: Span, f: impl FnOnce(&mut Self) -> R<T>) -> R<(Vec<String>, T)> {
        let loops = std::mem::take(&mut self.loops);
        let refills = std::mem::take(&mut self.refills);
        let ahead = self.ahead.take();
        let holders = std::mem::take(&mut self.holders);
        let mut done = self.buffer(f);
        if let Ok((lines, _)) = &mut done {
            self.place_holders(lines);
        }
        self.holders = holders;
        self.ahead = ahead;
        let left = self.refills.iter().any(|r| !r.1.is_empty());
        self.loops = loops;
        self.refills = refills;
        if left { no(span, "a reference to a value that is put back after a task") } else { done }
    }

    /// What a closure without parameters gives, after everything that it took out is back.
    fn apply_whole(&mut self, clo: &Clo<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let text = self.apply(clo, Vec::new(), span)?;
        let last = self.out.last().and_then(|l| l.lines().last()).unwrap_or("");
        // What was moved for good has nothing to put back.
        self.refills.retain(|r| !r.1.is_empty());
        let lent = self.tr.refers(t) && self.refills.iter().any(|r| crate::once::is_hold(&r.1));
        if self.refills.is_empty() || lent || ["return", "break", "continue"].iter().any(|k| last.starts_with(k)) {
            return Ok(text);
        }
        let text = if t.is_unit() || t.is_never() {
            if text != "()" {
                self.push(text);
            }
            "()".into()
        } else {
            let shown = self.tr.ty(t, span)?;
            let result = self.temp("result", &shown, &text);
            self.passed(&result, t)
        };
        for (_, back) in self.refills.clone() {
            self.end_places(&back);
        }
        self.put_back(0);
        Ok(text)
    }

    /// Whether every item is in one list, so that the tasks can be given the items themselves.
    fn one_list(&self, pipe: &Pipe<'tcx>) -> Option<(String, Ty<'tcx>)> {
        let mut pipe = pipe;
        while let Src::Flat(outer, _) = &pipe.src {
            pipe = outer;
        }
        if pipe.stages.iter().any(|s| matches!(s, Stage::Enumerate(..) | Stage::StepBy(..))) {
            return None;
        }
        match &pipe.src {
            Src::Slice { base, lo, hi, .. } if lo.is_empty() && hi.is_empty() => {
                Some((base.clone(), pipe.from.builtin_deref(true).unwrap_or(pipe.from)))
            }
            Src::Owned { vec } => Some((vec.clone(), pipe.from)),
            _ => None,
        }
    }

    /// The call that shares out the items: what it is given, and the parameter of the task.
    fn shared_out(&mut self, pipe: &Pipe<'tcx>, gives: bool, span: Span) -> R<Option<(String, String, String, bool)>> {
        if let Some((list, item)) = self.one_list(pipe) {
            let x = self.fresh("x");
            let shown = self.tr.ty(item, span)?;
            self.items.insert(x.clone());
            if item.is_ref() && !item.peel_refs().is_str() && !item.peel_refs().is_slice() {
                self.see_view(&x);
            }
            let call = if gives { "par_map" } else { "par_for" };
            // Blood takes no `view Vec` where it wants a slice.
            let list = if self.is_view(&list) { format!("{list}[..]") } else { list };
            return Ok(Some((format!("std.tasks.{call}({list}, "), format!("{x}: {shown}"), x, true)));
        }
        let Some(count) = self.count_of(pipe)? else { return Ok(None) };
        let count = crate::exprs::in_parentheses(&count).unwrap_or(&count);
        let i = self.fresh("i");
        self.items.insert(i.clone());
        let call = if gives { "run_workers" } else { "parallel_for" };
        Ok(Some((format!("std.tasks.{call}({count}, "), format!("{i}: u64"), i, false)))
    }

    /// The items of an iterator after its closures ran in tasks, or the iterator as it was.
    pub fn in_tasks(&mut self, pipe: Pipe<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        // A task can do less than a loop, so the loop says what is refused.
        if self.trial(|cx| cx.results(pipe.clone(), span).map(|_| ())).is_err() {
            return Ok(pipe);
        }
        self.results(pipe, span)
    }

    fn results(&mut self, pipe: Pipe<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let (mut changed, mut closures) = (0, 0);
        let Some(gives) = self.plan(&pipe, &mut changed) else { return Ok(pipe) };
        let item = pipe.item;
        if changed > 0 || !self.closures_run(&pipe, &mut closures) || closures == 0 || !self.tr.crosses_back(item) {
            return Ok(pipe);
        }
        let Some((call, param, at, whole)) = self.shared_out(&pipe, true, span)? else { return Ok(pipe) };
        let at = At { text: &at, whole, place: "" };
        self.needs.insert(TASKS);
        let shown = self.tr.ty(item, span)?;
        let tcx = self.tr.tcx;
        let (of, lines) = match gives {
            Gives::One => {
                let (mut lines, value) = self.task(span, |cx| {
                    let skip = cx.made();
                    let (x, _) = cx.item_at(&pipe, at, skip, span)?;
                    Ok(cx.passed(&x, item))
                })?;
                lines.push(value);
                (item, lines)
            }
            _ => {
                let one = gives == Gives::AtMostOne;
                let name = if one { sym::Option } else { sym::Vec };
                let of = tcx.adt_def(tcx.get_diagnostic_item(name).unwrap());
                let args: Vec<ty::GenericArg<'tcx>> =
                    if one { vec![item.into()] } else { vec![item.into(), tcx.types.unit.into()] };
                let of = Ty::new_adt(tcx, of, tcx.mk_args(&args));
                let (lines, ()) = self.task(span, |cx| {
                    let (shown, start) =
                        if one { (format!("Option<{shown}>"), ".None") } else { (format!("Vec<{shown}>"), "[]") };
                    let found = cx.temp("found", &shown, start);
                    let skip = cx.made();
                    let text = cx.enclosed("loop", vec![skip], None, None, |cx| {
                        cx.at_index(&pipe, at, skip, span, &mut |cx, x| {
                            let x = cx.passed(&x, item);
                            cx.push(if one { format!("{found} = .Some({x})") } else { format!("{found}.push({x})") });
                            Ok(())
                        })?;
                        cx.push("break");
                        Ok(())
                    })?;
                    cx.push(text);
                    let given = if one && cx.tr.is_copy(item) { found } else { format!("move {found}") };
                    cx.push(given);
                    Ok(())
                })?;
                (of, lines)
            }
        };
        let shown = match gives {
            Gives::One => shown,
            Gives::AtMostOne => format!("Option<{shown}>"),
            Gives::Many => format!("Vec<{shown}>"),
        };
        let text = task_call(&call, &param, &shown, &lines);
        let list = self.temp("done", &format!("Vec<{shown}>"), &text);
        let src = if gives != Gives::Many && self.tr.is_copy(item) {
            Src::Slice { base: list, lo: String::new(), hi: String::new(), back: false }
        } else {
            Src::Owned { vec: list }
        };
        let done = Pipe { src, stages: Vec::new(), item: of, from: of, live: false };
        Ok(match gives {
            Gives::One => done,
            Gives::AtMostOne => Pipe { stages: vec![Stage::Present(item)], item, ..done },
            Gives::Many => {
                Pipe { src: Src::Flat(Box::new(done), None), stages: Vec::new(), item, from: item, live: false }
            }
        })
    }

    fn stateful(&mut self, args: &[ExprId], keeps: Keeps, item: Ty<'tcx>, span: Span) -> R<Src<'tcx>> {
        let tasks = self.trial(|cx| cx.runs(args, keeps, item, true, span).map(|_| ())).is_ok();
        self.runs(args, keeps, item, tasks, span)
    }

    /// Closures with a state of their own. Rayon makes one wherever it splits the items, so any split is
    /// one that it could make: here one for each task, or a single one if tasks can't do it.
    fn runs(&mut self, args: &[ExprId], keeps: Keeps, item: Ty<'tcx>, tasks: bool, span: Span) -> R<Src<'tcx>> {
        let pipe = self.pipeline(args[0])?;
        let clos = [self.closure_of(args[1])?, self.closure_of(args[2])?];
        let state = self.closure_sig(&clos[0], span)?.1;
        let shown = self.tr.ty(state, span)?;
        let gives = self.tr.ty(item, span)?;
        let (mut changed, mut closures) = (0, 0);
        let every = self.plan(&pipe, &mut changed) == Some(Gives::One);
        let mut tasks = tasks && every && changed < 2 && self.closures_run(&pipe, &mut closures);
        tasks &=
            clos.iter().all(|c| self.tr.runs_in_task(c)) && (keeps == Keeps::Nothing || self.tr.crosses_back(item));
        let given = Ty::new_mut_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, state);
        let start = |cx: &mut Self| {
            let first = cx.apply(&clos[0], Vec::new(), span)?;
            let state = cx.temp(if keeps == Keeps::State { "acc" } else { "state" }, &shown, &first);
            let found = match keeps {
                Keeps::Results => cx.temp("found", &format!("Vec<{gives}>"), "[]"),
                _ => String::new(),
            };
            R::Ok((state, found))
        };
        let step = |cx: &mut Self, state: &str, found: &str, x: String| {
            if keeps == Keeps::State {
                let copy = cx.tr.is_copy(item);
                let before = if copy { state.to_owned() } else { cx.temp("before", &shown, &format!("move {state}")) };
                let text = cx.apply(&clos[1], vec![(before, item), (x, pipe.item)], span)?;
                cx.push(format!("{state} = {}", unsuffixed(&text)));
                return Ok(());
            }
            let text = cx.apply(&clos[1], vec![(state.to_owned(), given), (x, pipe.item)], span)?;
            if keeps == Keeps::Results {
                cx.push(format!("{found}.push({text})"));
            } else if text != "()" {
                cx.push(text);
            }
            Ok(())
        };
        if tasks && changed == 1 && keeps == Keeps::Nothing {
            let mut names = (String::new(), String::new());
            let begin = std::cell::RefCell::new(&mut names);
            self.change_in_tasks(
                &pipe,
                true,
                span,
                &mut |cx| {
                    **begin.borrow_mut() = start(cx)?;
                    Ok(())
                },
                &mut |cx, x| {
                    let state = begin.borrow().0.clone();
                    step(cx, &state, "", x)
                },
            )?;
            return Ok(Src::Owned { vec: String::new() });
        }
        let count = if tasks && changed == 0 { self.count_of(&pipe)? } else { None };
        let Some(count) = count else {
            let (state, found) = start(self)?;
            self.each(pipe.clone(), Vec::new(), None, "x", span, &mut |cx, x| step(cx, &state, &found, x))?;
            return Ok(match keeps {
                Keeps::State => {
                    let kept = if self.tr.is_copy(item) { state } else { format!("move {state}") };
                    Src::Owned { vec: self.temp("done", &format!("Vec<{gives}>"), &format!("[{kept}]")) }
                }
                _ => Src::Owned { vec: found },
            });
        };
        self.needs.insert(TASKS);
        let count = self.temp("count", "u64", crate::exprs::in_parentheses(&count).unwrap_or(&count));
        let run = self.temp("run", "u64", &format!("rs.run_length({count})"));
        let k = self.fresh("k");
        self.items.insert(k.clone());
        let (lines, ()) = self.task(span, |cx| {
            let (state, found) = start(cx)?;
            let skip = cx.made();
            let i = cx.fresh("i");
            cx.items.insert(i.clone());
            let head = format!("for {i} in {k} * {run}..rs.min_u64({k} * {run} + {run}, {count})");
            let text = cx.enclosed(&head, Vec::new(), Some(skip), None, |cx| {
                let at = At { text: &i, whole: false, place: "" };
                cx.at_index(&pipe, at, skip, span, &mut |cx, x| step(cx, &state, &found, x))
            })?;
            cx.push(text);
            match keeps {
                Keeps::Results => cx.push(format!("move {found}")),
                Keeps::State if cx.tr.is_copy(item) => cx.push(state),
                Keeps::State => cx.push(format!("move {state}")),
                Keeps::Nothing => {}
            }
            Ok(())
        })?;
        // Rayon makes a state for no items too.
        let tasks = match keeps {
            Keeps::State => format!("rs.max_u64(rs.chunk_count({count}, {run}), 1)"),
            _ => format!("rs.chunk_count({count}, {run})"),
        };
        let param = format!("{k}: u64");
        if keeps == Keeps::Nothing {
            self.push(task_call(&format!("std.tasks.parallel_for({tasks}, "), &param, "()", &lines));
            return Ok(Src::Owned { vec: String::new() });
        }
        let gives = if keeps == Keeps::State { gives } else { format!("Vec<{gives}>") };
        let call = task_call(&format!("std.tasks.run_workers({tasks}, "), &param, &gives, &lines);
        let done = self.temp("done", &format!("Vec<{gives}>"), &call);
        Ok(match keeps {
            Keeps::State => Src::Owned { vec: done },
            _ => {
                let of = self.tr.tcx.adt_def(self.tr.tcx.get_diagnostic_item(sym::Vec).unwrap());
                let args = self.tr.tcx.mk_args(&[item.into(), self.tr.tcx.types.unit.into()]);
                let of = Ty::new_adt(self.tr.tcx, of, args);
                let runs = Pipe { src: Src::Owned { vec: done }, stages: Vec::new(), item: of, from: of, live: false };
                Src::Flat(Box::new(runs), None)
            }
        })
    }

    /// The list that `in_tasks` made, if the items are nothing else.
    pub fn done_list(&self, pipe: &Pipe<'tcx>) -> Option<String> {
        let (Src::Slice { base: list, .. } | Src::Owned { vec: list }) = &pipe.src else { return None };
        (pipe.stages.is_empty() && list.starts_with("done")).then(|| format!("move {list}"))
    }

    /// `for_each` in tasks, if they can do it.
    fn each_in_tasks(&mut self, pipe: &Pipe<'tcx>, clo: &Clo<'tcx>, span: Span) -> R<bool> {
        let (mut changed, mut closures) = (0, 0);
        let Some(gives) = self.plan(pipe, &mut changed) else { return Ok(false) };
        if changed > 1 || !self.closures_run(pipe, &mut closures) || !self.tr.runs_in_task(clo) {
            return Ok(false);
        }
        let item = pipe.item;
        let mut run = |cx: &mut Self, x: String| {
            let text = cx.apply(clo, vec![(x, item)], span)?;
            if text != "()" {
                cx.push(text);
            }
            Ok(())
        };
        if changed == 1 {
            return self.change_in_tasks(pipe, gives == Gives::One, span, &mut |_| Ok(()), &mut run);
        }
        let Some((call, param, at, whole)) = self.shared_out(pipe, false, span)? else { return Ok(false) };
        let at = At { text: &at, whole, place: "" };
        self.needs.insert(TASKS);
        let (lines, ()) = self.task(span, |cx| {
            let skip = cx.made();
            if gives == Gives::One {
                return cx.at_index(pipe, at, skip, span, &mut run);
            }
            let text = cx.enclosed("loop", vec![skip], None, None, |cx| {
                cx.at_index(pipe, at, skip, span, &mut run)?;
                cx.push("break");
                Ok(())
            })?;
            cx.push(text);
            Ok(())
        })?;
        self.push(task_call(&call, &param, "()", &lines));
        Ok(true)
    }

    /// The same where one list is changed. Each task has a part of it for itself.
    fn change_in_tasks(
        &mut self,
        pipe: &Pipe<'tcx>,
        every: bool,
        span: Span,
        begin: &mut dyn FnMut(&mut Cx<'a, 'tcx>) -> R<()>,
        run: &mut dyn FnMut(&mut Cx<'a, 'tcx>, String) -> R<()>,
    ) -> R<bool> {
        fn changed<'p, 'tcx>(pipe: &'p Pipe<'tcx>) -> Option<&'p Pipe<'tcx>> {
            match &pipe.src {
                Src::Zip(a, b) => changed(a).or_else(|| changed(b)),
                Src::Flat(outer, _) => changed(outer),
                _ => is_mut(pipe.from).then_some(pipe),
            }
        }
        let Some(list) = changed(pipe) else { return Ok(false) };
        let of = list.from.peel_refs();
        let pieces = matches!(list.src, Src::Pieces { .. });
        let of = if pieces { of.builtin_index().unwrap() } else { of };
        let (base, lo, size) = match &list.src {
            Src::Slice { base, lo, .. } => (base.clone(), lo.clone(), None),
            Src::Pieces { base, size, .. } => (base.clone(), String::new(), Some(size.clone())),
            _ => return Ok(false),
        };
        let lone = matches!(pipe.src, Src::Slice { .. } | Src::Pieces { exact: false, .. });
        let Some(count) = self.count_of(pipe)? else { return Ok(false) };
        self.needs.insert(TASKS);
        // A list of `&mut [T]` owns its parts in Blood.
        let parts = list.from.builtin_deref(true).filter(|t| is_mut(*t)).and_then(|t| t.peel_refs().builtin_index());
        let shown = match parts.filter(|_| !pieces) {
            Some(item) => format!("Vec<{}>", self.tr.ty(item, span)?),
            None => self.tr.ty(of, span)?,
        };
        let count = self.temp("count", "u64", crate::exprs::in_parentheses(&count).unwrap_or(&count));
        let run_len = match &size {
            Some(size) => size.clone(),
            None => self.temp("run", "u64", &format!("rs.run_length({count})")),
        };
        let given = match &size {
            _ if lone && lo.is_empty() => base,
            Some(size) => {
                let end = self.temp("end", "u64", &format!("rs.min_u64({count} * {size}, {base}.len())"));
                format!("{base}[..{end}]")
            }
            None if lo.is_empty() || lo == "0" => format!("{base}[..{count}]"),
            None => format!("{base}[{lo}..{lo} + {count}]"),
        };
        let (k, part) = (self.fresh("k"), self.fresh("part"));
        self.items.insert(k.clone());
        let (lines, ()) = self.task(span, |cx| {
            begin(cx)?;
            let skip = cx.made();
            if pieces {
                let at = At { text: &k, whole: false, place: &part };
                if every {
                    return cx.at_index(pipe, at, skip, span, run);
                }
                let text = cx.enclosed("loop", vec![skip], None, None, |cx| {
                    cx.at_index(pipe, at, skip, span, run)?;
                    cx.push("break");
                    Ok(())
                })?;
                cx.push(text);
                return Ok(());
            }
            let j = cx.fresh("j");
            let place = format!("{part}[{j}]");
            let text = cx.enclosed(&format!("for {j} in 0..{part}.len()"), Vec::new(), Some(skip), None, |cx| {
                let i = cx.fresh("i");
                let (lines, ()) = cx.buffer(|cx| {
                    let at = At { text: &i, whole: false, place: &place };
                    cx.at_index(pipe, at, skip, span, run)
                })?;
                if lines.iter().any(|l| crate::iters::has_words(l, &i)) {
                    cx.push(format!("let {i}: u64 = {k} * {run_len} + {j}"));
                }
                cx.out.extend(lines);
                Ok(())
            })?;
            cx.push(text);
            Ok(())
        })?;
        let call = format!("std.tasks.par_for_chunks_mut(mut {given}, {run_len}, ");
        self.push(task_call(&call, &format!("{k}: u64, mut {part}: [{shown}]"), "()", &lines));
        Ok(true)
    }
}
