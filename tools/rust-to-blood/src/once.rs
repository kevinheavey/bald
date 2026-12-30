//! Cells that are filled once with more than a small `Copy` value.
//!
//! Blood's cells hold numbers, so such a cell has the number of a `std.hot` box. Blood lends
//! nothing from one, so a value is taken out where Rust borrows it, and goes back after the last
//! statement that can refer to it. No other code may look into the same cell meanwhile: that
//! would end the program, so code that could is refused. A function that returns a reference
//! out of a cell is written out where it is called.
use crate::exprs::{Cx, Target, braces};
use crate::once_refs::path;
use crate::tr::{R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

const BACK: &str = "rs.Held.back(mut ";

pub fn is_hold(line: &str) -> bool {
    line.starts_with(BACK)
}

fn holds(line: &str) -> Option<&str> {
    if is_hold(line) { Some(holder(line)) } else { crate::ref_cells::lent_name(line) }
}

/// The variable of a statement that puts a value back.
fn holder(line: &str) -> &str {
    line.trim_start_matches(BACK).trim_end_matches(')')
}

impl<'tcx> Tr<'tcx> {
    /// `T` of a cell that is filled once, if Blood's cells don't take it.
    pub fn boxed_once(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.once_of(t).filter(|&inner| !self.by_value(inner) || inner.is_ref() || self.holds_view(inner))
    }

    /// Whether such a cell, or a lock that is one, is in a value itself, or in a part of it.
    pub fn has_boxed_once(&self, t: Ty<'tcx>) -> bool {
        self.part_boxed_once(t, &mut Vec::new())
    }

    fn part_boxed_once(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> bool {
        if seen.contains(&t) {
            return false;
        }
        seen.push(t);
        self.boxed_once(t).is_some()
            || self.cell_lock(t).is_some()
            || match t.kind() {
                ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.part_boxed_once(*t, seen),
                ty::Tuple(ts) => ts.iter().any(|t| self.part_boxed_once(t, seen)),
                ty::Adt(def, args) if def.did().is_local() => self.kept_fields(*def).any(|f| {
                    let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.part_boxed_once(field, seen)
                }),
                ty::Adt(_, args) => args.types().any(|t| self.part_boxed_once(t, seen)),
                _ => false,
            }
    }

    pub fn once_type(&mut self, t: Ty<'tcx>, inner: Ty<'tcx>, span: Span) -> R<String> {
        if self.dropped(inner) != crate::host::Dropped::Never {
            let mut locks = Vec::new();
            self.locks_in(inner, &mut Vec::new(), &mut locks);
            self.wanted.extend(locks);
            return no(span, format!("a cell that is filled once with a value that must be dropped: `{t}`"));
        }
        Ok(format!("rs.Once<{}>", self.boxed_kind(inner, span)?))
    }

    /// Whether a call borrows what a cell holds.
    fn borrows_once(&self, def: DefId) -> bool {
        let tcx = self.tcx;
        let Some(parent) = tcx.opt_parent(def).filter(|&p| tcx.def_kind(p) == DefKind::Impl { of_trait: false }) else {
            return false;
        };
        let ty::Adt(owner, _) = tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind() else { return false };
        matches!(self.path(owner.did()).as_str(), "std::cell::OnceCell" | "std::sync::OnceLock")
            && matches!(tcx.item_name(def).as_str(), "get" | "get_or_init" | "wait")
    }

    /// Look at the body of a function and those of the closures in it.
    pub fn each_body(&self, def: DefId, f: &mut dyn FnMut(&Thir<'tcx>)) {
        let Some(id) = def.as_local() else { return };
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return;
        }
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return };
        let thir = thir.borrow();
        f(&thir);
        for e in &thir.exprs {
            if let ExprKind::Closure(c) = &e.kind {
                self.each_body(c.closure_id.to_def_id(), f);
            }
        }
    }

    /// Whether a function may return a reference to what such a cell holds.
    pub fn lends_once(&mut self, def: DefId) -> bool {
        if let Some(&known) = self.once_lent.get(&def) {
            return known;
        }
        self.once_lent.insert(def, false);
        if def.as_local().is_none() || !matches!(self.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let output = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder().output();
        // One that is a number or the like is a copy.
        let small = |t: Ty<'tcx>| t.is_ref() && (t.peel_refs().is_scalar());
        let refers = |t: Ty<'tcx>| {
            // What is given for a type parameter can refer to something.
            t.is_ref() && !small(t) || t.is_adt() && self.may_refer(t) || matches!(t.kind(), ty::Param(_))
        };
        if !output.walk().any(|a| a.as_type().is_some_and(refers)) {
            return false;
        }
        let mut called = Vec::new();
        let env = ty::TypingEnv::post_analysis(self.tcx, def);
        self.each_body(def, &mut |thir| {
            for e in &thir.exprs {
                if let ExprKind::Call { ty, args, .. } = &e.kind
                    && let ty::FnDef(callee, generic) = *ty.kind()
                {
                    let of = args.first().map(|&a| thir[a].ty.peel_refs());
                    let shared = of.is_some_and(|t| self.is_shared_map(t));
                    // `Deref::deref` is the one of the type.
                    let found = ty::Instance::try_resolve(self.tcx, env, callee, generic.skip_binder());
                    let found = found.ok().flatten().map_or(callee, |f| f.def_id());
                    called.push((found, e.ty, shared));
                    // `.map(Self::get)`
                    for &arg in args.iter() {
                        if let ty::FnDef(passed, _) = *thir[arg].ty.kind() {
                            called.push((passed, e.ty, false));
                        }
                    }
                }
            }
        });
        let known = called.into_iter().any(|(callee, given, shared)| {
            if shared && self.path(callee).ends_with("deref") {
                self.map_lent.insert(def);
                return true;
            }
            if self.lends_seeded(callee) {
                return self.may_refer(given);
            }
            if self.borrows_once(callee) {
                let of = given.walk().filter_map(|a| a.as_type()).find(|t| t.is_ref());
                return of.is_some_and(|t| !t.peel_refs().is_scalar());
            }
            let lends = self.lends_once(callee);
            if self.map_lent.contains(&callee) {
                self.map_lent.insert(def);
            }
            lends
        });
        self.once_lent.insert(def, known);
        known
    }

    fn may_refer(&self, t: Ty<'tcx>) -> bool {
        t.walk().any(|a| a.as_region().is_some())
    }

    /// A text without the arguments that the functions there do nothing with.
    fn without_unused(&self, text: &str) -> String {
        let mut out = text.to_owned();
        let called: BTreeSet<&str> = words(text).collect();
        for f in self.fns.iter().filter(|f| called.contains(f.name.as_str())) {
            let Some((_, params)) = f.head.split_once(&format!("fn {}(", f.name)) else { continue };
            let names = split_args(params).into_iter().map(|p| p.split(": ").next().unwrap().to_owned());
            let unused: Vec<bool> = names.map(|name| !words(&f.body).any(|w| root(w) == name)).collect();
            let call = format!("{}(", f.name);
            let mut at = 0;
            while let Some(found) = out[at..].find(&call) {
                at += found + call.len();
                let args = split_args(&out[at..]);
                let end = at + args.iter().map(|a| a.len()).sum::<usize>() + args.len() - 1;
                let kept: Vec<&str> = (args.iter().zip(&unused)).filter(|(_, u)| !**u).map(|(a, _)| *a).collect();
                if args.len() == unused.len() {
                    out = format!("{}{}{}", &out[..at], kept.join(","), &out[end..]);
                }
            }
        }
        out
    }

    /// The functions named in the closures that this function is given, through all its callers. A caller
    /// whose text doesn't show what it gives stands for all that it calls.
    fn given_to<'a>(&'a self, name: &'a str) -> BTreeSet<&'a str> {
        let (mut found, mut from, mut at) = (BTreeSet::new(), vec![name], 0);
        while let Some(&name) = from.get(at) {
            at += 1;
            for g in self.fns.iter().filter(|g| g.calls.contains(name)) {
                let mut shown = 0;
                for (start, _) in g.body.match_indices(name) {
                    let before = g.body[..start].chars().next_back();
                    let after = &g.body[start + name.len()..];
                    if before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.') || !after.starts_with('(') {
                        continue;
                    }
                    let args = split_args(&after[1..]);
                    // A closure in a variable is written elsewhere.
                    let kept = |w: &str| {
                        ["fn(", "("].iter().any(|t| g.body.contains(&format!("let {w}: {t}")))
                            || g.body.contains(&format!("let {w} = {{"))
                    };
                    shown += usize::from(!args.is_empty() && !args.iter().any(|arg| words(arg).any(kept)));
                    for arg in args {
                        found.extend(words(arg).filter(|w| g.calls.contains(*w)));
                        // Its own closure comes from its callers.
                        if words(arg).any(|w| is_closure(&g.head, w)) && !from.contains(&g.name.as_str()) {
                            from.push(&g.name);
                        }
                    }
                }
                if shown != words(&g.body).filter(|w| *w == name).count() {
                    found.insert(g.name.as_str());
                }
            }
        }
        found
    }

    /// Refuse a function that calls, while it has a value out of a cell, what could look into a
    /// cell with the same type of value. The generated text shows both.
    pub fn check_held(&mut self) {
        let mut found = Vec::new();
        for f in &self.fns {
            let taken = ["rs.hold<", "rs.held<", "rs.hold_beside<"].map(|call| f.body.match_indices(call));
            for (at, call) in taken.into_iter().flatten() {
                // `rs.hold<T>(mut name, cell)`, or `let name = rs.held<T>(cell)`.
                let (kind, given) = f.body[at..].split_once(">(").unwrap();
                let name = match given.strip_prefix("mut ") {
                    Some(given) => given.split(',').next().unwrap(),
                    None => f.body[..at].trim_end_matches(" = ").rsplit(' ').next().unwrap(),
                };
                let kind = &kind[call.len()..];
                let end = f.body.rfind(&format!("{BACK}{name})"));
                let end = end.or_else(|| f.body.rfind(&crate::ref_cells::back(name))).unwrap_or(f.body.len());
                let span = given.get(..end.saturating_sub(f.body.len() - given.len())).unwrap_or("");
                let mut seen: BTreeSet<&str> = words(span).filter(|w| f.calls.contains(*w)).collect();
                // A closure that is given to it comes from a caller.
                if words(&self.without_unused(span)).any(|w| is_closure(&f.head, w)) {
                    seen.extend(self.given_to(&f.name));
                }
                let marks = ["hold", "held", "hold_beside"].map(|call| format!("rs.{call}<{kind}>("));
                loop {
                    let known = seen.len();
                    let more = self.fns.iter().filter(|g| seen.contains(g.name.as_str()));
                    let more: Vec<&str> = more.flat_map(|g| g.calls.iter().map(String::as_str)).collect();
                    seen.extend(more);
                    if seen.len() == known {
                        break;
                    }
                }
                if self.fns.iter().any(|g| seen.contains(g.name.as_str()) && marks.iter().any(|m| g.body.contains(m))) {
                    found.push((f.name.clone(), kind.to_owned()));
                }
            }
        }
        for (name, kind) in found {
            if self.failed.insert(name.clone()) {
                let def = self.instance_def(&name);
                let span = def.map_or(rustc_span::DUMMY_SP, |d| self.tcx.def_span(d));
                let message = "calls that may look into a cell whose value is in use";
                self.errors.push((span, format!("{message}: `{kind}`")));
            }
        }
        self.fns.retain(|f| !self.failed.contains(&f.name));
        self.drop_failed();
    }
}

/// Whether a function has this parameter, which is a function itself.
fn is_closure(head: &str, name: &str) -> bool {
    head.contains(&format!("{name}: (")) || head.contains(&format!("{name}: fn("))
}

/// The variable of a path.
fn root(path: &str) -> &str {
    path.split('.').next().unwrap()
}

/// What stands between the commas up to the parenthesis that closes this list.
fn split_args(text: &str) -> Vec<&str> {
    let (mut parts, mut from, mut depth) = (Vec::new(), 0, 0);
    let mut quoted = false;
    let mut before = ' ';
    for (at, c) in text.char_indices() {
        match c {
            '"' if before != '\\' => quoted = !quoted,
            _ if quoted => {}
            '(' | '[' | '{' => depth += 1,
            ')' if depth == 0 => {
                parts.push(&text[from..at]);
                return parts;
            }
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&text[from..at]);
                from = at + 1;
            }
            _ => {}
        }
        before = if before == '\\' { ' ' } else { c };
    }
    Vec::new()
}

pub fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.').filter(|w| !w.is_empty())
}

/// Whether a text is a variable or fields of one.
pub fn is_plain(text: &str) -> bool {
    text.starts_with(|c: char| c.is_alphabetic() || c == '_')
        && text.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.')
}

/// Whether two places are different fields of one value.
fn apart(a: &str, b: &str) -> bool {
    let (mut a, mut b) = (a.split('.'), b.split('.'));
    a.next() == b.next() && a.zip(b).any(|(a, b)| a != b)
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The place of a cell without the views on the way to it, if none of its variables changes.
    fn origin(&self, cell: &str) -> Option<String> {
        let mut cell = cell.to_owned();
        while is_plain(&cell) {
            let (root, rest) = cell.split_once('.').unwrap_or((&cell, ""));
            if !self.fixed.contains(root) && !self.cell_roots.contains(root) {
                return None;
            }
            let Some(of) = self.viewed.get(root) else { return Some(cell) };
            cell = format!("{of}.{rest}");
        }
        None
    }

    /// The variable that has the value of this cell out already, with whether the cell is full
    /// surely, and those of other cells that may be this one.
    fn holds_near(&self, cell: &str, shown: &str) -> (Option<(String, bool)>, Vec<String>) {
        let origin = self.origin(cell);
        let (mut known, mut others) = (None, Vec::new());
        for (name, of, kind, sure) in &self.holds {
            if kind != shown || !self.refills.iter().any(|r| holds(&r.1) == Some(name)) {
                continue;
            }
            let other = self.origin(of);
            if let (Some(a), Some(b)) = (&origin, &other)
                && apart(a, b)
            {
                continue;
            }
            if of == cell || origin.is_some() && origin == other {
                known = known.or(Some((name.clone(), *sure)));
            } else {
                others.push(name.clone());
            }
        }
        (known, others)
    }

    /// The variable to look at for a value that `take_held` gave, if it is in another one.
    pub fn beside(&self, name: &str) -> Option<String> {
        let (_, of, kind, _) = self.holds.iter().find(|h| h.0 == name)?;
        self.holds_near(of, kind).1.pop()
    }

    /// A view of the value that is out of its cell, which is full.
    pub fn view_held(&self, name: &str) -> String {
        match self.beside(name) {
            Some(other) => format!("rs.Held.either({name}, {other})"),
            None => format!("{name}.view()"),
        }
    }

    /// Take the value out of a cell, if it has one, into a variable that puts it back.
    pub fn take_held(&mut self, cell: &str, inner: Ty<'tcx>, full: bool, brief: bool, span: Span) -> R<String> {
        if self.reading {
            return no(span, "a cell that is filled once in a lookup that is done twice");
        }
        let shown = self.tr.boxed_kind(inner, span)?;
        let (known, others) = self.holds_near(cell, &shown);
        if others.len() > 1 {
            return no(span, format!("three cells whose values are in use at once: `{inner}`"));
        }
        // The other cell may be this one, whose value is out then.
        let hold = |name: &str| match others.first() {
            Some(other) => format!("rs.hold_beside<{shown}>(mut {name}, {cell}, {other})"),
            None => format!("rs.hold<{shown}>(mut {name}, {cell})"),
        };
        if let Some((name, sure)) = known {
            // A variable may refer to another cell by now.
            let root = cell.split(['.', '[']).next().unwrap();
            let stays = self.fixed.contains(root) || self.cell_roots.contains(root) && !cell.contains('[');
            if !sure || !stays || !self.sure_at.get(&name).is_some_and(|at| self.nest.starts_with(at)) {
                self.push(hold(&name));
            }
            return Ok(name);
        }
        let name = self.fresh("held");
        self.holders.push(format!("let {name}: rs.Held<{shown}> = rs.Held.none<{shown}>()"));
        self.push(hold(&name));
        self.holds.push((name.clone(), cell.to_owned(), shown, full));
        self.sure_at.insert(name.clone(), self.nest.clone());
        let back = if brief { crate::ref_cells::back(&name) } else { format!("{BACK}{name})") };
        self.found_in.insert(back.clone(), Vec::new());
        self.refills.push((self.loops.len(), back));
        Ok(name)
    }

    /// The statements of this buffer run whenever those here do, and so do its holds.
    pub fn always_run(&mut self, part: u32) {
        for at in self.sure_at.values_mut() {
            if at.len() == self.nest.len() + 1 && at.last() == Some(&part) {
                at.pop();
            }
        }
    }

    /// The place of a cell, which no statement after this changes.
    pub fn cell_place(&mut self, e: ExprId, span: Span) -> R<String> {
        let mut of = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[of].kind {
            of = self.peel(*arg);
        }
        let given = match &self.thir[of].kind {
            // `self.cell()`, which only names a field.
            ExprKind::Call { fun, args, .. } if args.len() == 1 && self.is_field_path(args[0]) => {
                self.field_of_deref(*fun, args[0], span)?
            }
            _ => None,
        };
        let place = match given {
            Some(place) => place,
            None => self.place(e)?,
        };
        if path(&self.thir, e).is_some_and(|(var, _)| !self.is_mutable(var)) {
            self.cell_roots.insert(place.split(['.', '[']).next().unwrap().to_owned());
        }
        if place.ends_with(')') || place.contains('{') {
            return no(span, "a cell that is filled once and is no place");
        }
        self.settled_place(&place)
    }

    /// A view of what a cell holds. If `brief`, the value goes back at the end of the statement.
    pub fn held_view(&mut self, cell: &str, inner: Ty<'tcx>, brief: bool, span: Span) -> R<String> {
        let name = self.take_held(cell, inner, true, brief, span)?;
        if self.tr.owns_copy(inner) {
            return self.lent_out(&name, inner, true, span);
        }
        let shown = self.tr.ty(inner, span)?;
        let found = self.temp("found", &format!("view {shown}"), &self.view_held(&name));
        self.fixed.insert(found.clone());
        Ok(found)
    }

    /// The code that fills an empty cell. `first` runs the function for its value.
    fn fill_cell(&mut self, cell: &str, kind: &str, fill: &str, first: impl FnOnce(&mut Self) -> R<String>) -> R<()> {
        let (mut lines, value) = self.buffer(|cx| {
            let open = cx.refills.len();
            let value = first(cx)?;
            if cx.refills.len() == open {
                return Ok(value);
            }
            if !cx.refills[open..].iter().all(|r| is_hold(&r.1)) {
                return no(rustc_span::DUMMY_SP, "a cell filled with something that is taken out of a place");
            }
            // The value refers to nothing in the other cells, which go back first.
            let value = cx.temp("value", kind, &value);
            cx.put_back(open);
            Ok(format!("move {value}"))
        })?;
        lines.push(fill.replace("{}", &value));
        self.push(format!("if !rs.Once.is_full({cell}) {}", braces(&lines)));
        Ok(())
    }

    /// The library's methods of a cell with a box, `cell` being its place for those that borrow it.
    pub fn boxed_once_call(&mut self, method: &str, args: &[ExprId], inner: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let shown = self.tr.boxed_kind(inner, span)?;
        Ok(Some(match method {
            "into_inner" | "take" if self.tr.owns_copy(inner) => {
                return no(span, format!("`{method}` of a cell that is filled once: `{inner}`"));
            }
            "new" => format!("rs.Once.new<{shown}>()"),
            "into_inner" => format!("rs.Once.into_inner<{shown}>({})", self.val(args[0])?),
            "take" => {
                let cell = self.mut_place(args[0])?;
                format!("rs.Once.take<{shown}>(mut {})", cell.trim_start_matches("mut "))
            }
            "get" | "set" | "get_or_init" | "wait" => {
                let cell = self.cell_place(args[0], span)?;
                return self.with_cell(method, cell, &args[1..], inner, span).map(Some);
            }
            _ => return no(span, format!("`{method}` of a cell that is filled once: `{inner}`")),
        }))
    }

    fn with_cell(&mut self, method: &str, cell: String, args: &[ExprId], inner: Ty<'tcx>, span: Span) -> R<String> {
        if self.open_cells.contains(&cell) {
            return self.open_cell_call(method, &cell, args, inner, span);
        }
        let shown = self.tr.boxed_kind(inner, span)?;
        Ok(match method {
            "get" => {
                let name = self.take_held(&cell, inner, false, false, span)?;
                if self.tr.owns_copy(inner) {
                    return self.lent_out(&name, inner, false, span);
                }
                self.temp(
                    "found",
                    &format!("Option<view {shown}>"),
                    &match self.beside(&name) {
                        Some(other) => format!("rs.Held.look_either({name}, {other})"),
                        None => format!("{name}.look()"),
                    },
                )
            }
            "set" if self.tr.owns_copy(inner) => {
                let value = self.val(args[0])?;
                self.set_copy(&cell, &value, inner, span)?
            }
            "set" => format!("rs.Once.set<{shown}>({cell}, {})", self.val(args[0])?),
            "wait" => {
                self.push(format!("if !rs.Once.is_full({cell}) {{ rs.never_set<()>() }}"));
                self.held_view(&cell, inner, false, span)?
            }
            _ => {
                let clo = self.closure_of(args[0])?;
                self.fill_and_look(&cell, inner, span, |cx| cx.apply(&clo, Vec::new(), span))?
            }
        })
    }

    /// `get_or_init` of a cell with a box.
    pub fn fill_and_look(
        &mut self,
        cell: &str,
        inner: Ty<'tcx>,
        span: Span,
        first: impl FnOnce(&mut Self) -> R<String>,
    ) -> R<String> {
        let shown = self.tr.boxed_kind(inner, span)?;
        let fill = format!("rs.Once.fill<{shown}>({cell}, {{}})");
        self.fill_cell(cell, &shown, &fill, |cx| {
            let value = first(cx)?;
            cx.keep_value(&value, inner, span)
        })?;
        self.held_view(cell, inner, false, span)
    }

    /// Take the holds from the refills since `open` that outlive the block there. A block that a
    /// `return` with a reference leaves puts them back on its other ways out.
    pub fn outliving(&mut self, open: usize, lasting: bool, left: bool) -> Vec<(usize, String)> {
        let mut kept = Vec::new();
        for (depth, line) in self.refills.split_off(open) {
            let leaving = is_hold(&line) && self.leaving.contains(&line);
            if leaving && !lasting && !left {
                self.sure_at.remove(holder(&line));
                self.push(line.clone());
            }
            if leaving || lasting && is_hold(&line) {
                kept.push((depth, line));
            } else {
                self.refills.push((depth, line));
            }
        }
        kept
    }

    /// Whether a jump takes a reference with it that may be into a value that is held.
    pub fn takes_held(&self, target: Target, value: bool, valued: Option<&str>, span: Span) -> R<bool> {
        if !value || !self.refills.iter().any(|r| is_hold(&r.1)) {
            return Ok(false);
        }
        if matches!(target, Target::Return(_)) {
            return Ok(self.output().is_some_and(|t| self.tr.refers(t)));
        }
        if valued.is_some_and(|t| t.contains("view ") || t.contains('[')) {
            return no(span, "a loop whose value refers to what a cell holds");
        }
        Ok(false)
    }

    /// The variables for held values, before the lines that use them. One that is filled by a
    /// statement of its own is made there.
    pub fn place_holders(&mut self, lines: &mut Vec<String>) {
        for line in std::mem::take(&mut self.holders).into_iter().rev() {
            let name = line.trim_start_matches("let ").split(':').next().unwrap().to_owned();
            let given = format!(">(mut {name}, ");
            let first = lines.iter().position(|l| words(l).any(|w| w == name || w.starts_with(&format!("{name}."))));
            match first {
                Some(at) if lines[at].starts_with("rs.hold<") && lines[at].contains(&given) => {
                    lines[at] = format!(
                        "let {name} = {}",
                        lines[at].replacen("rs.hold<", "rs.held<", 1).replacen(&given, ">(", 1)
                    );
                }
                Some(_) => lines.insert(0, line),
                None => {}
            }
        }
    }

    /// The variables of a closure that Blood runs are its own, and what they hold goes back in it.
    pub fn within_closure(&mut self, f: impl FnOnce(&mut Self) -> R<(String, Ty<'tcx>)>) -> R<String> {
        let (holders, at) = (std::mem::take(&mut self.holders), self.out.len());
        let done = f(self).and_then(|(text, output)| {
            if self.refills.is_empty()
                || self.tr.refers(output)
                || !self.refills.iter().all(|r| holds(&r.1).is_some() || crate::locks::guard_in(&r.1).is_some())
            {
                return Ok(text);
            }
            let shown = self.tr.ty(output, rustc_span::DUMMY_SP)?;
            let result = self.temp("result", &shown, &text);
            self.put_back(0);
            Ok(self.passed(&result, output))
        });
        let mut own = self.out.split_off(at);
        self.place_holders(&mut own);
        self.out.extend(own);
        self.holders = holders;
        done
    }

    pub fn wants_expansion(&mut self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        self.tr.refers(sig.output()) && self.tr.lends_once(def)
    }
}
