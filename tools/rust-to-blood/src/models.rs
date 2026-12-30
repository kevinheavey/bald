//! Calls into Rust's std, by name. One without a model here is refused.
use crate::exprs::{Clo, Cx, Env, atom, braces, is_literal};
use crate::iters::negated;
use crate::paths::Named;
use crate::tr::{FnOut, R, no, quote, unsuffixed};
use rustc_hir::def::DefKind;
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::def_id::DefId;
use rustc_span::{Span, sym};
use std::collections::{BTreeSet, HashSet};

/// What a `str` method searches for.
enum Needle {
    Text(String),
    Test(String),
}

fn is_mut(t: Ty<'_>) -> bool {
    t.ref_mutability() == Some(ty::Mutability::Mut)
}

/// The header of a `match` on this text.
fn on(text: &str) -> String {
    if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text.to_owned() }
}

fn extend(bytes: bool, to: &str, items: &str) -> String {
    let read = items.strip_prefix("move ").unwrap_or(items);
    if bytes { format!("{to}.push_bytes({read})") } else { format!("rs.extend(mut {to}, {items})") }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// `push_bytes` takes a list, but no view of one.
    fn sliced(&self, bytes: bool, text: &str) -> String {
        if bytes && self.is_view(text) { format!("{text}[..]") } else { text.to_owned() }
    }

    /// `Type::method`, `Trait::method` or `module::function`.
    pub fn std_name(&self, def: DefId) -> String {
        let tcx = self.tr.tcx;
        let item = tcx.item_name(def);
        let Some(parent) = tcx.opt_parent(def) else { return item.to_string() };
        let owner = match tcx.def_kind(parent) {
            DefKind::Impl { of_trait: true } => {
                tcx.item_name(tcx.impl_trait_ref(parent).skip_binder().def_id).to_string()
            }
            DefKind::Impl { .. } => match tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind() {
                ty::Adt(def, _) => tcx.item_name(def.did()).to_string(),
                ty::Slice(_) => "slice".into(),
                ty::Array(..) => "array".into(),
                ty::Str => "str".into(),
                ty::Int(_) | ty::Uint(_) => "int".into(),
                ty::Float(_) => "float".into(),
                ty::Char => "char".into(),
                ty::Bool => "bool".into(),
                other => format!("{other:?}"),
            },
            // `iter::repeat_n` is defined in a private module of its own.
            _ if self.tr.path(def).contains("::iter::") && tcx.def_kind(parent) == DefKind::Mod => "iter".into(),
            _ => tcx.opt_item_name(parent).map_or(String::new(), |n| n.to_string()),
        };
        format!("{owner}::{item}")
    }

    fn fn_path(&self, fun: ExprId) -> Option<(DefId, GenericArgsRef<'tcx>, String)> {
        let ty::FnDef(def, args) = *self.et(fun).kind() else { return None };
        // One of Bald's can have the name of one of these.
        let name = if def.is_local() { String::new() } else { self.std_name(def) };
        Some((def, args.no_bound_vars().unwrap(), name))
    }

    pub fn std_const(&mut self, def: DefId, _: GenericArgsRef<'tcx>, t: Ty<'tcx>) -> Option<String> {
        // The number of a variant has no name.
        if def.is_local() || self.is_wide(t) || self.tr.tcx.opt_item_name(def).is_none() {
            return None;
        }
        let name = self.std_name(def);
        if self.tr.adt_is(t, "NonZero") && matches!(generic_first(t).kind(), ty::Uint(_)) && name == "NonZero::MIN" {
            return Some(self.tr.scalar(generic_first(t), 1));
        }
        let int = matches!(t.kind(), ty::Int(_) | ty::Uint(_)).then(|| self.int_name(t)).flatten()?;
        match name.as_str() {
            "int::MAX" => Some(format!("std.{int}.MAX")),
            "int::MIN" if int.starts_with('i') => Some(format!("std.{int}.MIN")),
            _ => None,
        }
    }

    // `&mut` into containers

    pub fn lookup_call(&self, e: ExprId) -> Option<(String, Vec<ExprId>)> {
        let inner = self.peel(e);
        let ExprKind::Call { fun, args, .. } = &self.thir[inner].kind else { return None };
        let (_, _, name) = self.fn_path(*fun)?;
        Some((name, args.to_vec()))
    }

    /// Whether a size is a capacity, or the larger or smaller of such and others.
    fn is_size(&self, e: ExprId) -> bool {
        match self.lookup_call(e) {
            Some((name, _)) if name == "Vec::capacity" || name == "String::capacity" => true,
            Some((name, args)) if name == "Ord::max" || name == "Ord::min" => {
                args.iter().any(|&a| self.is_size(a)) && args.iter().all(|&a| self.is_size(a) || !self.sees_capacity(a))
            }
            _ => false,
        }
    }

    fn sees_capacity(&self, e: ExprId) -> bool {
        let there = self.thir[self.peel(e)].span;
        self.thir.exprs.iter_enumerated().any(|(at, x)| {
            there.contains(x.span) && self.lookup_call(at).is_some_and(|(name, _)| name.ends_with("::capacity"))
        })
    }

    /// Whether this makes an `Option<&mut T>` from a container.
    pub fn is_mut_lookup(&self, e: ExprId) -> bool {
        if self.split_end(e).is_some() || self.end_of_found(e).is_some() || self.perhaps_found(e).is_some() {
            return true;
        }
        let ty::Adt(_, args) = self.et(e).kind() else { return false };
        self.tr.adt_is(self.et(e), "Option")
            && args.type_at(0).ref_mutability() == Some(ty::Mutability::Mut)
            && (self.is_split_off(e)
                || self.is_search(e)
                || matches!(self.lookup_call(e), Some((name, _)) if matches!(name.as_str(), "slice::get_mut" | "slice::first_mut" | "slice::last_mut" | "slice::first_chunk_mut" | "HashMap::get_mut" | "BTreeMap::get_mut" | "HashTable::find_mut")))
    }

    /// The condition under which a lookup finds something, and its place.
    pub fn mut_lookup(&mut self, e: ExprId) -> R<Option<(String, String)>> {
        if let Some(found) = self.perhaps_found(e) {
            return Ok(Some(found));
        }
        if let Some(first) = self.chunk_within(e) {
            let Some((cond, base)) = self.mut_lookup(first)? else { unreachable!() };
            return self.lent_chunk(e, &base, &cond, self.span(e)).map(Some);
        }
        if let Some((of, end)) = self.end_of_found(e) {
            return self.found_end(of, &end, self.span(e)).map(Some);
        }
        if let Some(("Iterator::last", args)) = self.lookup_call(e).as_ref().map(|(n, a)| (n.as_str(), a))
            && let Some((made, of)) = self.lookup_call(args[0])
            && made == "slice::iter_mut"
        {
            let base = self.mut_place(of[0])?;
            let base = self.settled_place(&base)?;
            return Ok(Some((format!("{base}.len() > 0"), format!("{base}[{base}.len() - 1]"))));
        }
        if let Some(end) = self.split_end(e) {
            let base = self.mut_place(self.lookup_call(e).unwrap().1[0])?;
            let base = self.settled_place(&base)?;
            return Ok(Some((format!("{base}.len() > 0"), format!("{base}{end}"))));
        }
        if !self.is_mut_lookup(e) {
            return if self.is_local_lookup(e) { self.local_lookup(e).map(Some) } else { Ok(None) };
        }
        let span = self.span(e);
        if self.is_split_off(e) {
            return self.split_off(e, span).map(Some);
        }
        if self.is_search(e) {
            return self.sought_place(e, span).map(Some);
        }
        let (name, args) = self.lookup_call(e).unwrap();
        if name == "BTreeMap::get_mut" {
            return self.tree_value(&args, span).map(Some);
        }
        if name == "HashMap::get_mut" {
            return self.map_value(&args, span).map(Some);
        }
        if name == "HashTable::find_mut" {
            return self.table_lookup(&args, span).map(Some);
        }
        let base = self.mut_place(args[0])?;
        let base = self.settled_place(&base)?;
        Ok(Some(match name.as_str() {
            "slice::get_mut" => {
                if !self.et(args[1]).is_usize() {
                    let (low, high) = self.bounds(args[1], span)?;
                    let low = if is_literal(&low) || low.is_empty() { low } else { self.temp("low", "u64", &low) };
                    let high = if high.is_empty() {
                        format!("{base}.len()")
                    } else if is_literal(&high) {
                        high
                    } else {
                        self.temp("high", "u64", &high)
                    };
                    let low = if low.is_empty() { "0".to_owned() } else { low };
                    return Ok(Some((
                        in_range(&low, &high, &format!("{base}.len()")),
                        format!("{base}[{low}..{high}]"),
                    )));
                }
                let index = self.val(args[1])?;
                let index = if is_literal(&index) || self.is_path(&index) && !index.contains(['.', '[']) {
                    unsuffixed(&index)
                } else {
                    self.temp("at", "u64", &index)
                };
                (format!("{index} < {base}.len()"), format!("{base}[{index}]"))
            }
            "slice::first_chunk_mut" => self.lent_chunk(e, &base, "", span)?,
            "slice::first_mut" => (format!("{base}.len() > 0"), format!("{base}[0]")),
            "slice::last_mut" => (format!("{base}.len() > 0"), format!("{base}[{base}.len() - 1]")),
            _ => unreachable!(),
        }))
    }

    /// Whether this calls something that returns an iterator.
    fn makes_iterator(&self, e: ExprId) -> bool {
        self.tr.is_iterator(self.et(e)) && matches!(self.thir[self.peel(e)].kind, ExprKind::Call { .. })
    }

    /// `x` in `x.as_mut()`.
    pub fn as_mut_arg(&self, e: ExprId) -> Option<ExprId> {
        match self.lookup_call(e) {
            Some((name, args)) if name == "Option::as_mut" || name == "Result::as_mut" => Some(args[0]),
            _ => None,
        }
    }

    /// Whether a closure panics, for `catch_unwind(f).is_err()`. It runs in a child process, so it may change nothing.
    fn traps(&mut self, e: ExprId, span: Span) -> R<String> {
        let (_, args) = self.lookup_call(self.borrowed_arg(e)).unwrap();
        let clo = self.closure_of(args[0])?;
        if let Clo::Inline { def, .. } = &clo {
            for capture in self.tr.tcx.closure_captures(*def) {
                let t = self.mono(capture.place.ty());
                let changed = capture.info.capture_kind == ty::UpvarCapture::ByRef(ty::BorrowKind::Mutable)
                    || capture.info.capture_kind == ty::UpvarCapture::ByRef(ty::BorrowKind::UniqueImmutable)
                    || t.ref_mutability() == Some(ty::Mutability::Mut)
                    || !t.peel_refs().is_freeze(self.tr.tcx, self.tr.env());
                if changed {
                    return no(span, "`catch_unwind` of a closure that can change something outside it");
                }
            }
        }
        let outer = std::mem::take(&mut self.calls);
        let done = self.buffer(|cx| cx.apply_apart(&clo, Vec::new(), span));
        self.tr.trapped.push((span, self.calls.clone()));
        self.calls.extend(outer);
        let (mut lines, value) = done?;
        if value != "()" {
            lines.push(format!("let _ = {value}"));
        }
        self.needs.insert("std.test.TrapChild");
        Ok(format!("rs.traps({{ => {} }})", braces(&lines)))
    }

    fn is_catch(&self, e: ExprId) -> bool {
        self.lookup_call(self.borrowed_arg(e)).is_some_and(|(name, _)| name == "panic::catch_unwind")
    }

    /// The place that a call returning `&mut` refers to.
    pub fn mut_call(&mut self, fun: ExprId, args: &[ExprId], span: Span) -> R<Option<String>> {
        let Some((def, generic, name)) = self.fn_path(fun) else { return Ok(None) };
        if let Some(place) = self.command_step(&name, args, span)? {
            return Ok(Some(place));
        }
        if name == "Atomic::get_mut" {
            return self.atomic_place(args[0], span).map(Some);
        }
        if let Some(place) = self.table_place(&name, args)? {
            return Ok(Some(place));
        }
        if let Some(place) = self.entry_place(&name, args, span)? {
            return Ok(Some(place));
        }
        if let Some(place) = self.entered_place(&name, args, span)? {
            return Ok(Some(place));
        }
        let (found, found_args) = self.resolve(def, generic, span)?;
        if let Some(place) = self.storage_call(found, found_args, args, span)? {
            return Ok(Some(place));
        }
        if found.is_local() {
            // A function that only names a part of its argument.
            return self
                .expand_call(found, found_args, args, span, |cx, body| {
                    if crate::exprs::has_return(&cx.thir) {
                        return no(span, "a `&mut` that a function returns early");
                    }
                    cx.mut_place(body)
                })
                .map(Some);
        }
        Ok(match name.as_str() {
            "Option::unwrap" | "Option::expect" => {
                if let Some(arg) = self.as_mut_arg(args[0]) {
                    let of = self.et(arg).peel_refs();
                    if !self.tr.adt_is(of, "Option") {
                        return no(span, "a `&mut` into a `Result`");
                    }
                    let message = if name.ends_with("expect") {
                        self.view(args[1])?
                    } else {
                        "\"called `Option::unwrap()` on a `None` value\"".into()
                    };
                    let place = self.mut_place(arg)?;
                    let shown = self.tr.ty(generic_first(of), span)?;
                    let none = vec![format!("rs.panic<{shown}>({message})")];
                    return self.lend(&place, generic_first(of), none, span).map(Some);
                }
                let message = |cx: &mut Self| {
                    if name.ends_with("expect") {
                        return cx.view(args[1]);
                    }
                    Ok("\"called `Option::unwrap()` on a `None` value\"".into())
                };
                let none = |cx: &mut Self, shown: &str| Ok(vec![format!("rs.panic<{shown}>({})", message(cx)?)]);
                if let Some(place) = self.found_payload(args[0], &none)? {
                    return Ok(Some(place));
                }
                let Some((cond, place)) = self.mut_lookup(args[0])? else {
                    return no(span, "a `&mut` from an `Option`");
                };
                let message = message(self)?;
                self.push(format!("if !({cond}) {{ rs.panic<()>({message}) }}"));
                Some(place)
            }
            "Cow::to_mut" => Some(self.cow_place(args[0], span)?),
            "Option::get_or_insert" | "Option::get_or_insert_with" | "Option::insert" => {
                let place = self.fill(&name, args, span)?;
                let item = generic_first(self.et(args[0]).peel_refs());
                let shown = self.tr.ty(item, span)?;
                Some(self.lend(&place, item, vec![format!("rs.panic<{shown}>(\"unreachable\")")], span)?)
            }
            "Vec::as_mut_slice"
            | "AsMut::as_mut"
            | "DerefMut::deref_mut"
            | "BorrowMut::borrow_mut"
            | "array::as_mut_slice" => {
                if let Some(cell) = self.cell_of(args[0]) {
                    if let Some(inner) = self.tr.ref_cell(self.et(cell).peel_refs()) {
                        return self.borrow_cell(cell, inner, true).map(Some);
                    }
                    self.borrowed_alone(self.borrowed_arg(args[0]), span)?;
                    let place = self.place(cell)?;
                    self.held.push(place.clone());
                    return Ok(Some(place));
                }
                let t = self.et(args[0]).peel_refs();
                if self.tr.adt_is(t, "RefMut") {
                    // The guard of a `let`, which stands for the value.
                    let guard = self.borrowed_arg(args[0]);
                    return self.place(guard).map(Some);
                }
                let plain = matches!(t.kind(), ty::Slice(_) | ty::Array(..))
                    || ["Vec", "String"].iter().any(|n| self.tr.adt_is(t, n))
                    || self.tr.named(t) == Some(crate::paths::Named::BString);
                if !plain {
                    return no(span, format!("`{name}` on `{t}`"));
                }
                Some(self.mut_place(args[0])?)
            }
            "mem::take" => {
                let place = self.mut_place(args[0])?;
                let Some((from, to)) = self.windows.get(&place).cloned() else { return Ok(None) };
                let place = self.settled_place(&place)?;
                self.push(format!("{to} = {from}"));
                Some(place)
            }
            "IndexMut::index_mut" => None,
            "hint::black_box" => Some(self.mut_place(args[0])?),
            _ => None,
        })
    }

    /// `x` in `x.borrow_mut()` or `x.borrow()` on a `RefCell`. A borrow lasts
    /// for its statement only: one that is kept has a type without a Blood form.
    pub fn cell_of(&self, e: ExprId) -> Option<ExprId> {
        let inner = self.borrowed_arg(e);
        match self.lookup_call(inner) {
            Some((name, args)) if name == "RefCell::borrow_mut" || name == "RefCell::borrow" => Some(args[0]),
            _ => None,
        }
    }

    /// Put a value into an empty `Option`; its place.
    fn fill(&mut self, name: &str, args: &[ExprId], span: Span) -> R<String> {
        let place = self.mut_place(args[0])?;
        let place = self.settled_place(&place)?;
        match name {
            "Option::get_or_insert_with" => {
                let clo = self.closure_of(args[1])?;
                let (mut lines, value) = self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
                lines.push(format!("{place} = .Some({})", unsuffixed(&value)));
                self.push(format!("if {place} is .None {}", braces(&lines)));
            }
            _ => {
                let of = self.et(args[1]);
                let value = self.val(args[1])?;
                let value = self.hold(&value, of, "value", span)?;
                let value = self.passed(&value, of);
                self.push(if name == "Option::insert" {
                    format!("{place} = .Some({value})")
                } else {
                    format!("if {place} is .None {{ {place} = .Some({value}) }}")
                });
            }
        }
        Ok(place)
    }

    /// `[&mut a, &mut b].map(f)`
    fn lent_array_map(&mut self, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let ExprKind::Array { fields } = &self.thir.clone()[self.peel(args[0])].kind else { return Ok(None) };
        let (ty::Array(item, _), ty::Array(to, _)) = (self.et(args[0]).kind(), t.kind()) else { return Ok(None) };
        if item.ref_mutability() != Some(ty::Mutability::Mut) || fields.len() > 64 {
            return Ok(None);
        }
        let open = self.refills.len();
        let mut places = Vec::new();
        for &field in fields {
            let place = self.mut_place(field)?;
            places.push(self.settled_place(&place)?);
        }
        if self.refills.len() != open {
            return no(span, "a list of `&mut`");
        }
        let clo = self.closure_of(args[1])?;
        let mut list = Vec::new();
        for place in places {
            let text = self.apply(&clo, vec![(place, *item)], span)?;
            let held = self.hold(&text, *to, "x", span)?;
            list.push(self.passed(&held, *to));
        }
        Ok(Some(format!("[{}]", list.join(", "))))
    }

    /// `v.splice(range, new)` whose result is dropped at once, which is when the items change.
    pub fn splice(&mut self, args: &[ExprId], span: Span) -> R<()> {
        let v = self.mut_place(args[0])?;
        let into = self.et(args[0]).peel_refs();
        let of = generic_first(into);
        let (low, high) = self.bounds(args[1], span)?;
        let low = self.temp("low", "u64", if low.is_empty() { "0" } else { &low });
        let high = if high.is_empty() { format!("{v}.len()") } else { high };
        let high = self.temp("high", "u64", &high);
        let shown = self.tr.ty(of, span)?;
        let new = self.temp("new", &format!("Vec<{shown}>"), "[]");
        let pipe = self.into_pipe_any(args[2])?;
        let from = pipe.item;
        self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| cx.put(into, &new, &x, from, span))?;
        self.push(match self.tr.is_copy(of) {
            true => format!("rs.splice(mut {v}, {low}, {high}, {new})"),
            false => format!("rs.splice_moved(mut {v}, {low}, {high}, move {new})"),
        });
        Ok(())
    }

    // Values

    pub fn clone_text(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_copy(t) {
            return Ok(x.to_owned());
        }
        match t.kind() {
            ty::Adt(..) if self.tr.is_weak(t) => Ok("()".into()),
            ty::Str if x.starts_with('"') => Ok(x.to_owned()),
            ty::Str if x.trim_start_matches('(').starts_with("match ") && x.contains("=> \"") => {
                // Blood gives the arms one type only for a variable.
                let text = self.temp("text", "view str", x);
                Ok(crate::gaps::owned_text(&text))
            }
            ty::Str if self.is_view(&format!("{x} is no view")) => Ok(format!("{x}.clone()")),
            ty::Str => Ok(crate::gaps::owned_text(x)),
            ty::Slice(_) => Ok(format!("std.slice.to_vec({x})")),
            _ => {
                if let Err(refused) = self.cloneable(t, span) {
                    return self.clone_parts(x, t, span)?.ok_or(refused);
                }
                if self.tr.copies_iter(t) {
                    return Ok(x.to_owned());
                }
                if x.trim_start_matches('(').starts_with("match (if ") && x.contains("{ Option<view ") {
                    // What a lookup finds. The clone of a view is a view.
                    let shown = self.tr.ty(t, span)?;
                    let found = self.temp("found", &format!("view {shown}"), x);
                    return Ok(format!("{found}.to_owned()"));
                }
                self.copied_items.insert(x.to_owned());
                Ok(self.copy_of(x))
            }
        }
    }

    /// Copies of items with views in them, one by one: Blood ties those that a helper adds to the
    /// list that they come from.
    fn extend_views(&mut self, to: &str, from: &str, item: Ty<'tcx>, span: Span) -> R<()> {
        let shown = self.tr.ty(item, span)?;
        let from = if self.is_path(from) { from.to_owned() } else { self.temp("part", &format!("[{shown}]"), from) };
        let (x, value) = (self.fresh("x"), self.fresh("value"));
        self.push(format!(
            "for {x} in {from} {}",
            braces(&[format!("let {value}: {shown} = {x}"), format!("{to}.push({value})")])
        ));
        Ok(())
    }

    /// Blood clones by structure, so a `Clone` written by hand must be called.
    pub fn cloneable(&self, t: Ty<'tcx>, span: Span) -> R<()> {
        if self.tr.holds_cell(t, &mut Default::default()) {
            return no(span, format!("a second owner or a copy of a value with a cell in it: `{t}`"));
        }
        self.cloned_by_structure(t, &mut Default::default(), span)
    }

    /// Looks into the fields too: a derived `Clone` calls those of its fields.
    fn cloned_by_structure(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>, span: Span) -> R<()> {
        if !seen.insert(t) {
            return Ok(());
        }
        let mut parts = t.walk();
        while let Some(arg) = parts.next() {
            let Some(t) = arg.as_type() else { continue };
            if self.tr.sole_of(t).is_some() {
                return no(span, format!("a second owner of a value that must be dropped: `{t}`"));
            }
            if self.tr.shared_of(t).is_some() {
                // A clone of the pointer clones nothing in it.
                parts.skip_current_subtree();
                continue;
            }
            if t.is_ref() {
                // Only the reference is copied.
                parts.skip_current_subtree();
                continue;
            }
            if let ty::Adt(def, args) = t.kind()
                && def.did().is_local()
            {
                if let Some(found) = self.tr.trait_impl(t, self.tr.tcx.lang_items().clone_trait(), None)
                    && !self.tr.tcx.is_automatically_derived(found)
                {
                    return no(span, format!("a `Clone` written by hand inside another: `{t}`"));
                }
                for field in def.all_fields() {
                    let field = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
                    self.cloned_by_structure(field, seen, span)?;
                }
            }
        }
        Ok(())
    }

    /// `==` of values that hold a type for which Blood can't derive it.
    fn equal_parts(&mut self, ta: Ty<'tcx>, tb: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<Option<String>> {
        if self.tr.derived_both(ta, tb) {
            return Ok(None);
        }
        let (mut a, mut b) = (a.to_owned(), b.to_owned());
        if let (ty::Tuple(ts), ty::Tuple(us)) = (ta.kind(), tb.kind())
            && ts.iter().chain(us.iter()).all(|t| self.tr.by_value(t))
        {
            for (text, t) in [(&mut a, ta), (&mut b, tb)] {
                if !self.is_path(text) {
                    let shown = self.tr.ty(t, span)?;
                    *text = self.temp("parts", &shown, text);
                }
            }
        }
        let (a, b) = (a.as_str(), b.as_str());
        if let (true, ty::Tuple(ts), ty::Tuple(us)) = (self.is_path(a) && self.is_path(b), ta.kind(), tb.kind()) {
            let mut out = Vec::new();
            for (i, (t, u)) in ts.iter().zip(us.iter()).enumerate() {
                out.push(self.equal(t, u, &format!("{a}.{i}"), &format!("{b}.{i}"), span)?);
            }
            return Ok(Some(out.join(" && ")));
        }
        let results = self.tr.adt_is(ta, "Result") && self.tr.adt_is(tb, "Result");
        if !results && !(self.tr.adt_is(ta, "Option") && self.tr.adt_is(tb, "Option")) {
            return Ok(None);
        }
        let (sa, sb) = (self.tr.ty(ta, span)?, self.tr.ty(tb, span)?);
        let (ia, ib) = (generic_first(ta), generic_first(tb));
        let key = format!("equal {sa} {sb}{}{}", self.tr.marks(ta), self.tr.marks(tb));
        let name = match self.tr.known_helper(&key) {
            Some(name) => name,
            None => {
                let short = self.tr.short(ta);
                let name = self.tr.reserve_helper(key, format!("equal_{short}"));
                let saved = std::mem::take(&mut self.calls);
                let made = self.buffer(|cx| cx.equal(ia, ib, "x", "y", span));
                let errors = match (ta.kind(), tb.kind()) {
                    (ty::Adt(_, a), ty::Adt(_, b)) if results => {
                        Some(self.buffer(|cx| cx.equal(a.type_at(1), b.type_at(1), "x", "y", span)))
                    }
                    _ => None,
                };
                let calls = std::mem::replace(&mut self.calls, saved);
                let (mut lines, test) = made?;
                lines.push(test);
                let (good, other) = match errors {
                    Some(made) => {
                        let (mut lines, test) = made?;
                        lines.push(test);
                        (".Ok", format!("(.Err(x), .Err(y)) => {}", braces(&lines)))
                    }
                    None => (".Some", "(.None, .None) => true".to_owned()),
                };
                self.tr.fns.push(FnOut {
                    name: name.clone(),
                    head: format!("fn {name}(a: {sa}, b: {sb})"),
                    result: " -> bool".into(),
                    body: format!(
                        "{{\nmatch (a, b) {{\n({good}(x), {good}(y)) => {}\n{other}\n_ => false\n}}\n}}",
                        braces(&lines)
                    ),
                    calls,
                    needs: BTreeSet::new(),
                });
                name
            }
        };
        self.calls.insert(name.clone());
        Ok(Some(format!("{name}({a}, {b})")))
    }

    /// `a == b`
    pub fn equal(&mut self, ta: Ty<'tcx>, tb: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let (a, b) = (&*self.typed_arms(a, ta, span)?, &*self.typed_arms(b, tb, span)?);
        let (ta, tb) = (ta.peel_refs(), tb.peel_refs());
        let b = &match b.trim_start_matches('(').starts_with("match ") && tb.is_str() && b.contains("=> \"") {
            // Blood gives the arms one type only for a variable.
            true => self.temp("text", "view str", b),
            false => b.to_owned(),
        };
        if ta.is_unit() {
            return Ok("true".into());
        }
        if let Some(text) = self.equal_names(ta, tb, a, b, span)? {
            return Ok(text);
        }
        if let Some(text) = self.equal_items(ta, tb, a, b, span)? {
            return Ok(text);
        }
        if self.tr.equal_tables(ta, tb) {
            return Ok(format!("{} == {}", atom(a), atom(b)));
        }
        if !self.tr.derived_eq(ta)
            && let (Some((a, ta)), Some((b, tb))) = (self.shared_content(a, ta), self.shared_content(b, tb))
        {
            return self.equal(ta, tb, &a, &b, span);
        }
        if let Some(text) = self.equal_parts(ta, tb, a, b, span)? {
            return Ok(text);
        }
        if self.tr.derived_both(ta, tb) {
            let side = |t: &str| if t.ends_with('}') { format!("({t})") } else { atom(t) };
            let (a, b) = if is_literal(a) && !is_literal(b) {
                (unsuffixed(a), b.to_owned())
            } else {
                (a.to_owned(), unsuffixed(b))
            };
            // Blood takes the type of texts in a tuple from the left side.
            let texts = matches!(ta.kind(), ty::Tuple(ts) if ts.iter().any(|t| t.peel_refs().is_str()));
            let made = texts && a.starts_with('(') && !a.contains("mut ") && self.is_path(&b);
            if made || a.starts_with('.') && !b.starts_with('.') {
                return Ok(format!("{} == {}", side(&b), side(&a)));
            }
            return Ok(format!("{} == {}", side(&a), side(&b)));
        }
        let tcx = self.tr.tcx;
        let method = tcx
            .associated_items(tcx.lang_items().eq_trait().unwrap())
            .in_definition_order()
            .find(|i| i.is_fn())
            .unwrap()
            .def_id;
        let (def, args) = self.resolve(method, tcx.mk_args(&[ta.into(), tb.into()]), span)?;
        if def.is_local() {
            let name = self.tr.lone_instance(def, args, span)?;
            self.calls.insert(name.clone());
            return Ok(format!("{name}({a}, {b})"));
        }
        no(span, format!("`==` between `{ta}` and `{tb}`"))
    }

    /// `a < b`
    pub fn less(&mut self, t: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let t = t.peel_refs();
        let (a, b) = (&self.typed_key(t, a, span)?, &self.typed_key(t, b, span)?);
        if self.tr.derived_ord(t) && !matches!(t.kind(), ty::Array(..) | ty::Slice(_)) && !self.holds_array(t) {
            return Ok(format!("{} < {}", atom(a), atom(b)));
        }
        let order = self.order(t, a, b, span)?;
        Ok(format!("{order} == .Less"))
    }

    /// The numbers in the arms of a `match` have a type only in a variable.
    fn typed_key(&mut self, t: Ty<'tcx>, text: &str, span: Span) -> R<String> {
        let arms = t.is_integral() && text.trim_start_matches('(').starts_with("match ");
        if arms { self.hold(text, t, "key", span) } else { Ok(text.to_owned()) }
    }

    fn holds_array(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Tuple(ts) if ts.iter().any(|t| matches!(t.peel_refs().kind(), ty::Array(..) | ty::Slice(_)) || self.holds_array(t.peel_refs())))
    }

    /// `None` is the least.
    fn option_order(&mut self, t: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let key = format!("order {shown}{}", self.tr.marks(t));
        let name = match self.tr.known_helper(&key) {
            Some(name) => name,
            None => {
                let short = self.tr.short(t);
                let name = self.tr.reserve_helper(key, format!("order_{short}"));
                let saved = std::mem::take(&mut self.calls);
                let made = self.buffer(|cx| cx.order(generic_first(t), "x", "y", span));
                let calls = std::mem::replace(&mut self.calls, saved);
                let (mut lines, last) = made?;
                lines.push(last);
                self.tr.fns.push(FnOut {
                    name: name.clone(),
                    head: format!("fn {name}(a: {shown}, b: {shown})"),
                    result: " -> Ordering".into(),
                    body: format!(
                        "{{\nmatch (a, b) {{\n(.Some(x), .Some(y)) => {}\n(.None, .None) => .Equal\n(.None, _) => .Less\n_ => .Greater\n}}\n}}",
                        braces(&lines)
                    ),
                    calls,
                    needs: BTreeSet::new(),
                });
                name
            }
        };
        self.calls.insert(name.clone());
        Ok(format!("{name}({a}, {b})"))
    }

    /// Items of two sequences whose Blood types differ, one by one.
    fn equal_items(&mut self, ta: Ty<'tcx>, tb: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<Option<String>> {
        let item = |cx: &Self, t: Ty<'tcx>| match t.kind() {
            ty::Slice(item) | ty::Array(item, _) => Some(*item),
            ty::Adt(_, args) if cx.tr.adt_is(t, "Vec") => Some(args.type_at(0)),
            ty::Adt(_, args) if cx.tr.is_shared_list(t) => args.type_at(0).builtin_index(),
            _ => None,
        };
        let (Some(ia), Some(ib)) = (item(self, ta), item(self, tb)) else { return Ok(None) };
        let (sa, sb) = (self.tr.ty(ia, span)?, self.tr.ty(ib, span)?);
        if sa == sb && self.tr.derived_eq(ia) && self.tr.derived_eq(ib) {
            if self.tr.is_shared_list(ta) || self.tr.is_shared_list(tb) {
                return Ok(Some(format!("{}[..] == {}[..]", atom(a), atom(b))));
            }
            // Blood compares an array with a slice only if it is a slice too.
            let whole = |x: &str, other: &str, t: Ty<'tcx>, u: Ty<'tcx>| {
                t.is_array() && u.is_slice() && other.ends_with('?') && !x.starts_with('[')
            };
            if whole(a, b, ta, tb) {
                return Ok(Some(format!("{}[..] == {b}", atom(a))));
            }
            if whole(b, a, tb, ta) {
                return Ok(Some(format!("{a} == {}[..]", atom(b))));
            }
            return Ok(None);
        }
        let key = format!("equal {sa} {sb}{}{}", self.tr.marks(ia), self.tr.marks(ib));
        let name = match self.tr.known_helper(&key) {
            Some(name) => name,
            None => {
                let short = self.tr.short(ia);
                let name = self.tr.reserve_helper(key, format!("equal_items_{short}"));
                let saved = std::mem::take(&mut self.calls);
                let made = self.buffer(|cx| cx.equal(ia, ib, "a[i]", "b[i]", span));
                let calls = std::mem::replace(&mut self.calls, saved);
                let (mut lines, test) = made?;
                lines.push(format!("if {} {{ return false }}", negated(&test)));
                self.tr.fns.push(FnOut {
                    name: name.clone(),
                    head: format!("fn {name}(a: [{sa}], b: [{sb}])"),
                    result: " -> bool".into(),
                    body: format!(
                        "{{\nif a.len() != b.len() {{ return false }}\nfor i in 0..a.len() {}\ntrue\n}}",
                        braces(&lines)
                    ),
                    calls,
                    needs: BTreeSet::new(),
                });
                name
            }
        };
        self.calls.insert(name.clone());
        let whole = |cx: &Self, t: Ty<'tcx>, x: &str| {
            let list = cx.tr.adt_is(t, "Vec") || cx.tr.is_shared_list(t) || t.is_array() && cx.is_view(x);
            if list && cx.is_path(x) { format!("{x}[..]") } else { x.to_owned() }
        };
        let (a, b) = (whole(self, ta, a), whole(self, tb, b));
        Ok(Some(format!("{name}({a}, {b})")))
    }

    /// `a.cmp(b)`
    pub fn order(&mut self, t: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let t = t.peel_refs();
        let (a, b) = (&self.typed_key(t, a, span)?, &self.typed_key(t, b, span)?);
        if self.tr.adt_is(t, "Reverse") {
            let of = generic_first(t);
            return self.order(of, &format!("{}.value", atom(b)), &format!("{}.value", atom(a)), span);
        }
        if let Some(named) = self.tr.named(t) {
            let (a, b) = (self.name_bytes(a, t, span)?, self.name_bytes(b, t, span)?);
            let path = matches!(named, crate::paths::Named::Path | crate::paths::Named::PathBuf);
            return Ok(format!("{}({a}, {b})", if path { "rs.Path.cmp" } else { "std.slice.cmp" }));
        }
        if !self.tr.derived_ord(t) {
            let tcx = self.tr.tcx;
            let ord = tcx.get_diagnostic_item(sym::Ord).unwrap();
            let method = tcx.associated_items(ord).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
            let (def, args) = self.resolve(method, tcx.mk_args(&[t.into()]), span)?;
            if def.is_local() {
                let name = self.tr.lone_instance(def, args, span)?;
                self.calls.insert(name.clone());
                return Ok(format!("{name}({a}, {b})"));
            }
            if self.tr.adt_is(t, "Option") {
                return self.option_order(t, a, b, span);
            }
            if t.is_str() || self.tr.adt_is(t, "String") {
                return Ok(format!("std.slice.cmp(rs.bytes({a}), rs.bytes({b}))"));
            }
            if !matches!(t.kind(), ty::Tuple(_) | ty::Array(..) | ty::Slice(_))
                && !self.tr.adt_is(t, "Vec")
                && !self.tr.is_shared_list(t)
            {
                return no(span, format!("ordering `{t}`"));
            }
        }
        match t.kind() {
            ty::Array(item, _) | ty::Slice(item) if self.tr.derived_ord(*item) => {
                Ok(format!("std.slice.cmp({a}, {b})"))
            }
            ty::Array(item, _) | ty::Slice(item) => self.order_items(*item, a, b, span),
            ty::Adt(_, args) if self.tr.is_shared_list(t) => {
                let (a, b) = (format!("{}[..]", atom(a)), format!("{}[..]", atom(b)));
                self.order(args.type_at(0), &a, &b, span)
            }
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") && !self.tr.derived_ord(t) => {
                self.order_items(args.type_at(0), &format!("{}[..]", atom(a)), &format!("{}[..]", atom(b)), span)
            }
            ty::Tuple(ts) => {
                let shown = self.tr.ty(t, span)?;
                let ts: Vec<_> = ts.iter().collect();
                let key = format!("order {shown}{}", self.tr.marks(t));
                let name = match self.tr.known_helper(&key) {
                    Some(name) => name,
                    None => {
                        let short = self.tr.short(t);
                        let name = self.tr.reserve_helper(key, format!("order_{short}"));
                        let saved = std::mem::take(&mut self.calls);
                        let mut lines = Vec::new();
                        for (i, t) in ts.iter().enumerate() {
                            let part = self.order(*t, &format!("a.{i}"), &format!("b.{i}"), span)?;
                            lines.push(if i + 1 == ts.len() {
                                part
                            } else {
                                format!("let o{i} = {part}\nif o{i} != .Equal {{ return o{i} }}")
                            });
                        }
                        let calls = std::mem::replace(&mut self.calls, saved);
                        self.tr.fns.push(FnOut {
                            name: name.clone(),
                            head: format!("@inline\npub fn {name}(a: {shown}, b: {shown})"),
                            result: " -> Ordering".into(),
                            body: braces(&lines),
                            calls,
                            needs: BTreeSet::new(),
                        });
                        name
                    }
                };
                self.calls.insert(name.clone());
                Ok(format!("{name}({a}, {b})"))
            }
            _ => Ok(format!("{}.cmp({b})", atom(a))),
        }
    }

    /// The order of two sequences whose items Blood can't order.
    fn order_items(&mut self, item: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let shown = self.tr.ty(item, span)?;
        let key = format!("order [{shown}]{}", self.tr.marks(item));
        let name = match self.tr.known_helper(&key) {
            Some(name) => name,
            None => {
                let short = self.tr.short(item);
                let name = self.tr.reserve_helper(key, format!("order_items_{short}"));
                let saved = std::mem::take(&mut self.calls);
                let made = self.buffer(|cx| cx.order(item, "a[i]", "b[i]", span));
                let calls = std::mem::replace(&mut self.calls, saved);
                let (mut lines, order) = made?;
                lines.push(format!("let order: Ordering = {order}"));
                lines.push("if order != .Equal { return order }".into());
                self.tr.fns.push(FnOut {
                    name: name.clone(),
                    head: format!("fn {name}(a: [{shown}], b: [{shown}])"),
                    result: " -> Ordering".into(),
                    body: format!(
                        "{{\nfor i in 0..(if a.len() < b.len() {{ a.len() }} else {{ b.len() }}) {}\na.len().cmp(b.len())\n}}",
                        braces(&lines)
                    ),
                    calls,
                    needs: BTreeSet::new(),
                });
                name
            }
        };
        self.calls.insert(name.clone());
        Ok(format!("{name}({a}, {b})"))
    }

    /// Bind a closure's parameters and run `f` on its body.
    pub fn apply_with<T>(
        &mut self,
        clo: &Clo<'tcx>,
        args: Vec<(String, Ty<'tcx>)>,
        span: Span,
        f: impl FnOnce(&mut Self, ExprId) -> R<T>,
    ) -> R<T> {
        if let Clo::Item { def, args: generic } = clo {
            let (found, found_args) = self.resolve(*def, generic, span)?;
            if !found.is_local() || self.tr.tcx.is_constructor(found) {
                return no(span, "a function value here");
            }
            if self.expanding.contains(&found) {
                return no(span, "a recursive function that takes an iterator");
            }
            let (thir, body) = crate::exprs::thir_of(self.tr, found.expect_local())?;
            self.expanding.push(found);
            let done = self.inside(thir, found_args, Env::default(), |cx| {
                let params: Vec<_> = cx.thir.params.iter().map(|p| p.pat.clone()).collect();
                for (pat, (text, t)) in params.iter().zip(&args) {
                    if let Some(pat) = pat {
                        cx.bind(pat, text, *t)?;
                    }
                }
                f(cx, body)
            });
            self.expanding.pop();
            return done;
        }
        let Clo::Inline { def, args: generic, env } = clo else { return no(span, "a function value here") };
        let Ok((thir, body)) = self.tr.tcx.thir_body(*def) else { return no(span, "a closure") };
        let thir = std::rc::Rc::new(thir.borrow().clone());
        let vars: Env<'tcx> = (**env).clone();
        self.inside(thir, generic, vars, |cx| {
            let params: Vec<_> = cx.thir.params.iter().skip(1).map(|p| p.pat.clone()).collect();
            for (pat, (text, t)) in params.iter().zip(&args) {
                if let Some(pat) = pat {
                    cx.bind(pat, text, *t)?;
                }
            }
            f(cx, body)
        })
    }

    /// Call a function that was passed by name.
    pub fn apply_item(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: Vec<(String, Ty<'tcx>)>,
        span: Span,
    ) -> R<String> {
        let output = self.tr.signature(def, generic).output();
        self.clones(def, generic, span)?;
        if self.tr.tcx.is_constructor(def) {
            let ty::Adt(adt, _) = output.kind() else { return no(span, "a constructor") };
            let index = match self.tr.tcx.def_kind(self.tr.tcx.parent(def)) {
                DefKind::Variant => adt.variant_index_with_id(self.tr.tcx.parent(def)),
                _ => rustc_abi::VariantIdx::from_usize(0),
            };
            let fields = args.iter().enumerate().map(|(i, (a, t))| (i, self.passed(a, *t))).collect();
            return self.tr.construct(output, index, fields, span);
        }
        let (found, found_args) = self.resolve(def, generic, span)?;
        if let ([(bytes, _)], true) = (&args[..], self.tr.path(found).ends_with("::pod_read_unaligned")) {
            return self.unaligned_read(output, bytes, span);
        }
        if found.is_local() {
            if self.tr.tcx.opt_parent(found).is_some_and(|p| self.tr.tcx.is_automatically_derived(p)) {
                let name = self.std_name(found);
                if name != "Default::default" {
                    let (texts, types): (Vec<_>, Vec<_>) = args.into_iter().unzip();
                    return self.simple(&name, generic, &texts, &types, output, span);
                }
            }
            let sig = self.tr.signature(found, found_args);
            if self.expands(&sig)
                || self.tr.copies_text(found)
                || self.tr.moves_lent(found)
                || self.in_lazy && self.tr.tcx.item_name(found).as_str() == "next" && self.tr.refers(sig.output())
                || self.tr.carries(sig.output())
            {
                if self.tr.is_iterator(sig.output()) {
                    return no(span, "a function over iterators as a value");
                }
                let clo = Clo::Item { def: found, args: found_args };
                let output = sig.output();
                return self.apply_with(&clo, args, span, |cx, body| {
                    let returns = crate::exprs::has_return(&cx.thir);
                    cx.expanded(body, returns, output, span)
                });
            }
            let name = self.tr.instance(found, found_args);
            self.calls.insert(name.clone());
            let types: Vec<_> = args.iter().map(|a| a.1).collect();
            let texts: Vec<_> = args.iter().map(|(a, t)| self.passed(a, *t)).collect();
            let texts = self.beside_args(texts, &types, span)?;
            return Ok(format!("{name}({})", texts.join(", ")));
        }
        let name = self.std_name(def);
        if self.tr.is_io_error(output)
            && let ("Error::other", [(x, t)]) = (name.as_str(), &args[..])
        {
            return self.io_error(".Other", x, *t, span);
        }
        if let ("Arc::new", [(x, t)]) = (name.as_str(), &args[..])
            && self.tr.is_shared_map(output)
        {
            return Ok(format!("rs.SharedMap.new({})", self.passed(x, *t)));
        }
        if let Some(text) = self.name_item(&name, &args, span)? {
            return Ok(text);
        }
        if let Some(text) = self.host_item(def, &name, &args, span)? {
            return Ok(text);
        }
        if let Some(text) = self.gap_item(&name, &args, output, span)? {
            return Ok(text);
        }
        if let [(x, t)] = &args[..]
            && let Some(text) = self.changing_item(&name, x, *t, span)?
        {
            return Ok(text);
        }
        if let [(x, t)] = &args[..]
            && let Some(text) = self.shared_item(&name, &self.passed(x, *t), output, span)?
        {
            return Ok(text);
        }
        if name.ends_with("::current_num_threads")
            && args.is_empty()
            && let Some(text) = self.rayon_call(&name, def, &[], output, span)?
        {
            return Ok(text);
        }
        if let ("Vec::as_slice", [(x, _)]) = (name.as_str(), &args[..])
            && crate::exprs::is_name(x)
        {
            // In one arm of a `match` whose other arm gives a slice.
            return Ok(format!("{x}[..]"));
        }
        let texts: Vec<_> = args.iter().map(|a| a.0.clone()).collect();
        let types: Vec<_> = args.iter().map(|a| a.1).collect();
        self.simple(&name, generic, &texts, &types, output, span)
    }

    /// A model that needs only the texts of its arguments.
    fn simple(
        &mut self,
        name: &str,
        generic: GenericArgsRef<'tcx>,
        a: &[String],
        ts: &[Ty<'tcx>],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let first = ts.first().map(|t| t.peel_refs());
        if let Some(method) = name.strip_prefix("int::") {
            return self.int_call(method, generic, a, ts, output, span);
        }
        if let Some(method) = name.strip_prefix("NonZero::") {
            let t = self.int_name(first.unwrap());
            return Ok(match method {
                "get" => a[0].clone(),
                "new" => {
                    let shown = self.tr.ty(output, span)?;
                    let x = if self.is_path(&a[0]) {
                        a[0].clone()
                    } else {
                        let t = self.tr.ty(ts[0], span)?;
                        self.temp("x", &t, &a[0])
                    };
                    let zero =
                        if self.is_wide(ts[0]) { format!("({})", self.tr.scalar(ts[0], 0)) } else { "0".to_owned() };
                    self.temp("nonzero", &shown, &format!("if {x} == {zero} {{ .None }} else {{ .Some({x}) }}"))
                }
                "trailing_zeros" | "leading_zeros" | "ilog2" | "checked_add" | "is_power_of_two" if t.is_some() => {
                    return self.int_call(method, generic, a, ts, output, span);
                }
                _ => return no(span, format!("`{name}`")),
            });
        }
        if let Some(method) = name.strip_prefix("char::") {
            return self.char_call(method, a, ts, output, span);
        }
        Ok(match name {
            "Clone::clone" => self.clone_text(&a[0], first.unwrap(), span)?,
            "ToOwned::to_owned" | "slice::to_vec" | "slice::into_vec" => {
                self.clone_text(&a[0], first.unwrap(), span)?
            }
            "Option::as_ref" => {
                let item = generic_first(first.unwrap());
                match self.tr.by_value(item) || item.is_ref() {
                    true => a[0].clone(),
                    false => format!("rs.as_ref({})", a[0]),
                }
            }
            "ToString::to_string" | "str::to_string" | "str::to_owned" | "str::into_string"
                if a[0].starts_with('"') =>
            {
                a[0].clone()
            }
            "ToString::to_string" => {
                let t = first.unwrap();
                if t.is_str() || self.tr.adt_is(t, "String") {
                    self.clone_text(&a[0], self.tr.tcx.types.str_, span)?
                } else {
                    let text = self.temp("text", "str", "\"\"");
                    self.show_plain("display", &a[0], t, &text, span)?;
                    format!("move {text}")
                }
            }
            "From::from" | "Into::into" => {
                let (from, to) = (ts[0], output);
                self.converted(from, to, &a[0], span)?
            }
            "TryFrom::try_from" | "TryInto::try_into" => {
                let ty::Adt(_, args) = output.kind() else { return no(span, name.to_owned()) };
                let (from, to) = (ts[0], args.type_at(0));
                let to = to.builtin_deref(true).filter(|of| of.is_array() && self.tr.by_value(*of)).unwrap_or(to);
                if self.is_wide(from) {
                    let own = crate::exprs::wide(from);
                    let to_text = self.int_name(to).ok_or((span, format!("`{name}` to `{to}`")))?;
                    let shown = self.tr.ty(output, span)?;
                    let x = self.temp("wide", own, &a[0]);
                    let low = self.to_int(from, &to_text, &x, span)?;
                    let low = self.temp("low", &to_text, &low);
                    // It fits if its low bits mean the same number.
                    let back = self.cast(to, from, &low, span)?;
                    let same = if matches!(from.kind(), ty::Uint(_)) && matches!(to.kind(), ty::Int(_)) {
                        format!("({back}) == {x} && {low} >= 0")
                    } else {
                        format!("({back}) == {x}")
                    };
                    let below = if from.is_signed() { format!("{x}.hi < 0") } else { "false".into() };
                    return Ok(self.temp(
                        "narrow",
                        &shown,
                        &format!("if {same} {{ .Ok({low}) }} else {{ .Err(rs.TryFromIntError {{ below: {below} }}) }}"),
                    ));
                }
                if let (Some(from), Some(to)) = (self.int_name(from), self.int_name(to)) {
                    let f = self.int_try_from(&from, &to)?;
                    return Ok(format!("{f}({})", a[0]));
                }
                // A vector that does not fit comes back as the error.
                let vector = self.tr.adt_is(from, "Vec");
                let item = if vector { Some(generic_first(from)) } else { from.peel_refs().builtin_index() };
                if let (Some(item), ty::Array(_, n)) = (item, to.kind())
                    && (vector || from.peel_refs().is_slice())
                    && self.tr.is_copy(item)
                    && let Some(n) = n.try_to_target_usize(self.tr.tcx)
                    && n <= 64
                {
                    let shown = self.tr.ty(output, span)?;
                    let xs = self.hold(&a[0], from, "part", span)?;
                    let list: Vec<_> = (0..n).map(|i| format!("{xs}[{i}]")).collect();
                    let error = if vector { format!("move {xs}") } else { "rs.TryFromSliceError {}".into() };
                    return Ok(self.temp(
                        "array",
                        &shown,
                        &format!("if {xs}.len() == {n} {{ .Ok([{}]) }} else {{ .Err({error}) }}", list.join(", ")),
                    ));
                }
                if let (true, ty::Array(item, n)) = (vector, to.kind())
                    && let Some(n) = n.try_to_target_usize(self.tr.tcx)
                    && n <= 16
                {
                    let (shown, item) = (self.tr.ty(output, span)?, self.tr.ty(*item, span)?);
                    let xs = self.fresh("items");
                    let list: Vec<_> = (0..n).map(|_| self.fresh("item")).collect();
                    let whole = self.tr.ty(from, span)?;
                    self.push(format!("let {xs}: {whole} = {}", a[0]));
                    // Off the end, so that no item moves twice.
                    let mut lines: Vec<_> =
                        (list.iter().rev()).map(|x| format!("let {x}: {item} = rs.taken({xs}.try_pop())")).collect();
                    let list: Vec<_> = list.iter().map(|x| format!("move {x}")).collect();
                    lines.push(format!(".Ok([{}])", list.join(", ")));
                    let fits = braces(&lines);
                    let text = format!("if {xs}.len() == {n} {fits} else {{ .Err(move {xs}) }}");
                    return Ok(self.temp("array", &shown, &text));
                }
                return no(span, format!("converting `{from}` to `{to}`"));
            }
            "PartialEq::eq" => self.equal(ts[0], ts[1], &a[0], &a[1], span)?,
            "PartialEq::ne" => negated(&self.equal(ts[0], ts[1], &a[0], &a[1], span)?),
            "PartialOrd::lt" => self.less(ts[0], &a[0], &a[1], span)?,
            "PartialOrd::gt" => self.less(ts[0], &a[1], &a[0], span)?,
            "PartialOrd::ge" => format!("!({})", self.less(ts[0], &a[0], &a[1], span)?),
            "PartialOrd::le" => format!("!({})", self.less(ts[0], &a[1], &a[0], span)?),
            "Ord::cmp" => self.order(ts[0], &a[0], &a[1], span)?,
            "float::to_bits" if ts[0] == self.tr.tcx.types.f64 => format!("std.f64.to_bits({})", a[0]),
            "float::to_bits" if ts[0] == self.tr.tcx.types.f32 => format!("std.f32.to_bits({})", a[0]),
            "float::total_cmp" if ts[0].peel_refs() == self.tr.tcx.types.f64 => {
                format!("rs.total_cmp({}, {})", a[0], a[1])
            }
            "float::total_cmp" if ts[0].peel_refs() == self.tr.tcx.types.f32 => {
                format!("rs.total_cmp_f32({}, {})", a[0], a[1])
            }
            "float::from_bits" if ts[0] == self.tr.tcx.types.u64 => format!("std.f64.from_bits({})", a[0]),
            "float::from_bits" if ts[0] == self.tr.tcx.types.u32 => format!("std.f32.from_bits({})", a[0]),
            "float::is_nan" if ts[0] == self.tr.tcx.types.f64 => format!("std.f64.is_nan({})", a[0]),
            "float::is_nan" if ts[0] == self.tr.tcx.types.f32 => format!("std.f32.is_nan({})", a[0]),
            "float::abs" if ts[0] == self.tr.tcx.types.f64 => format!("std.f64.abs({})", a[0]),
            "float::abs" if ts[0] == self.tr.tcx.types.f32 => format!("std.f32.abs({})", a[0]),
            "PartialOrd::partial_cmp" => {
                let order = self.order(ts[0], &a[0], &a[1], span)?;
                format!("Option<Ordering>.Some({order})")
            }
            "Ord::max" | "Ord::min" | "cmp::max" | "cmp::min" | "Ord::clamp" => {
                let method = name.split("::").nth(1).unwrap();
                if let Some(t) = self.int_name(ts[0]) {
                    let f = self.int_method(method, &t)?.unwrap();
                    let list: Vec<_> = a.iter().map(|x| unsuffixed(x)).collect();
                    return Ok(format!("{f}({})", list.join(", ")));
                }
                if !self.tr.is_copy(ts[0]) || method == "clamp" {
                    return no(span, format!("`{name}` of `{}`", ts[0]));
                }
                let shown = self.tr.ty(ts[0], span)?;
                let (x, y) = (self.temp("a", &shown, &a[0]), self.temp("b", &shown, &a[1]));
                // Of equals, `max` gives the second and `min` the first.
                let less = self.less(ts[0], &y, &x, span)?;
                if method == "max" {
                    format!("if {less} {{ {x} }} else {{ {y} }}")
                } else {
                    format!("if {less} {{ {y} }} else {{ {x} }}")
                }
            }
            "mem::drop" => {
                if self.tr.is_copy(ts[0]) {
                    if !ts[0].is_ref() || a[0].contains(['(', '[']) {
                        self.hold(&a[0], ts[0], "dropped", span)?;
                    }
                    "()".into()
                } else {
                    self.push(format!("let _ = {}", a[0]));
                    "()".into()
                }
            }
            "hint::black_box" => {
                if self.int_name(ts[0]).is_some() || ts[0].is_bool() {
                    format!("{}.black_box()", atom(&a[0]))
                } else {
                    // Blood hides only scalars from its optimiser.
                    self.hidden(&a[0], ts[0], span)?
                }
            }
            "convert::identity" | "ManuallyDrop::new" | "ManuallyDrop::into_inner" => a[0].clone(),
            "path::is_separator" => format!("{} == 47", a[0]),
            "OsStrExt::from_bytes" => a[0].clone(),
            "intrinsics::unreachable" => self.panic("\"entered unreachable code\""),
            "intrinsics::discriminant_value" => {
                let of = first.unwrap();
                let ty::Adt(def, _) = of.kind() else { return no(span, "a discriminant") };
                let f = self.discriminant(of, *def, span)?;
                format!("{f}({})", a[0])
            }
            "Deref::deref" | "AsRef::as_ref" | "Borrow::borrow" | "String::as_str" | "Vec::as_slice"
            | "str::as_ref" | "array::as_slice" => {
                let t = first.unwrap();
                let plain = matches!(t.kind(), ty::Slice(_) | ty::Array(..) | ty::Str)
                    || ["Vec", "String", "Box", "Arc", "Rc", "Mmap", "ManuallyDrop"]
                        .iter()
                        .any(|n| self.tr.adt_is(t, n));
                let out = output.peel_refs();
                if let Some(inner) = self.tr.cow_of(t) {
                    let x = self.hold(&a[0], t, "cow", span)?;
                    return Ok(self.cow_view(inner, &x));
                }
                let held = |t| ["Box", "Arc", "Rc"].iter().any(|n| self.tr.adt_is(t, n)) && generic_first(t).is_str();
                let textual = |t: Ty<'tcx>| t.is_str() || self.tr.adt_is(t, "String") || held(t);
                if !plain || textual(t) != textual(out) && !matches!(out.kind(), ty::Slice(_)) {
                    return no(span, format!("`{name}` on `{t}`"));
                }
                if textual(t) && !textual(out) {
                    format!("rs.bytes({})", a[0])
                } else if t.boxed_ty().is_some_and(|t| t.is_sized(self.tr.tcx, self.tr.env())) && self.is_path(&a[0]) {
                    self.opened.get(&a[0]).cloned().unwrap_or_else(|| format!("{}.view()", a[0]))
                } else if (self.is_view(&a[0]) || a[0].ends_with('?')) && self.tr.adt_is(t, "Vec") {
                    format!("{}[..]", a[0])
                } else {
                    a[0].clone()
                }
            }
            "Default::default" | "HashMap::new" | "HashSet::new" | "BTreeMap::new" | "BTreeSet::new" => {
                self.default_of(output, span)?
            }
            // Only the size of another list depends on it, which nothing sees.
            "Vec::capacity" | "String::capacity" if self.sizing => format!("{}.len()", atom(&a[0])),
            "slice::len" | "Vec::len" | "str::len" | "String::len" | "VecDeque::len" => {
                self.map_len(&a[0]).unwrap_or_else(|| format!("{}.len()", atom(&a[0])))
            }
            "slice::is_empty" | "Vec::is_empty" | "str::is_empty" | "String::is_empty" | "VecDeque::is_empty" => {
                format!("{}.len() == 0", atom(&a[0]))
            }
            "str::as_bytes" | "String::as_bytes" => {
                // Blood takes the type of the arms from a variable.
                let arms = a[0].starts_with("match ") && a[0].contains('\n');
                let text = if arms { self.temp("text", "view str", &a[0]) } else { a[0].clone() };
                format!("rs.bytes({text})")
            }
            "BTreeMap::is_empty" | "BTreeSet::is_empty" => {
                format!("{}({})", name.replace("BTree", "std.BTree").replace("::", "."), a[0])
            }
            "HashTable::len" => format!("rs.HashTable.len({})", a[0]),
            // As a value; `outside.rs` has the calls.
            "Finder::new" => match first.unwrap().kind() {
                ty::Slice(_) | ty::Array(..) => format!("std.slice.to_vec({})", a[0]),
                ty::Str => format!("std.slice.to_vec(rs.bytes({}))", a[0]),
                _ => return no(span, format!("`{name}` of `{}`", ts[0])),
            },
            "Vec::new" | "Vec::from" if name == "Vec::new" => self.empty(output, span)?,
            "String::new" => "\"\"".into(),
            "Option::is_some" | "Option::is_none" => {
                let mut x = a[0].clone();
                if x.trim_start_matches('(').starts_with("match ") && x.contains('\n') {
                    // Blood knows the type of such arms only from a variable.
                    let shown = self.tr.ty(ts[0].peel_refs(), span)?;
                    x = self.temp("found", &shown, &x);
                }
                format!("{} is {}", atom(&x), if name.ends_with("some") { ".Some(_)" } else { ".None" })
            }
            "Result::is_ok" => format!("{} is .Ok(_)", atom(&a[0])),
            "Result::is_err" => format!("{} is .Err(_)", atom(&a[0])),
            "str::trim_ascii" | "str::trim_ascii_start" | "str::trim_ascii_end" => {
                let which = name.strip_prefix("str::trim_ascii").unwrap();
                format!("rs.trim{which}_matches({}, {{ (c: u32) -> bool => rs.is_ascii_space(c) }})", a[0])
            }
            "str::trim" | "str::trim_start" | "str::trim_end" => {
                format!("rs.{}({})", name.strip_prefix("str::").unwrap(), a[0])
            }
            "str::to_string" | "str::to_owned" | "str::into_string" => {
                self.clone_text(&a[0], self.tr.tcx.types.str_, span)?
            }
            "str::parse" => {
                let ty::Adt(_, args) = output.kind() else { return no(span, "parse") };
                let to = args.type_at(0);
                let Some(t) = self.int_name(to).filter(|_| matches!(to.kind(), ty::Int(_) | ty::Uint(_))) else {
                    // `FromStr` of a type of the crate.
                    let tcx = self.tr.tcx;
                    let id =
                        tcx.all_local_trait_impls(()).keys().copied().find(|d| tcx.item_name(*d).as_str() == "FromStr");
                    if let Some(id) = id {
                        let method = tcx.associated_items(id).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
                        let (def, args) = self.resolve(method, tcx.mk_args(&[to.into()]), span)?;
                        if def.is_local() {
                            let name = self.tr.lone_instance(def, args, span)?;
                            self.calls.insert(name.clone());
                            return Ok(format!("{name}({})", a[0]));
                        }
                    }
                    return no(span, format!("parsing `{to}`"));
                };
                let f = self.int_method("parse", &t)?.unwrap();
                // A literal in one arm is a view only where the type says so.
                let text = if a[0].contains("match ") { self.temp("text", "view str", &a[0]) } else { a[0].clone() };
                format!("{f}({text})")
            }
            "Range::is_empty" => {
                let x = self.hold(&a[0], first.unwrap(), "range", span)?;
                format!("{x}.start >= {x}.end")
            }
            "ExactSizeIterator::len"
                if first.is_some_and(|t| matches!(t.kind(), ty::Adt(def, _) if def.did().is_local())) =>
            {
                let place = self.hold(&a[0], first.unwrap(), "iter", span)?;
                match self.stated_length(&place, first.unwrap(), span)? {
                    Some(len) => len,
                    None => return no(span, "the length of this iterator"),
                }
            }
            "Range::len" | "ExactSizeIterator::len" if first.is_some_and(|t| self.tr.adt_is(t, "Range")) => {
                let x = self.hold(&a[0], first.unwrap(), "range", span)?;
                let t = self.int_name(generic_first(first.unwrap())).unwrap_or("u64".into());
                format!("rs.span_{t}({x}.start, {x}.end)")
            }
            "Range::contains" => {
                let x = self.hold(&a[0], first.unwrap(), "range", span)?;
                let y = self.hold(&a[1], ts[1].peel_refs(), "item", span)?;
                format!("{y} >= {x}.start && {y} < {x}.end")
            }
            // A `RefCell` is its value: Blood refuses a change through a view.
            "RefCell::new" | "RefCell::into_inner" => a[0].clone(),
            "String::into_bytes" => format!("std.slice.to_vec(rs.bytes({}))", a[0].trim_start_matches("move ")),
            "String::from_utf8" => {
                format!("rs.string_from_utf8({})", a[0].strip_prefix("move ").unwrap_or(&a[0]))
            }
            "String::from_utf8_lossy" => format!("rs.from_utf8_lossy({})", a[0]),
            "String::from_utf16" => format!("rs.string_from_utf16({})", a[0]),
            "DecodeUtf16Error::unpaired_surrogate" => format!("{}.code", atom(&a[0])),
            "String::from_utf16_lossy" => format!("std.utf16.utf16_to_utf8_lossy({})", a[0]),
            "Cow::into_owned" if output.is_adt() && self.tr.adt_is(output, "String") => {
                format!("rs.CowStr.into_owned({})", self.passed(&a[0], ts[0]))
            }
            "Cow::into_owned" => format!("rs.Cow.into_owned({})", self.passed(&a[0], ts[0])),
            "slice::escape_ascii" => format!("rs.escape_ascii({})", a[0]),
            "slice::is_ascii" => format!("std.slice.all({}, {{ (x: u8) -> bool => x < 128 }})", a[0]),
            "str::is_ascii" => format!("std.text.is_ascii({})", a[0]),
            "str::eq_ignore_ascii_case" => format!("std.text.eq_ignore_ascii_case({}, {})", a[0], a[1]),
            "slice::eq_ignore_ascii_case" => format!("rs.eq_ignore_case({}, {})", a[0], a[1]),
            "Duration::from_micros" => format!("rs.nanoseconds({}, 1000)", a[0]),
            "Duration::from_millis" => format!("rs.nanoseconds({}, 1000000)", a[0]),
            "Duration::from_secs" => format!("rs.nanoseconds({}, 1000000000)", a[0]),
            "Cell::set" | "Cell::take" | "Cell::replace" if self.tr.owning_cell(ts[0]) => {
                let new = match name {
                    "Cell::take" => self.default_of(output, span)?,
                    _ => self.passed(&a[1], ts[1]),
                };
                if name == "Cell::set" && self.tr.dropped(ts[1]) != crate::host::Dropped::Never {
                    return no(span, "`Cell::set` where the old value must be dropped");
                }
                let of = self.tr.ty(generic_first(ts[0].peel_refs()), span)?;
                let old = format!("rs.RefCell.replace<{of}>({}, {new})", a[0]);
                if name != "Cell::set" {
                    return Ok(old);
                }
                self.push(format!("let _ = {old}"));
                "()".into()
            }
            "Cell::new" if self.tr.owning_cell(output) => {
                let of = self.tr.ty(ts[0], span)?;
                format!("rs.RefCell.new<{of}>({})", self.passed(&a[0], ts[0]))
            }
            "Cell::new" => format!("std.cell.Cell.new({})", a[0]),
            "Cell::get" => format!("{}.get()", atom(&a[0])),
            "Cell::set" => format!("{}.set({})", atom(&a[0]), a[1]),
            "Cell::take" => format!("{}.replace({})", atom(&a[0]), self.default_of(output, span)?),
            "Cell::replace" => format!("{}.replace({})", atom(&a[0]), a[1]),
            "bool::then_some" => {
                let shown = self.tr.ty(output, span)?;
                let (made, x) = self.buffer(|cx| cx.hold(&a[1], ts[1], "value", span))?;
                // The value may take what the condition looks at.
                let cond = if made.is_empty() { a[0].clone() } else { self.temp("holds", "bool", &a[0]) };
                self.out.extend(made);
                let mut otherwise = String::new();
                if self.tr.dropped(ts[1]) != crate::host::Dropped::Never {
                    for line in self.drops(&x, ts[1], span)? {
                        otherwise.push_str(&line);
                        otherwise.push('\n');
                    }
                }
                let x = self.passed(&x, ts[1]);
                self.temp("chosen", &shown, &format!("if {cond} {{ .Some({x}) }} else {{ {otherwise}.None }}"))
            }
            "Not::not" => {
                if ts[0].peel_refs().is_bool() {
                    negated(&a[0])
                } else {
                    format!("~{}", atom(&a[0]))
                }
            }
            "Neg::neg" => crate::exprs::negated(&a[0]),
            "Box::new" => format!("Box.new({})", a[0]),
            "Ordering::reverse" => format!("rs.Order.reverse({})", a[0]),
            "Ordering::then" => format!("rs.Order.then({}, {})", a[0], a[1]),
            "Ordering::is_eq" => format!("{} == .Equal", atom(&a[0])),
            "Ordering::is_ne" => format!("{} != .Equal", atom(&a[0])),
            "Ordering::is_lt" => format!("{} == .Less", atom(&a[0])),
            "Ordering::is_gt" => format!("{} == .Greater", atom(&a[0])),
            "Ordering::is_le" => format!("{} != .Greater", atom(&a[0])),
            "Ordering::is_ge" => format!("{} != .Less", atom(&a[0])),
            _ => {
                let op = match name {
                    "Add::add" => BinOp::Add,
                    "Sub::sub" => BinOp::Sub,
                    "Mul::mul" => BinOp::Mul,
                    "Div::div" => BinOp::Div,
                    "Rem::rem" => BinOp::Rem,
                    "BitAnd::bitand" => BinOp::BitAnd,
                    "BitOr::bitor" => BinOp::BitOr,
                    "BitXor::bitxor" => BinOp::BitXor,
                    "Shl::shl" => BinOp::Shl,
                    "Shr::shr" => BinOp::Shr,
                    _ => return no(span, format!("`{name}`")),
                };
                let (mut l, mut r) = (ts[0].peel_refs(), ts[1].peel_refs());
                if self.tr.adt_is(l, "Wrapping") {
                    if matches!(op, BinOp::Shl | BinOp::Shr) {
                        return no(span, format!("`{name}` on `{l}`"));
                    }
                    (l, r) = (generic_first(l), generic_first(r));
                }
                if self.tr.adt_is(l, "String") {
                    let text = self.temp("text", "str", &a[0]);
                    self.push(format!("std.text.push(mut {text}, {})", a[1]));
                    return Ok(format!("move {text}"));
                }
                if self.tr.is_time(l) || self.tr.is_time(r) {
                    let given = [(&*a[0], l), (&*a[1], r)];
                    return self.time_sum(name, given, output, span);
                }
                self.binary(op, l, r, &a[0], &a[1], span)?
            }
        })
    }

    pub fn show_plain(&mut self, kind: &str, x: &str, t: Ty<'tcx>, out: &str, span: Span) -> R<()> {
        self.show(kind, x, t, &crate::fmt::Spec::plain_spec(), out, span)
    }

    /// Keep a value from being computed at compile time or dropped.
    fn hidden(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let of = t.peel_refs();
        let sequence = matches!(of.kind(), ty::Slice(_) | ty::Array(..) | ty::Str)
            || ["Vec", "String"].iter().any(|n| self.tr.adt_is(of, n));
        if sequence {
            let held = if self.is_path(x.trim_start_matches("move ")) {
                x.to_owned()
            } else {
                let shown = self.tr.ty(t, span)?;
                let name = self.temp("kept", &shown, x);
                if t.is_ref() { name } else { format!("move {name}") }
            };
            let place = held.trim_start_matches("move ").to_owned();
            self.push(format!("let _ = {place}.len().black_box()"));
            // The items are used too, so that they are written.
            let bytes = matches!(of.kind(), ty::Str) || self.tr.adt_is(of, "String");
            let last = if bytes { format!("rs.bytes({place})") } else { place.clone() };
            let item = of.builtin_index().or_else(|| match of.kind() {
                ty::Adt(_, args) if !bytes => Some(args.type_at(0)),
                _ => None,
            });
            if bytes || item.is_some_and(|t| self.int_name(t).is_some()) {
                self.push(format!("if {place}.len() > 0 {{ let _ = {last}[{place}.len() - 1].black_box() }}"));
            }
            return Ok(held);
        }
        if let ty::Adt(def, _) = of.kind()
            && def.is_enum()
            && self.tr.is_copy(of)
            && def.variants().iter().all(|v| v.fields.is_empty())
        {
            let x = self.hold(x, of, "kept", span)?;
            let f = self.discriminant(of, *def, span)?;
            self.push(format!("let _ = {f}({x}).black_box()"));
            return Ok(x);
        }
        // Blood hides only scalars. The rest is a plain value, which changes no result.
        Ok(x.to_owned())
    }

    fn empty(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        // `[]` takes its type from its place, which a method call lacks.
        let _ = (t, span);
        Ok("[]".into())
    }

    pub fn converted(&mut self, from: Ty<'tcx>, to: Ty<'tcx>, x: &str, span: Span) -> R<String> {
        if from == to {
            return Ok(x.to_owned());
        }
        if (self.int_name(from).is_some() || from.is_bool()) && (self.int_name(to).is_some() || self.is_wide(to)) {
            // A `NonZero` is its number.
            let from = if self.tr.adt_is(from, "NonZero") { generic_first(from) } else { from };
            return self.cast(from, to, x, span);
        }
        if self.tr.is_anyhow(to) {
            return self.error_converted(x, from, span);
        }
        if let Some(text) = self.shared_made(to, Some(x), span)? {
            return Ok(text);
        }
        let of = from.peel_refs();
        if self.tr.adt_is(to, "String") {
            return match of.kind() {
                ty::Str if x.starts_with('"') => Ok(x.to_owned()),
                ty::Str if x.starts_with("match ") || x.starts_with("if ") => {
                    Ok(format!("{}.to_owned()", self.temp("text", "view str", x)))
                }
                ty::Str => self.clone_text(x, of, span),
                ty::Char => Ok(format!("std.text.from_scalar({x})")),
                _ if self.tr.adt_is(of, "String") => Ok(format!("{}.to_owned()", atom(x))),
                _ if self.tr.adt_is(of, "Box") => Ok(x.to_owned()),
                _ => no(span, format!("converting `{from}` to `{to}`")),
            };
        }
        if self.tr.named(to).is_some() {
            return self.name_from(x, from, to, span);
        }
        if self.tr.cow_of(to).is_some() {
            return self.cow_from(x, from, to, span);
        }
        if self.tr.adt_is(to, "Option") {
            return Ok(format!(".Some({x})"));
        }
        if let Some(text) = self.collection_from(x, from, to, span)? {
            return Ok(text);
        }
        if ["Vec", "Box", "Arc", "Rc"].iter().any(|n| self.tr.adt_is(to, n)) {
            if let (true, ty::Slice(item) | ty::Array(item, _)) = (from.is_ref(), of.kind()) {
                self.cloneable(*item, span)?;
            }
            return match of.kind() {
                ty::Array(..) if !from.is_ref() && x.starts_with('[') => Ok(x.to_owned()),
                ty::Str if self.tr.adt_is(to, "Vec") => Ok(format!("std.slice.to_vec(rs.bytes({x}))")),
                ty::Slice(_) => Ok(format!("std.slice.to_vec({x})")),
                ty::Array(item, _) => {
                    // The items are copied: Blood does not take an array apart.
                    self.cloneable(*item, span)?;
                    Ok(format!("std.slice.to_vec({})", x.strip_prefix("move ").unwrap_or(x)))
                }
                ty::Str if x.starts_with('"') => Ok(x.to_owned()),
                ty::Str => Ok(format!("{}.to_owned()", atom(x))),
                _ if self.tr.adt_is(of, "String") && self.tr.adt_is(to, "Vec") => {
                    Ok(format!("std.slice.to_vec(rs.bytes({x}))"))
                }
                _ if self.tr.adt_is(of, "Vec")
                    || self.tr.adt_is(of, "String") && self.tr.adt_is(to, "Box")
                    || self.tr.adt_is(of, "Box") =>
                {
                    Ok(x.to_owned())
                }
                _ => no(span, format!("converting `{from}` to `{to}`")),
            };
        }
        if self.tr.adt_is(to, "NonZero") || self.tr.adt_is(from, "NonZero") {
            return Ok(x.to_owned());
        }
        // An array and a tuple of its items.
        if let (ty::Array(item, _), ty::Tuple(ts)) | (ty::Tuple(ts), ty::Array(item, _)) = (from.kind(), to.kind())
            && self.tr.is_copy(*item)
        {
            let x = self.hold(x, from, "items", span)?;
            let parts: Vec<_> =
                (0..ts.len()).map(|i| if from.is_array() { format!("{x}[{i}]") } else { format!("{x}.{i}") }).collect();
            let list = parts.join(", ");
            return Ok(if from.is_array() { format!("({list})") } else { format!("[{list}]") });
        }
        self.convert(x, from, to, span)
    }

    pub fn default_of(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        Ok(match t.kind() {
            ty::Bool => "false".into(),
            ty::Int(_) | ty::Uint(_) | ty::Char => self.tr.scalar(t, 0),
            ty::Tuple(ts) if !ts.is_empty() => {
                format!("({})", ts.iter().map(|t| self.default_of(t, span)).collect::<R<Vec<_>>>()?.join(", "))
            }
            ty::Tuple(_) => "()".into(),
            ty::Ref(_, i, _) if i.is_str() => "\"\"".into(),
            ty::Ref(_, i, _) if matches!(self.tr.named(*i), Some(Named::OsStr | Named::BStr)) => {
                return Ok(self.no_bytes());
            }
            ty::Ref(_, i, _) if i.is_slice() => {
                if i.builtin_index() == Some(self.tr.tcx.types.u8) {
                    return Ok(self.no_bytes());
                }
                "[]".into()
            }
            ty::Array(item, n) => {
                let Some(n) = n.try_to_target_usize(self.tr.tcx) else { return no(span, "an array length") };
                let one = self.default_of(*item, span)?;
                if !self.tr.is_copy(*item) && n <= 32 {
                    // Blood repeats only what it can copy, and a default has no effects.
                    format!("[{}]", vec![one; n as usize].join(", "))
                } else {
                    format!("[{one}; {n}]")
                }
            }
            ty::Adt(..) if self.tr.adt_is(t, "Option") && !self.tr.function_places(t).is_empty() => {
                self.maybe_function(None, t, span)?
            }
            ty::Adt(def, args) => {
                if let Some(text) = self.shared_made(t, None, span)? {
                    return Ok(text);
                }
                if def.did().is_local() {
                    let tcx = self.tr.tcx;
                    let id = tcx.get_diagnostic_item(sym::Default).unwrap();
                    let method = tcx.associated_items(id).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
                    let (def, args) = self.resolve(method, tcx.mk_args(&[t.into()]), span)?;
                    if self.tr.copies_text(def) {
                        return self.call_local(def, args, &[], span);
                    }
                    let name = self.tr.lone_instance(def, args, span)?;
                    self.calls.insert(name.clone());
                    return Ok(format!("{name}()"));
                }
                if let Some(inner) = self.tr.cow_of(t).filter(|t| t.is_str() || t.is_slice()) {
                    let empty = if inner.is_str() { "\"\"" } else { "[]" };
                    return Ok(format!("{}.Owned({empty})", self.tr.ty(t, span)?));
                }
                match self.tr.tcx.item_name(def.did()).as_str() {
                    "Vec" => "[]".into(),
                    "String" => "\"\"".into(),
                    "Option" => ".None".into(),
                    "VecDeque" => "std.VecDeque.new()".into(),
                    _ if let Some(empty) = self.empty_collection(t) => {
                        self.tr.ty(t, span)?;
                        empty.into()
                    }
                    "Cell" => format!("std.cell.Cell.new({})", self.default_of(args.type_at(0), span)?),
                    "RefCell" => {
                        let value = self.default_of(args.type_at(0), span)?;
                        match self.tr.ref_cell(t) {
                            Some(inner) => format!("rs.RefCell.new<{}>({value})", self.tr.ty(inner, span)?),
                            None => value,
                        }
                    }
                    "PhantomData" => "()".into(),
                    "Range" if args.type_at(0).is_integral() => {
                        let zero = self.default_of(args.type_at(0), span)?;
                        format!("{} {{ start: {zero}, end: {zero} }}", self.tr.ty(t, span)?)
                    }
                    "Box" if args.type_at(0).is_sized(self.tr.tcx, self.tr.env()) => {
                        format!("Box.new({})", self.default_of(args.type_at(0), span)?)
                    }
                    "OsString" | "BString" => "[]".into(),
                    "FxBuildHasher" => "()".into(),
                    "RandomState" if self.tr.is_foldhash(t) => "()".into(),
                    _ if crate::outside::outside_type(&self.tr.path(def.did())) == Some("rs.XxHash3") => {
                        "rs.XxHash3.new(0)".into()
                    }
                    "PathBuf" => "rs.PathBuf.new([])".into(),
                    "Duration" => "0u64".into(),
                    "Box" | "Arc" | "Rc" if args.type_at(0).is_slice() => "[]".into(),
                    "Box" | "Arc" | "Rc" if args.type_at(0).is_str() => "\"\"".into(),
                    "Box" if args.type_at(0).is_sized(self.tr.tcx, self.tr.env()) => {
                        format!("Box.new({})", self.default_of(args.type_at(0), span)?)
                    }
                    _ => return no(span, format!("the default of `{t}`")),
                }
            }
            _ => return no(span, format!("the default of `{t}`")),
        })
    }

    fn int_call(
        &mut self,
        method: &str,
        generic: GenericArgsRef<'tcx>,
        a: &[String],
        ts: &[Ty<'tcx>],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let _ = generic;
        // `from_*` functions have the type only in their result.
        let own = match method {
            "from_le_bytes" | "from_be_bytes" | "from_ne_bytes" => output,
            "from_str_radix" => match output.kind() {
                ty::Adt(_, args) => args.type_at(0),
                _ => output,
            },
            _ => ts[0].peel_refs(),
        };
        if self.is_wide(own) {
            return match method {
                "wrapping_add" => self.binary(BinOp::Add, own, own, &a[0], &a[1], span),
                "wrapping_sub" => self.binary(BinOp::Sub, own, own, &a[0], &a[1], span),
                "wrapping_mul" => self.binary(BinOp::Mul, own, own, &a[0], &a[1], span),
                "rem_euclid" if matches!(own.kind(), ty::Uint(_)) => {
                    self.binary(BinOp::Rem, own, own, &a[0], &a[1], span)
                }
                "leading_zeros" | "trailing_zeros" | "count_ones" | "to_le_bytes" | "from_le_bytes" => {
                    if matches!(own.kind(), ty::Int(_)) {
                        return no(span, format!("`i128::{method}`"));
                    }
                    Ok(format!("rs.U128.{method}({})", a[0]))
                }
                "from_be_bytes" if matches!(own.kind(), ty::Uint(_)) => Ok(format!("rs.U128.from_be_bytes({})", a[0])),
                "from_str_radix" if matches!(own.kind(), ty::Uint(_)) => {
                    Ok(format!("rs.U128.from_str_radix({}, {})", a[0], a[1]))
                }
                _ => no(span, format!("`u128::{method}`")),
            };
        }
        let Some(t) = self.int_name(own) else { return no(span, format!("`{own}::{method}`")) };
        let x = atom(&a[0]);
        let count = |cx: &mut Self| cx.to_int(ts[1], &t, &a[1], span);
        let small = |text: String| if t == "u32" || t == "i32" { text } else { format!("{text}.to_u32()") };
        // Methods of a bare literal need its type.
        let x = if is_literal(&a[0]) { a[0].clone() } else { x };
        // Only an unsigned number counts its bits.
        let bits = match t.strip_prefix('i') {
            Some(size) => format!("{x}.to_u{size}()"),
            None => x.clone(),
        };
        Ok(match method {
            "wrapping_add" => self.binary(BinOp::Add, own, own, &a[0], &a[1], span)?,
            "wrapping_sub" => self.binary(BinOp::Sub, own, own, &a[0], &a[1], span)?,
            "wrapping_mul" => self.binary(BinOp::Mul, own, own, &a[0], &a[1], span)?,
            "wrapping_div" | "wrapping_rem" if t.starts_with('u') => self.binary(
                if method == "wrapping_div" { BinOp::Div } else { BinOp::Rem },
                own,
                own,
                &a[0],
                &a[1],
                span,
            )?,
            "wrapping_neg" => {
                if t.starts_with('u') {
                    format!("0{t} - {x}")
                } else {
                    crate::exprs::negated(&x)
                }
            }
            "wrapping_shl" => self.binary(BinOp::Shl, own, ts[1], &a[0], &a[1], span)?,
            "wrapping_shr" => self.binary(BinOp::Shr, own, ts[1], &a[0], &a[1], span)?,
            "wrapping_add_signed" | "wrapping_add_unsigned" => {
                format!("{x} + {}", atom(&self.to_int(ts[1], &t, &a[1], span)?))
            }
            "wrapping_sub_unsigned" => format!("{x} - {}", atom(&self.to_int(ts[1], &t, &a[1], span)?)),
            "rotate_left" => {
                let n = count(self)?;
                format!("{x}.rotate_left({})", unsuffixed(&n))
            }
            "rotate_right" => {
                let n = count(self)?;
                format!("{x}.rotate_right({})", unsuffixed(&n))
            }
            "isolate_lowest_one" if t.starts_with('u') => {
                let x = if self.is_path(&x) || is_literal(&x) { x } else { self.temp("bits", &t, &x) };
                format!("{x} & (0{t} - {x})")
            }
            "isolate_lowest_one" => {
                let x = if self.is_path(&x) || is_literal(&x) { x } else { self.temp("bits", &t, &x) };
                format!("{x} & -{x}")
            }
            "trailing_zeros" => small(format!("{bits}.trailing_zeros()")),
            "leading_zeros" => small(format!("{bits}.leading_zeros()")),
            "count_ones" => small(format!("{bits}.popcount()")),
            "count_zeros" => small(format!("(~{bits}).popcount()")),
            "trailing_ones" => small(format!("(~{bits}).trailing_zeros()")),
            "leading_ones" => small(format!("(~{bits}).leading_zeros()")),
            "swap_bytes" | "to_be" | "from_be" => match self.int_name(own).unwrap_or_default().strip_prefix('i') {
                // Only an unsigned number has it.
                Some(bits) => format!("{x}.to_u{bits}().swap_bytes().to_i{bits}()"),
                None => format!("{x}.swap_bytes()"),
            },
            "to_le" | "from_le" => a[0].clone(),
            "reverse_bits" => format!("{x}.reverse_bits()"),
            "isqrt" => format!("{x}.isqrt()"),
            "cast_signed" | "cast_unsigned" => {
                let to = self.int_name(output).unwrap();
                self.to_int(own, &to, &a[0], span)?
            }
            "is_positive" => format!("{x} > 0"),
            "is_negative" => format!("{x} < 0"),
            _ if method.starts_with("is_ascii") || method.contains("ascii_") => {
                self.ascii(method, &a[0], a.get(1), &t, output, span)?
            }
            _ => match self.int_method(method, &t)? {
                Some(f) => {
                    let list: Vec<_> = a.iter().map(|x| unsuffixed(x)).collect();
                    format!("{f}({})", list.join(", "))
                }
                None => return no(span, format!("`{t}::{method}`")),
            },
        })
    }

    fn ascii(
        &mut self,
        method: &str,
        x: &str,
        other: Option<&String>,
        t: &str,
        output: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let _ = output;
        let known = [
            "is_ascii",
            "is_ascii_digit",
            "is_ascii_alphabetic",
            "is_ascii_alphanumeric",
            "is_ascii_uppercase",
            "is_ascii_lowercase",
            "is_ascii_hexdigit",
            "is_ascii_whitespace",
            "is_ascii_punctuation",
            "is_ascii_graphic",
            "is_ascii_control",
            "to_ascii_lowercase",
            "to_ascii_uppercase",
            "eq_ignore_ascii_case",
        ];
        if !known.contains(&method) || !matches!(t, "u8" | "u32") {
            return no(span, format!("`{t}::{method}`"));
        }
        let wide = |x: &str| {
            if t == "u8" {
                if is_literal(x) { format!("{}u32", unsuffixed(x)) } else { format!("{}.to_u32()", atom(x)) }
            } else {
                x.to_owned()
            }
        };
        Ok(match (method, other) {
            ("eq_ignore_ascii_case", Some(y)) => {
                format!("rs.to_ascii_lowercase({}) == rs.to_ascii_lowercase({})", wide(x), wide(y))
            }
            _ if method.starts_with("to_") && t == "u8" => format!("rs.{method}({}).to_u8()", wide(x)),
            _ => format!("rs.{method}({})", wide(x)),
        })
    }

    fn char_call(&mut self, method: &str, a: &[String], ts: &[Ty<'tcx>], output: Ty<'tcx>, span: Span) -> R<String> {
        let _ = ts;
        Ok(match method {
            "is_whitespace" => format!("rs.is_whitespace({})", a[0]),
            "len_utf8" => format!("rs.char_len({})", a[0]),
            "is_digit" => format!("rs.to_digit({}, {}) is .Some(_)", a[0], a[1]),
            "to_digit" => format!("rs.to_digit({}, {})", a[0], a[1]),
            "is_control" => format!("rs.is_control({})", a[0]),
            "from_digit" => format!("rs.from_digit({}, {})", a[0], a[1]),
            "from_u32" => format!("rs.char_from({})", a[0]),
            _ => self.ascii(method, &a[0], a.get(1), "u32", output, span)?,
        })
    }

    pub fn closure_arg_text(&mut self, e: ExprId) -> R<String> {
        let clo = self.closure_of(e)?;
        self.closure_text(&clo, self.span(e))
    }

    // Text searches

    fn needle(&mut self, e: ExprId, span: Span) -> R<Needle> {
        if let ty::FnDef(def, _) = self.et(e).kind()
            && self.std_name(*def) == "path::is_separator"
        {
            return Ok(Needle::Test("{ (c: u32) -> bool => c == 47 }".into()));
        }
        let t = self.et(e);
        let of = t.peel_refs();
        Ok(match of.kind() {
            ty::Char => {
                let c = self.val(e)?;
                let c = if self.acts_in(e, &c) { self.hold(&c, of, "c", span)? } else { c };
                match unsuffixed(&c).parse::<u32>().ok().and_then(char::from_u32) {
                    Some(c) => Needle::Text(quote(&c.to_string())),
                    None => Needle::Text(format!("std.text.from_scalar({c})")),
                }
            }
            ty::Str => Needle::Text(self.view(e)?),
            ty::Adt(..) if self.tr.adt_is(of, "String") => Needle::Text(self.view(e)?),
            _ if self.tr.is_callable(of) => Needle::Test(self.closure_arg_text(e)?),
            ty::Array(c, _) | ty::Slice(c) if c.is_char() => {
                let list = self.view(e)?;
                if let Some(test) = crate::gaps::one_of(&list) {
                    return Ok(Needle::Test(test));
                }
                let list = if self.is_path(&list) {
                    list
                } else {
                    let shown = self.tr.ty(of, span)?;
                    self.temp("set", &shown, &list)
                };
                Needle::Test(format!("{{ (c: u32) -> bool => rs.contains({list}, c) }}"))
            }
            _ => return no(span, format!("searching text for `{t}`")),
        })
    }

    pub fn split_text(
        &mut self,
        kind: &str,
        base: &str,
        limit: Option<String>,
        pattern: ExprId,
        span: Span,
    ) -> R<String> {
        let needle = self.needle(pattern, span)?;
        let limit = limit.map_or("std.u64.MAX".into(), |l| unsuffixed(&l));
        // Hits that overlap are other ones from the end.
        if let ("rsplit", Needle::Text(n)) = (kind, &needle)
            && !self.et(pattern).is_char()
            && !(is_literal(n) && n.len() == 3)
        {
            return Ok(format!("rs.rsplit({base}, {n})"));
        }
        let text = match (kind, &needle) {
            ("split" | "splitn" | "rsplit" | "split_terminator", Needle::Text(n)) => {
                format!("rs.split({base}, {n}, {limit})")
            }
            ("split" | "splitn" | "rsplit" | "split_terminator", Needle::Test(n)) => {
                format!("rs.split_by({base}, {n}, {limit})")
            }
            _ => return no(span, format!("`str::{kind}`")),
        };
        Ok(match kind {
            "rsplit" => format!("rs.reversed({text})"),
            "split_terminator" => format!("rs.without_empty_end({text})"),
            _ => text,
        })
    }

    fn str_call(&mut self, method: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let known = [
            "find",
            "rfind",
            "contains",
            "starts_with",
            "ends_with",
            "strip_prefix",
            "strip_suffix",
            "split_once",
            "rsplit_once",
            "trim_matches",
            "trim_start_matches",
            "trim_end_matches",
            "replace",
            "matches",
        ];
        if !known.contains(&method) {
            return Ok(None);
        }
        let s = self.val(args[0])?;
        let s = if self.is_path(&s) || is_literal(&s) {
            s
        } else {
            let mut of = self.borrowed_arg(args[0]);
            loop {
                of = match &self.thir[of].kind {
                    ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => self.peel(*arg),
                    ExprKind::Call { args, .. } if self.lookup_call(of).is_some_and(|c| c.0 == "Deref::deref") => {
                        self.peel(args[0])
                    }
                    _ => break,
                };
            }
            // A text that nobody else owns lives in the variable.
            let owned = self.tr.adt_is(self.et(of), "String") && !self.is_place(of);
            self.temp("s", if owned { "str" } else { "view str" }, &s)
        };
        let needle = self.needle(args[1], span)?;
        let shown = self.tr.ty(output, span)?;
        let held = |cx: &mut Self, n: &str| {
            if is_literal(n) || cx.is_path(n) {
                n.to_owned()
            } else {
                cx.temp("needle", if n.starts_with("std.text.from") { "str" } else { "view str" }, n)
            }
        };
        Ok(Some(match (method, needle) {
            ("find", Needle::Text(n)) => format!("rs.find({s}, {n}, 0)"),
            ("find", Needle::Test(n)) => format!("rs.find_char({s}, 0, {n})"),
            ("rfind", Needle::Text(n)) => format!("(try std.text.rfind({s}, {n})).ok()"),
            ("rfind", Needle::Test(n)) => format!("rs.rfind_char({s}, {n})"),
            ("contains", Needle::Text(n)) => format!("std.text.contains({s}, {n})"),
            ("contains", Needle::Test(n)) => format!("rs.find_char({s}, 0, {n}) is .Some(_)"),
            ("starts_with", Needle::Text(n)) => format!("std.text.starts_with({s}, {n})"),
            ("ends_with", Needle::Text(n)) => format!("std.text.ends_with({s}, {n})"),
            ("starts_with", Needle::Test(n)) => format!("rs.starts_with_char({s}, {n})"),
            ("strip_prefix", Needle::Text(n)) => {
                let n = held(self, &n);
                self.temp(
                    "rest",
                    &shown,
                    &format!(
                        "if std.text.starts_with({s}, {n}) {{ .Some({s}[{n}.len()..{s}.len()]) }} else {{ .None }}"
                    ),
                )
            }
            ("strip_suffix", Needle::Text(n)) => {
                let n = held(self, &n);
                self.temp(
                    "rest",
                    &shown,
                    &format!(
                        "if std.text.ends_with({s}, {n}) {{ .Some({s}[0..{s}.len() - {n}.len()]) }} else {{ .None }}"
                    ),
                )
            }
            ("ends_with", Needle::Test(n)) => format!("rs.ends_with_char({s}, {n})"),
            ("strip_prefix" | "strip_suffix", Needle::Test(n)) => {
                self.temp("rest", &shown, &format!("rs.{method}_char({s}, {n})"))
            }
            ("split_once" | "rsplit_once", Needle::Text(n)) => {
                let n = held(self, &n);
                let find = if method == "split_once" {
                    format!("rs.find({s}, {n}, 0)")
                } else {
                    format!("(try std.text.rfind({s}, {n})).ok()")
                };
                let at = self.fresh("at");
                self.temp("parts", &shown, &format!("match {find} {{\n.Some({at}) => .Some(({s}[0..{at}], {s}[{at} + {n}.len()..{s}.len()]))\n.None => .None\n}}"))
            }
            ("trim_matches" | "trim_start_matches" | "trim_end_matches", n) => {
                let test = match n {
                    Needle::Test(n) => n,
                    Needle::Text(n) if n.len() == 3 || n.starts_with("\"\\") && n.len() == 4 => {
                        format!("{{ (c: u32) -> bool => c == std.text.scalar_at({n}, 0) }}")
                    }
                    Needle::Text(n) if method != "trim_matches" => {
                        let side = method.strip_suffix("_matches").unwrap();
                        return Ok(Some(format!("rs.{side}_text({s}, {n})")));
                    }
                    Needle::Text(_) => return no(span, format!("`{method}` with a text")),
                };
                if method == "trim_start_matches" && (test.contains("(set") || !self.loops.is_empty()) {
                    // Blood takes the text for a view of the list too, or of the test, which ends in this turn.
                    let s = if self.is_path(&s) { s } else { self.temp("text", "view str", &s) };
                    let at = self.temp("at", "u64", &format!("rs.trim_start_at({s}, {test})"));
                    return Ok(Some(format!("{s}[{at}..]")));
                }
                format!("rs.{method}({s}, {test})")
            }
            ("replace", Needle::Test(n)) => {
                let to = self.view(args[2])?;
                format!("rs.replace_chars({s}, {n}, {to})")
            }
            ("replace", Needle::Text(n)) => {
                let to = self.view(args[2])?;
                let s = self.no_view(s);
                // Blood finds nothing by an empty text.
                let found = n.starts_with("std.text.from") || is_literal(&n) && n != "\"\"";
                format!("{}.replace({s}, {n}, {to})", if found { "std.text" } else { "rs" })
            }
            ("split_once" | "rsplit_once", Needle::Test(n)) => {
                let find = if method == "split_once" {
                    format!("rs.find_char({s}, 0, {n})")
                } else {
                    format!("rs.rfind_char({s}, {n})")
                };
                let at = self.fresh("at");
                let after = format!("{at} + rs.char_len(std.text.scalar_at({s}, {at}))");
                self.temp("parts", &shown, &format!("match {find} {{\n.Some({at}) => .Some(({s}[0..{at}], {s}[{after}..{s}.len()]))\n.None => .None\n}}"))
            }
            _ => return no(span, format!("`str::{method}` with this pattern")),
        }))
    }

    // Option and Result

    /// `match` on an `Option` or `Result`: the text of each arm's value.
    pub fn fork(
        &mut self,
        subject: &str,
        good: (&str, &str),
        yes: impl FnOnce(&mut Self, &str) -> R<String>,
        bad: (&str, &str),
        other: impl FnOnce(&mut Self, &str) -> R<String>,
    ) -> R<String> {
        let one = |cx: &mut Self,
                   (variant, hint): (&str, &str),
                   f: Box<dyn FnOnce(&mut Self, &str) -> R<String> + '_>|
         -> R<String> {
            let name = if hint.is_empty() { String::new() } else { cx.fresh(hint) };
            if !name.is_empty() {
                cx.items.insert(name.clone());
                cx.same_function(subject, &name);
                if variant == "Some" && subject.starts_with("rs.text_view(") {
                    cx.see_view(&format!("{name}: str"));
                }
                if variant == "Some" && cx.is_view(&format!("{subject}?")) {
                    cx.see_view(&name);
                }
            }
            let (mut lines, value) = cx.buffer(|cx| f(cx, &name))?;
            // Or the value is a name for what holds such a view.
            let named = format!("let {value}: ");
            let views = |l: &String| l.lines().next().is_some_and(|l| l.starts_with(&named) && l.contains("view str"));
            if value.starts_with("checked") || value.starts_with("rs.text_view(checked") || lines.iter().any(views) {
                cx.checked_before(&mut lines, &value);
            }
            let pattern = if name.is_empty() && variant == "Some" {
                ".Some(_)".to_owned()
            } else if name.is_empty() {
                format!(".{variant}")
            } else {
                format!(".{variant}({name})")
            };
            if lines.is_empty() && !value.contains('\n') {
                return Ok(format!(
                    "{pattern} => {}",
                    if value.starts_with("return") || value.starts_with("rs.panic") {
                        format!("{{ {value} }}")
                    } else {
                        value
                    }
                ));
            }
            lines.push(value);
            Ok(format!("{pattern} => {}", braces(&lines)))
        };
        let first = one(self, good, Box::new(yes))?;
        let second = one(self, bad, Box::new(other))?;
        Ok(format!("match {} {{\n{first}\n{second}\n}}", on(subject)))
    }

    /// The type and text of what an `Option` in a place holds, if it has a cell in it: Blood would
    /// copy what a pattern binds.
    fn part_with_cell(&mut self, place: Option<&str>, item: Ty<'tcx>, span: Span) -> R<Option<(String, String)>> {
        let Some(place) = place.filter(|p| self.is_path(p)) else { return Ok(None) };
        if !item.is_ref() || !self.tr.has_boxed_once(item.peel_refs()) {
            return Ok(None);
        }
        let shown = self.tr.ty(item.peel_refs(), span)?;
        Ok(Some((format!("view {shown}"), format!("rs.payload<{shown}>({place})"))))
    }

    /// The second argument of a method, after the first one.
    fn second(&mut self, first: &mut String, args: &[ExprId]) -> R<String> {
        let (lines, text) = self.buffer(|cx| cx.val(args[1]))?;
        // What a borrow of a place refers to can't change while the default is made.
        let place = self.is_path(first)
            && self
                .lookup_call(args[0])
                .is_some_and(|(name, _)| matches!(name.as_str(), "Option::as_ref" | "Result::as_ref"));
        if !place && !lines.is_empty()
            || !place && (self.acts_in(args[1], &text) || self.acts_in(args[0], first)) && !is_literal(&text)
        {
            self.settle_operand(args[0], first)?;
        }
        self.out.extend(lines);
        Ok(text)
    }

    fn option_call(&mut self, method: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let of = self.et(args[0]);
        let whole = of.peel_refs();
        let ty::Adt(_, generic) = whole.kind() else { return Ok(None) };
        let item = generic.type_at(0);
        if let Some(same) = self.same_option(method, args[0], whole)? {
            return Ok(Some(same));
        }
        if method == "map"
            && let Some(found) = self.function_within(args, whole, output, span)?
        {
            return Ok(Some(found));
        }
        let result = self.tr.adt_is(whole, "Result");
        let good = if result { "Ok" } else { "Some" };
        let error = if result { Some(generic.type_at(1)) } else { None };
        let shown = if is_mut(output) || self.has_mut(output) { String::new() } else { self.tr.ty(output, span)? };
        let wants_mut = self.has_mut(output);
        if matches!(method, "is_some" | "is_none")
            && let Some(found) = self.is_found(self.borrowed_arg(args[0]))?
        {
            return Ok(Some(if method == "is_some" { found } else { format!("!{found}") }));
        }
        if matches!(method, "is_some" | "is_none")
            && let lookup = self.borrowed_arg(args[0])
            && (self.is_mut_lookup(lookup) || self.is_local_lookup(lookup))
            && let Some((cond, _)) = self.mut_lookup(lookup)?
        {
            return Ok(Some(if method == "is_some" { cond } else { format!("!({cond})") }));
        }
        if method == "is_some_and"
            && let Some(holds) = self.mut_is_some_and(args, span)?
        {
            return Ok(Some(holds));
        }
        if method == "map"
            && !wants_mut
            && !is_mut(output)
            && (self.is_mut_lookup(args[0]) || self.is_local_lookup(args[0]))
        {
            let open = self.refills.len();
            let of = generic_first(self.et(args[0]));
            let Some((cond, place)) = self.mut_lookup(args[0])? else { return no(span, "this lookup") };
            if self.refills.len() != open {
                return no(span, "`map` on a value that was taken out of a map");
            }
            let clo = self.closure_of(args[1])?;
            let (mut lines, value) = self.buffer(|cx| cx.apply(&clo, vec![(place, of)], span))?;
            lines.push(format!(".Some({})", unsuffixed(&value)));
            let text = format!("if {cond} {} else {{ .None }}", braces(&lines));
            let mapped = self.temp("mapped", &shown, &text);
            return Ok(Some(if self.tr.is_copy(output) { mapped } else { format!("move {mapped}") }));
        }
        if method == "map"
            && let Some(mapped) = self.map_taken(args, output, span)?
        {
            return Ok(Some(mapped));
        }
        // Methods on the place itself.
        match method {
            "take_if" => {
                let place = self.mut_place(args[0])?;
                let place = self.settled_place(&place)?;
                let of = self.et(args[0]).peel_refs();
                let shown = self.tr.ty(of, span)?;
                let clo = self.closure_of(args[1])?;
                let given = self.closure_sig(&clo, span)?.0[0];
                if !self.tr.is_copy(of) && self.tr.holds_view(of) {
                    return no(span, "`take_if` of a value that holds a reference");
                }
                let taken = self.temp("taken", &shown, ".None");
                let item = self.fresh("item");
                let keep = if self.tr.is_copy(of) { item.clone() } else { format!("move {item}") };
                let (lines, ()) = self.buffer(|cx| {
                    let test = cx.apply(&clo, vec![(item.clone(), given)], span)?;
                    let test = cx.temp("takes", "bool", &test);
                    cx.push(format!("if {test} {{ {taken} = .Some({keep}) }} else {{ {place} = .Some({keep}) }}"));
                    Ok(())
                })?;
                self.push(format!(
                    "match move std.mem.replace(mut {place}, .None) {{\n.Some({item}) => {}\n.None => {{}}\n}}",
                    braces(&lines)
                ));
                return Ok(Some(taken));
            }
            "take" | "replace" | "insert" | "as_mut" | "get_or_insert" | "get_or_insert_with" => {
                if method == "as_mut" {
                    return no(span, format!("`Option::{method}` here"));
                }
                if method.starts_with("get_or") || method == "insert" {
                    // The `&mut` itself is not used here.
                    let _ = self.fill(&format!("Option::{method}"), args, span)?;
                    return Ok(Some("()".into()));
                }
                let place = self.mut_place(args[0])?;
                let new = if method == "take" { ".None".to_owned() } else { format!(".Some({})", self.val(args[1])?) };
                let of = self.et(args[0]).peel_refs();
                let item = generic_first(of);
                if item.is_ref() || self.tr.is_copy(item) && self.tr.holds_view(item) {
                    // A generic function takes no views.
                    let shown = self.tr.ty(of, span)?;
                    let old = self.temp("old", &shown, &place);
                    self.push(format!("{place} = {new}"));
                    return Ok(Some(old));
                }
                if let Some(old) = self.swapped(&place, &new, self.et(args[0]).peel_refs(), span)? {
                    return Ok(Some(old));
                }
                return Ok(Some(format!("std.mem.replace(mut {place}, {new})")));
            }
            "as_deref" if self.tr.named(item) == Some(crate::paths::Named::PathBuf) => {
                return Ok(Some(format!("rs.PathBuf.lent({})", self.steady(args[0])?)));
            }
            "as_deref" if !result && self.tr.cow_of(item).is_some_and(|t| t.is_slice()) => {
                return Ok(Some(format!("rs.Cow.lent({})", self.steady(args[0])?)));
            }
            "as_deref" if !result && self.tr.adt_is(item, "String") => {
                return Ok(Some(format!("rs.text_view({})", self.steady(args[0])?)));
            }
            "as_deref"
                if !result
                    && (self.tr.adt_is(item, "Vec")
                        || matches!(
                            self.tr.named(item),
                            Some(crate::paths::Named::OsString | crate::paths::Named::BString)
                        )
                        || self.tr.adt_is(item, "Box") && generic_first(item).is_slice()) =>
            {
                return Ok(Some(format!("rs.list_view({})", self.steady(args[0])?)));
            }
            "as_deref" if !result && self.tr.shared_of(item).is_some() && self.tr.sole_of(item).is_none() => {
                return Ok(Some(format!("rs.Arc.lent({})", self.steady(args[0])?)));
            }
            "as_deref"
                if !result
                    && self.tr.adt_is(item, "Box")
                    && matches!(generic_first(item).kind(), ty::Adt(def, _) if def.did().is_local())
                    && !self.tr.by_value(generic_first(item))
                    && !self.tr.refers(generic_first(item)) =>
            {
                return Ok(Some(format!("rs.lent_box({})", self.steady(args[0])?)));
            }
            "as_ref" | "as_deref" | "copied" | "cloned" | "as_slice" => {
                let text = self.val(args[0])?;
                if method == "as_slice" {
                    return no(span, "`Option::as_slice`");
                }
                let same = match method {
                    "as_ref" => {
                        // `&Option<T>` is a view of the whole, `Option<&T>` a value that holds one.
                        self.tr.by_value(item) || item.is_ref()
                    }
                    "copied" | "cloned" => self.tr.by_value(item.peel_refs()),
                    _ => item.is_ref(),
                };
                if same {
                    return Ok(Some(text));
                }
                let copied = matches!(method, "copied" | "cloned");
                if method == "cloned"
                    && let Err(refused) = self.cloneable(item.peel_refs(), span)
                {
                    if !self.is_path(&text) {
                        return Err(refused);
                    }
                    let (mut lines, one) = self.buffer(|cx| cx.clone_text("item", item.peel_refs(), span))?;
                    lines.push(format!(".Some({one})"));
                    let shown = self.tr.ty(item.peel_refs(), span)?;
                    let made = format!("match {text} {{\n.Some(item) => {}\n.None => .None\n}}", braces(&lines));
                    return Ok(Some(format!("move {}", self.temp("cloned", &format!("Option<{shown}>"), &made))));
                }
                // What is lent of a value made here must stay after the `match`.
                let from = self.borrowed_arg(args[0]);
                let whole = self.et(from);
                let text = if method == "as_deref" && self.tr.adt_is(item, "Box") {
                    self.seen_whole(from, text, span)?
                } else {
                    text
                };
                let made = !copied && !whole.is_ref() && !self.is_path(&text) && !self.is_place(from);
                let text = if made {
                    if self.tr.dropped(whole) != crate::host::Dropped::Never {
                        return no(span, format!("`{method}` of a value that is dropped after it"));
                    }
                    let shown = self.tr.ty(whole, span)?;
                    self.temp("whole", &shown, &text)
                } else {
                    text
                };
                let root = text.split('.').next().unwrap_or("");
                let cells = method == "as_ref" && !result && self.tr.holds_cell(item, &mut Default::default());
                if cells && text.contains('.') && !self.tr.holds_view(item) {
                    return Ok(Some(format!("rs.look({text})")));
                }
                let given = self.is_param(root);
                let pair = matches!(item.kind(), ty::Tuple(_));
                let struct_ = !item.is_ref() && crate::arm_parts::is_local(item) && !self.tr.is_copy(item);
                let kept = pair && text.contains('[')
                    || struct_
                    || !given
                        && (self.items.contains(root)
                            || self.is_view(root)
                            || text.contains(").")
                            || self.output().is_some_and(|t| self.tr.refers(t)));
                if method == "as_ref"
                    && !result
                    && (text.contains('.')
                        && (kept || !self.loops.is_empty() || self.is_path(&text) && text.matches('.').count() > 1)
                        || !self.loops.is_empty() && self.is_path(&text)
                        || !given && self.returns.is_some())
                    && (!self.tr.holds_view(item) || pair)
                {
                    // Blood takes what an arm finds in a part of a view for the arm's own.
                    return Ok(Some(format!("rs.as_ref({text})")));
                }
                let inner = item.builtin_deref(true).unwrap_or(item);
                if method == "as_ref" && !result && self.tr.adt_is(item, "Vec") && self.is_path(&text) {
                    let of = generic_first(item);
                    if of.is_ref() && !of.peel_refs().is_str() && !of.peel_refs().is_slice() {
                        // Blood gives no view of a list of views out of an arm, but a slice of it.
                        let list = format!("Option<[{}]>", self.tr.ty(of, span)?);
                        let text = format!("match {text} {{\n.Some(v) => .Some(v[..])\n.None => .None\n}}");
                        return Ok(Some(self.temp("found", &list, &text)));
                    }
                }
                let own = method == "as_deref" && !result && crate::arm_parts::is_local(item);
                let text = if own && text.contains('.') && !self.tr.holds_view(item) {
                    format!("rs.as_ref({text})")
                } else {
                    text
                };
                let text = self.fork(
                    &text,
                    (good, "v"),
                    |cx, v| {
                        let owned = match inner.kind() {
                            // Blood copies no array out of a view of it.
                            ty::Array(_, n) if copied => {
                                let n = n.try_to_target_usize(cx.tr.tcx).filter(|&n| n <= 64);
                                let n = n.ok_or((span, "copying an array of more than 64 items".to_owned()))?;
                                let list: Vec<_> = (0..n).map(|i| format!("{v}[{i}]")).collect();
                                format!("[{}]", list.join(", "))
                            }
                            ty::Ref(..) if copied => v.to_owned(),
                            _ if copied && cx.tr.is_copy(inner) => cx.copy_of(v),
                            _ if copied => cx.clone_text(v, inner, span)?,
                            _ if method == "as_deref" && cx.tr.named(inner).is_some() => {
                                cx.name_bytes(v, inner, span)?
                            }
                            _ if method == "as_deref" && cx.tr.cow_of(inner).is_some() => {
                                cx.cow_view(cx.tr.cow_of(inner).unwrap(), v)
                            }
                            _ if method == "as_deref"
                                && item.boxed_ty().is_some_and(|t| t.is_sized(cx.tr.tcx, cx.tr.env())) =>
                            {
                                if cx.keeps_views {
                                    // See `pattern_name`.
                                    let shown = cx.tr.ty(item, span)?;
                                    let within = cx.temp("within", &format!("view {shown}"), v);
                                    return Ok(format!(".{good}({within}.view())"));
                                }
                                format!("{v}.view()")
                            }
                            _ if method == "as_deref"
                                && let Some(part) = cx.own_deref(v, inner) =>
                            {
                                part
                            }
                            _ => v.to_owned(),
                        };
                        Ok(format!(".{good}({owned})"))
                    },
                    if result { ("Err", "e") } else { ("None", "") },
                    |_, e| Ok(if result { format!(".Err({e})") } else { ".None".into() }),
                )?;
                return Ok(Some(self.kept("found", &shown, &text, output)));
            }
            _ => {}
        }
        if method == "map_or"
            && let Some(value) = self.each_way(args, output, span)?
        {
            return Ok(Some(value));
        }
        if wants_mut || self.has_mut(whole) && !self.tr.all_beside(whole) {
            return no(span, format!("`{method}` on `{whole}`"));
        }
        let bad: (&str, &str) = if result { ("Err", "e") } else { ("None", "") };
        let failure = move |e: &str| if result { format!(".Err({e})") } else { ".None".to_owned() };
        if matches!(method, "is_some" | "is_none" | "is_ok" | "is_err") {
            return Ok(None);
        }
        if method == "map_or_else"
            && let Some(copied) = self.copied_unaligned(args)?
        {
            return self.apply(&copied, vec![("()".into(), self.tr.tcx.types.unit)], span).map(Some);
        }
        let mut subject = match self.lent_option(args[0]) {
            Some(place) if matches!(method, "map" | "map_or" | "map_or_else") => self.val(place)?,
            // Blood gives no view of a box out of an arm.
            Some(place) if matches!(method, "is_some_and" | "and_then") && item.peel_refs().is_box() => {
                self.val(place)?
            }
            // Nor of a list.
            Some(place) if method == "is_some_and" && self.tr.adt_is(item.peel_refs(), "Vec") => self.val(place)?,
            _ => self.val(args[0])?,
        };
        // The place of what is looked at, if it is one.
        let looked = match self.lent_option(args[0]) {
            Some(_) if matches!(method, "map" | "map_or" | "map_or_else") => Some(subject.clone()),
            _ => None,
        };
        if subject.starts_with('.') {
            subject = format!("{}{subject}", self.tr.ty(whole, span)?);
        }
        subject = self.named_none(subject, whole, span)?;
        let lent = subject.starts_with("rs.unwrap(") && self.tr.holds_view(whole);
        if bare_choice(&subject) || lent {
            // Blood knows the type of such arms only from a variable.
            let shown = self.tr.ty(whole, span)?;
            subject = self.temp("found", &shown, &subject);
        }
        if !result && self.tr.is_viewed(item, span) {
            self.see_view(&format!("{subject}?"));
        }
        let give = |cx: &Self, v: &str, t: Ty<'tcx>| match t.kind() {
            // Views given back by both arms are named, not copied.
            ty::Tuple(ts) if cx.tr.is_copy(t) && cx.tr.holds_view(t) && cx.is_path(v) => {
                format!("({})", (0..ts.len()).map(|i| format!("{v}.{i}")).collect::<Vec<_>>().join(", "))
            }
            _ => cx.passed(v, t),
        };
        let alone = |cx: &mut Self, v: &str| cx.handed(v, output, span);
        Ok(Some(match method {
            "unwrap" | "expect" if !result => {
                let message = if method == "expect" { Some(self.view(args[1])?) } else { None };
                // In a loop, Blood takes views that come out of a function for some that leave the turn.
                if !item.is_ref() && !(!self.loops.is_empty() && self.tr.holds_view(item)) {
                    let text = match message {
                        Some(m) => format!("rs.expect({subject}, {m})"),
                        None => format!("rs.unwrap({subject})"),
                    };
                    return self.with_functions(&subject, text, item, span).map(Some);
                }
                let message = message.unwrap_or("\"called `Option::unwrap()` on a `None` value\"".into());
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |_, v| Ok(v.to_owned()),
                    bad,
                    |_, _| Ok(format!("rs.panic<{shown}>({message})")),
                )?;
                self.with_functions(&subject, text, item, span)?
            }
            "unwrap" | "expect" | "expect_err" | "unwrap_err" => {
                let message = if method.starts_with("expect") {
                    self.view(args[1])?
                } else {
                    quote(&format!(
                        "called `Result::{method}()` on an `{}` value",
                        if method == "unwrap" { "Err" } else { "Ok" }
                    ))
                };
                let error = error.unwrap();
                let (yes, no_) =
                    if method.ends_with("_err") { (("Err", "e"), ("Ok", "v")) } else { (("Ok", "v"), ("Err", "e")) };
                let shown_t = if method.ends_with("_err") { item } else { error };
                let text = self.fork(
                    &subject,
                    yes,
                    |cx, v| alone(cx, v),
                    no_,
                    |cx, e| {
                        let text = cx.temp("message", "str", &message);
                        cx.push(format!("std.text.push(mut {text}, \": \")"));
                        cx.show_plain("debug", e, shown_t, &text, span)?;
                        Ok(format!("rs.panic<{shown}>({text})"))
                    },
                )?;
                if method.ends_with("_err") { text } else { self.with_functions(&subject, text, item, span)? }
            }
            "unwrap_or" => {
                let other = self.second(&mut subject, args)?;
                let list = output.is_ref()
                    && (self.tr.adt_is(output.peel_refs(), "Vec")
                        || self.tr.named(output.peel_refs()) == Some(crate::paths::Named::BString));
                let other = if list && self.is_path(&other) && !self.is_view(&other) {
                    // An arm would make a slice of the list.
                    self.temp("other", &shown, &other)
                } else {
                    other
                };
                let kept = self.tr.dropped(output) == crate::host::Dropped::Never;
                let given = other.strip_prefix("move ").filter(|x| kept && self.is_path(x));
                let text = if let Some(given) = given.map(str::to_owned) {
                    // It is moved only where it is the value.
                    self.fork(
                        &subject,
                        (good, "v"),
                        |cx, v| alone(cx, v),
                        (bad.0, if result { "_" } else { "" }),
                        |_, _| Ok(format!("move {given}")),
                    )?
                } else if is_literal(&other) || self.is_path(&other) && !other.contains('[') {
                    self.fork(
                        &subject,
                        (good, "v"),
                        |cx, v| alone(cx, v),
                        (bad.0, if result { "_" } else { "" }),
                        |cx, _| if is_literal(&other) { Ok(unsuffixed(&other)) } else { alone(cx, &other) },
                    )?
                } else {
                    // Rust evaluates it either way.
                    let other = self.hold(&other, output, "other", span)?;
                    self.fork(
                        &subject,
                        (good, "v"),
                        |cx, v| alone(cx, v),
                        (bad.0, if result { "_" } else { "" }),
                        |cx, _| alone(cx, &other),
                    )?
                };
                if list {
                    let name = self.temp("list", &shown, &text);
                    self.see_view(&name);
                    name
                } else if other.starts_with('"') && output.is_ref() {
                    // Blood takes the literal for a `str` that is owned where a call lends the result.
                    self.temp("text", &shown, &text)
                } else {
                    text
                }
            }
            "unwrap_or_default" => self.fork(
                &subject,
                (good, "v"),
                |cx, v| alone(cx, v),
                (bad.0, if result { "_" } else { "" }),
                |cx, _| cx.default_of(output, span),
            )?,
            "unwrap_or_else" => {
                let clo = self.closure_of(args[1])?;
                self.fork(
                    &subject,
                    (good, "v"),
                    |cx, v| alone(cx, v),
                    bad,
                    |cx, e| {
                        let given = if result { vec![(e.to_owned(), error.unwrap())] } else { Vec::new() };
                        cx.apply(&clo, given, span)
                    },
                )?
            }
            "is_err_and" => {
                let clo = self.closure_of(args[1])?;
                let error = error.unwrap();
                let text = self.fork(
                    &subject,
                    bad,
                    |cx, e| cx.apply(&clo, vec![(e.to_owned(), error)], span),
                    (good, "_"),
                    |_, _| Ok("false".into()),
                )?;
                self.kept("holds", &shown, &text, output)
            }
            "map" | "and_then" | "is_some_and" | "is_ok_and" | "is_none_or" | "inspect" => {
                let clo = self.closure_of(args[1])?;
                let part = self.part_with_cell(looked.as_deref(), item, span)?;
                let missing = match method {
                    "is_some_and" | "is_ok_and" => Some("false"),
                    "is_none_or" => Some("true"),
                    _ => None,
                };
                let text = self.fork(
                    &subject,
                    (good, if part.is_some() { "" } else { "v" }),
                    |cx, v| {
                        let v = &part.map_or_else(|| v.to_owned(), |(t, text)| cx.temp("part", &t, &text));
                        if method == "inspect" {
                            let by_ref = Ty::new_imm_ref(cx.tr.tcx, cx.tr.tcx.lifetimes.re_erased, item);
                            let text = cx.apply(&clo, vec![(v.to_owned(), by_ref)], span)?;
                            if text != "()" {
                                cx.push(text);
                            }
                            return Ok(format!(".{good}({})", give(cx, v, item)));
                        }
                        let text = cx.apply(&clo, vec![(v.to_owned(), item)], span)?;
                        Ok(if method == "map" { format!(".{good}({})", unsuffixed(&text)) } else { text })
                    },
                    (bad.0, if result && missing.is_some() { "_" } else { bad.1 }),
                    |_, e| Ok(missing.map_or_else(|| failure(e), str::to_owned)),
                )?;
                self.kept(if missing.is_some() { "holds" } else { "mapped" }, &shown, &text, output)
            }
            "map_or" | "map_or_else" => {
                let list = item.is_ref() && self.tr.adt_is(item.peel_refs(), "Vec");
                let slice = list && output.is_ref() && output.peel_refs().is_slice();
                let other = if method == "map_or" {
                    let other = self.second(&mut subject, args)?;
                    Ok(if is_literal(&other) || self.is_path(&other) && !other.contains('[') {
                        unsuffixed(&other)
                    } else {
                        self.hold(&other, output, "other", span)?
                    })
                } else {
                    Err(self.closure_of(args[1])?)
                };
                let clo = self.closure_of(args[2])?;
                let part = self.part_with_cell(looked.as_deref(), item, span)?;
                let text = self.fork(
                    &subject,
                    (good, if part.is_some() { "" } else { "v" }),
                    |cx, v| {
                        let v = &part.map_or_else(|| v.to_owned(), |(t, text)| cx.temp("part", &t, &text));
                        if slice {
                            cx.see_view(v);
                        }
                        cx.apply(&clo, vec![(v.to_owned(), item)], span).map(|t| unsuffixed(&t))
                    },
                    bad,
                    |cx, e| match &other {
                        Ok(text) => Ok(text.clone()),
                        Err(clo) => {
                            let given = if result { vec![(e.to_owned(), error.unwrap())] } else { Vec::new() };
                            cx.apply(clo, given, span)
                        }
                    },
                )?;
                self.kept("mapped", &shown, &text, output)
            }
            "filter" => {
                let clo = self.closure_of(args[1])?;
                let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, item);
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |cx, v| {
                        let test = cx.apply(&clo, vec![(v.to_owned(), by_ref)], span)?;
                        Ok(format!("if {} {{ .Some({}) }} else {{ .None }}", on(&test), give(cx, v, item)))
                    },
                    bad,
                    |_, _| Ok(".None".into()),
                )?;
                if !self.tr.function_places(whole).is_empty() {
                    let kept = self.temp("kept", &shown, &text);
                    self.same_function(&subject, &kept);
                    return Ok(Some(kept));
                }
                self.kept("kept", &shown, &text, output)
            }
            "or" => {
                let other = self.second(&mut subject, args)?;
                let other = self.kept("other", &shown, &other, output);
                let text = self.fork(
                    &subject,
                    (good, "v"),
                    |cx, v| Ok(format!(".{good}({})", give(cx, v, item))),
                    (bad.0, if result { "_" } else { "" }),
                    |_, _| Ok(other),
                )?;
                self.kept("either", &shown, &text, output)
            }
            "or_else" => {
                let clo = self.closure_of(args[1])?;
                let text = self.fork(
                    &subject,
                    (good, "v"),
                    |cx, v| Ok(format!(".{good}({})", give(cx, v, item))),
                    bad,
                    |cx, e| {
                        let given = if result { vec![(e.to_owned(), error.unwrap())] } else { Vec::new() };
                        cx.apply(&clo, given, span)
                    },
                )?;
                self.kept("either", &shown, &text, output)
            }
            "ok_or" => {
                let other = self.second(&mut subject, args)?;
                let t = self.et(args[1]);
                let other = self.hold(&other, t, "error", span)?;
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |cx, v| Ok(format!(".Ok({})", give(cx, v, item))),
                    bad,
                    |cx, _| Ok(format!(".Err({})", give(cx, &other, t))),
                )?;
                self.kept("checked", &shown, &text, output)
            }
            "ok_or_else" => {
                let clo = self.closure_of(args[1])?;
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |cx, v| Ok(format!(".Ok({})", give(cx, v, item))),
                    bad,
                    |cx, _| Ok(format!(".Err({})", cx.apply(&clo, Vec::new(), span)?)),
                )?;
                self.kept("checked", &shown, &text, output)
            }
            "map_err" => {
                let clo = self.closure_of(args[1])?;
                let text = self.fork(
                    &subject,
                    ("Ok", "v"),
                    |cx, v| Ok(format!(".Ok({})", give(cx, v, item))),
                    bad,
                    |cx, e| Ok(format!(".Err({})", cx.apply(&clo, vec![(e.to_owned(), error.unwrap())], span)?)),
                )?;
                self.kept("checked", &shown, &text, output)
            }
            "ok" if subject.starts_with(".Ok(") => format!("{shown}.Some({}", &subject[4..]),
            "ok" => {
                let text = self.fork(
                    &subject,
                    ("Ok", "v"),
                    |cx, v| Ok(format!(".Some({})", give(cx, v, item))),
                    ("Err", "_"),
                    |_, _| Ok(".None".into()),
                )?;
                self.kept("found", &shown, &text, output)
            }
            "err" => {
                let text = self.fork(
                    &subject,
                    ("Err", "e"),
                    |cx, v| Ok(format!(".Some({})", give(cx, v, error.unwrap()))),
                    ("Ok", "_"),
                    |_, _| Ok(".None".into()),
                )?;
                self.kept("found", &shown, &text, output)
            }
            "zip" => {
                let other = self.second(&mut subject, args)?;
                let t = self.et(args[1]);
                let (ty::Adt(_, o), true) = (t.kind(), self.tr.is_copy(t) && self.tr.is_copy(whole)) else {
                    return no(span, "`Option::zip`");
                };
                let _ = o;
                let shown_t = self.tr.ty(t, span)?;
                let other = self.temp("other", &shown_t, &other);
                let w = self.fresh("w");
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |_, v| Ok(format!("if {other} is .Some({w}) {{ .Some(({v}, {w})) }} else {{ .None }}")),
                    bad,
                    |_, _| Ok(".None".into()),
                )?;
                self.kept("pair", &shown, &text, output)
            }
            "flatten" => {
                let text = self.fork(
                    &subject,
                    ("Some", "v"),
                    |cx, v| {
                        // Blood keeps a view of an `Option` in one arm only as it is.
                        let views = cx.tr.is_copy(item) && cx.tr.holds_view(item);
                        Ok(if views { v.to_owned() } else { give(cx, v, item) })
                    },
                    bad,
                    |_, _| Ok(".None".into()),
                )?;
                self.kept("flat", &shown, &text, output)
            }
            "transpose" => {
                let ty::Adt(_, parts) = item.kind() else { unreachable!() };
                let parts: Vec<_> = parts.types().collect();
                let (yes, bad_one) = if result { (("Some", "v"), ("None", "")) } else { (("Ok", "v"), ("Err", "e")) };
                let text = self.fork(
                    &subject,
                    (good, "part"),
                    |cx, part| {
                        cx.fork(
                            part,
                            yes,
                            |cx, v| {
                                let v = give(cx, v, parts[0]);
                                Ok(if result { format!(".Some(.Ok({v}))") } else { format!(".Ok(.Some({v}))") })
                            },
                            bad_one,
                            |cx, e| {
                                Ok(if result { ".None".into() } else { format!(".Err({})", give(cx, e, parts[1])) })
                            },
                        )
                    },
                    bad,
                    |cx, e| {
                        Ok(if result {
                            format!(".Some(.Err({}))", give(cx, e, error.unwrap()))
                        } else {
                            ".Ok(.None)".into()
                        })
                    },
                )?;
                self.kept("turned", &shown, &text, output)
            }
            _ => return no(span, format!("`{}::{method}`", if result { "Result" } else { "Option" })),
        }))
    }

    /// `Display::fmt` or `Debug::fmt` of a text whose type is not `str`, which knows the caller's width.
    fn fmt_of_text(&mut self, name: &str, x: &str, of: Ty<'tcx>, f: &str, span: Span) -> R<Option<String>> {
        let bytes = self.tr.is_byte_text(of);
        Ok(match name {
            "Debug::fmt" if bytes => {
                Some(format!("rs.push_debug_bytes(mut {f}.out, {})", self.name_bytes(x, of, span)?))
            }
            "Display::fmt" if self.tr.cow_of(of).is_some_and(|t| t.is_str()) => {
                Some(format!("rs.push_padded(mut {f}.out, rs.CowStr.view({x}), {f}.spec)"))
            }
            _ => None,
        })
    }

    /// Name a value whose arms take their type from its place.
    pub fn kept(&mut self, base: &str, shown: &str, text: &str, t: Ty<'tcx>) -> String {
        if shown == "()" {
            self.push(text.to_owned());
            return "()".into();
        }
        let name = self.temp(base, shown, text);
        if self.tr.is_copy(t) || t.is_ref() { name } else { format!("move {name}") }
    }

    fn has_mut(&self, t: Ty<'tcx>) -> bool {
        t.walk().any(|a| a.as_type().is_some_and(is_mut))
    }

    // Everything else

    pub fn is_function(&self, e: ExprId) -> bool {
        self.tr.is_callable(self.et(e))
    }

    /// Text for a slot that keeps it: a slice needs a name first.
    pub fn stored(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if t.is_ref() && !self.is_path(text) && !is_literal(text) || t.is_ref() && text.contains('[') {
            let shown = self.tr.ty(t, span)?;
            return Ok(self.temp("part", &shown, text));
        }
        let whole = t.peel_refs();
        if t.is_ref() && self.is_path(text) && self.items.contains(text.split('.').next().unwrap()) {
            // The name of a loop's item is no view by itself, nor is a part of it.
            let shown = self.tr.ty(t, span)?;
            if shown.starts_with("view ") && !whole.is_str() {
                return Ok(self.temp("part", &shown, text));
            }
            // The same for a tuple with views in it, which is lent as it is.
            if text.contains('.') || matches!(whole.kind(), ty::Tuple(_)) && self.tr.holds_view(whole) {
                return Ok(format!("{text}.clone()"));
            }
            if shown == "view str" {
                return Ok(self.temp("part", &shown, text));
            }
        }
        if t.is_ref() && (whole.is_str() || whole.is_slice()) && self.fixed.contains(text) {
            // Blood keeps nothing that a parameter views, but a copy of the view.
            return Ok(format!("{text}.clone()"));
        }
        if !t.is_ref() && self.tr.is_copy(t) && self.tr.holds_view(t) && text.ends_with(']') {
            let shown = self.tr.ty(t, span)?;
            return Ok(self.temp("part", &shown, text));
        }
        if t.is_ref() && t.peel_refs().is_str() && text.starts_with('"') {
            // A literal is text of its own, not a view.
            return Ok(self.temp("part", "view str", text));
        }
        Ok(unsuffixed(text))
    }

    /// A model that may have nothing to say. Then it must have written nothing,
    /// or the arguments would run twice.
    fn tried(&mut self, span: Span, model: impl FnOnce(&mut Self) -> R<Option<String>>) -> R<Option<String>> {
        let before = self.out.len();
        let text = model(self)?;
        if text.is_none() && self.out.len() != before {
            return no(span, "a call that was half translated");
        }
        Ok(text)
    }

    pub fn std_call(&mut self, e: ExprId, def: DefId, generic: GenericArgsRef<'tcx>, args: &[ExprId]) -> R<String> {
        let span = self.span(e);
        let t = self.et(e);
        let name = self.std_name(def);
        if name == "slice::iter" && self.tr.unread_slice(t).is_some() {
            return self.unread_iter(args[0]);
        }
        // The number of groups of `as_chunks`.
        if matches!(name.as_str(), "slice::len" | "slice::is_empty")
            && let Some(pipe) = self.pipe_place(args[0])
            && let Some(count) = self.length(&pipe)?
        {
            return Ok(if name == "slice::len" { count } else { format!("{} == 0", atom(&count)) });
        }
        if let Some(text) = self.rayon_call(&name, def, args, t, span)? {
            return Ok(text);
        }
        let name = crate::parallel::serial_name(&name);
        let (owner, method) = name.split_once("::").unwrap_or(("", &name));
        let method = method.to_owned();
        self.clones(def, generic, span)?;
        self.check_exchange(args, span)?;
        if let Some(text) = self.lazy_value(&name, args, span)? {
            return Ok(text);
        }
        if let Some(text) = self.tried(span, |cx| cx.error_call(def, generic, args, t, span))? {
            return Ok(text);
        }
        if let Some((def, args_of)) = self.copying_from(&name, args, t, span)? {
            return self.call_local(def, args_of, args, span);
        }
        if let Some(text) = self.tried(span, |cx| cx.map_call(def, args, t, span))? {
            return Ok(text);
        }
        if let Some(text) = self.tried(span, |cx| cx.host_call(def, args, t, span))? {
            return Ok(text);
        }
        if let Some(text) = self.tried(span, |cx| cx.file_call(def, args, t, span))? {
            return Ok(text);
        }
        if let Some(text) = self.lock_call(e, &name, args, span)? {
            return Ok(text);
        }
        if let Some(text) = self.location_call(def, span)? {
            return Ok(text);
        }
        if let Some(text) = self.thread_call(&name, args, span)? {
            return Ok(text);
        }
        if name == "bool::then_some" && self.tr.maybe_signature(t).is_some() {
            return self.function_if(args[0], args[1]);
        }
        if let Some(text) = self.tried(span, |cx| cx.gap_call(&name, args, t, span))? {
            return Ok(text);
        }
        if let Some(text) = self.outside_call(def, generic, args, t, span)? {
            return Ok(text);
        }
        if name == "int::checked_sub" {
            // Below it is outside of it, where the program stops.
            if let Some(text) = self.distance(args[0], args[1])? {
                return Ok(format!("Option<u64>.Some({text})"));
            }
        }
        if let Some(text) = self.table_call(&name, args, t, span)? {
            return Ok(text);
        }
        if let Some(text) = self.entry_call(&name, args, t, span)? {
            return Ok(text);
        }
        let of_rows = |t: Ty<'tcx>| self.tr.is_rows(t.peel_refs());
        if of_rows(t) || args.iter().any(|&a| of_rows(self.et(a))) {
            // Nothing may put a `&mut` in, or take one out.
            let plain = ["new", "default", "with_capacity", "len", "is_empty", "iter", "index", "index_mut", "deref"];
            if !plain.contains(&method.as_str()) {
                return no(span, format!("`{name}` on a list of `&mut`"));
            }
        }
        if let Some(text) = self.hash_call(&name, args, t, span)? {
            return Ok(text);
        }
        if let Some(text) = self.tried(span, |cx| cx.collection_call(&name, args, t, span))? {
            return Ok(text);
        }
        if let Some(text) = self.any_call(def, generic, args, t, span)? {
            return Ok(text);
        }
        if let Some(text) = self.tried(span, |cx| cx.shared_call(def, args, t, span))? {
            return Ok(text);
        }
        match owner {
            "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator"
                if self.tr.is_iterator(self.et(args[0]).peel_refs())
                    || !matches!(method.as_str(), "len" | "is_empty")
                    || method == "len" && self.pipe_place(args[0]).is_some()
                    || method == "len" && self.makes_iterator(self.borrowed_arg(args[0])) =>
            {
                if self.tr.is_iterator(t) {
                    return no(span, "an iterator as a value");
                }
                let method = if method == "nth_back" { return no(span, "`nth_back`") } else { method };
                if let Some(text) = self.tried(span, |cx| cx.consume(&method, e, args, span))? {
                    return Ok(text);
                }
            }
            "Peekable" => {
                if let Some(text) = self.tried(span, |cx| cx.consume(&method, e, args, span))? {
                    return Ok(text);
                }
            }
            "Extend" | "FromIterator" => {
                if owner == "FromIterator" {
                    let pipe = self.into_pipe_any(args[0])?;
                    return self.collect(pipe, t, span);
                }
                let place = self.mut_place(args[0])?;
                let into = self.et(args[0]).peel_refs();
                let source = self.et(args[1]);
                // A whole slice or vector goes in at once.
                let of = source.peel_refs();
                if self.tr.adt_is(into, "Vec")
                    && !self.tr.is_iterator(source)
                    && (matches!(of.kind(), ty::Slice(_) | ty::Array(..)) || self.tr.adt_is(of, "Vec"))
                {
                    let item = generic_first(into);
                    if self.tr.is_copy(item) {
                        let text = if source.is_ref() { self.val(args[1])? } else { self.place(args[1])? };
                        let bytes = item == self.tr.tcx.types.u8;
                        if self.tr.refers(item) {
                            self.extend_views(&place, &text, item, span)?;
                            return Ok("()".into());
                        }
                        return Ok(extend(bytes, &place, &self.sliced(bytes, &text)));
                    }
                }
                let pipe = self.into_pipe_any(args[1])?;
                let pipe = self.added(pipe, args[0], span)?;
                let item = pipe.item;
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| cx.put(into, &place, &x, item, span))?;
                return Ok("()".into());
            }
            "Result" if matches!(&*method, "is_ok" | "is_err") && self.is_catch(args[0]) => {
                let text = self.traps(args[0], span)?;
                return Ok(if method == "is_ok" { format!("!{text}") } else { text });
            }
            "Option" | "Result" => {
                if let Some(text) = self.tried(span, |cx| cx.option_call(&method, args, t, span))? {
                    return Ok(text);
                }
            }
            "str" => {
                if let Some(text) = self.tried(span, |cx| cx.str_call(&method, args, t, span))? {
                    return Ok(text);
                }
            }
            "panicking" | "rt" => return self.panicking(&method, args, span),
            "Drop" => return no(span, "`Drop`"),
            _ => {}
        }
        if let Some(text) = self.tried(span, |cx| cx.effect(&name, e, args, generic, span))? {
            return Ok(text);
        }
        let texts = self.operands(args, |cx, _, e| if cx.is_function(e) { Ok(String::new()) } else { cx.val(e) })?;
        let types: Vec<_> = args.iter().map(|e| self.et(*e)).collect();
        self.simple(&name, generic, &texts, &types, t, span)
    }

    /// Models that change a place, take a closure, or read their arguments in their own way.
    fn effect(
        &mut self,
        name: &str,
        e: ExprId,
        args: &[ExprId],
        generic: GenericArgsRef<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let t = self.et(e);
        let _ = generic;
        let item = |cx: &Self, e: ExprId| {
            let of = cx.et(e).peel_refs();
            of.builtin_index().unwrap_or_else(|| generic_first(of))
        };
        // Texts of all arguments; a `&mut` is the text of its place.
        macro_rules! texts {
            () => {
                self.operands(args, |cx, _, e| if cx.is_function(e) { Ok(String::new()) } else { cx.val(e) })?
            };
        }
        let unit = |cx: &mut Self, line: String| {
            cx.push(line);
            Ok(Some("()".to_owned()))
        };
        Ok(Some(match name {
            "hint::must_use" => self.val(args[0])?,
            "IntoIterator::into_iter" if self.tr.stored_iterator(t) => {
                let of = self.et(args[0]);
                if self.tr.stored_iterator(of) {
                    return self.val(args[0]).map(Some);
                }
                if of.is_ref() || !self.tr.adt_is(of, "Vec") {
                    return no(span, format!("keeping an iterator over `{of}`"));
                }
                format!("rs.IntoIter.new({})", self.val(args[0])?)
            }
            "converts::from_utf8" => {
                let bytes = self.val(args[0])?;
                let text = {
                    let text = format!("rs.from_utf8({bytes})");
                    self.checked_text("Result<str, rs.Utf8Error>", ".Ok(\"\")", &text)
                };
                format!("rs.utf8_view({text})")
            }
            "RefCell::borrow" | "RefCell::borrow_mut" => return no(span, "a borrow of a `RefCell` that is kept"),
            "Deref::deref" if self.cell_of(args[0]).is_some() => {
                let cell = self.cell_of(args[0]).unwrap();
                if let Some(inner) = self.tr.ref_cell(self.et(cell).peel_refs()) {
                    let change = self.lookup_call(self.borrowed_arg(args[0])).unwrap().0.ends_with("mut");
                    return self.borrow_cell(cell, inner, change).map(Some);
                }
                self.borrowed_alone(self.borrowed_arg(args[0]), span)?;
                self.place(cell)?
            }
            "Vec::resize_with" => {
                let v = self.mut_place(args[0])?;
                let of = item(self, args[0]);
                let count = self.val(args[1])?;
                let count = if is_literal(&count) { count } else { self.temp("count", "u64", &count) };
                let clo = self.closure_of(args[2])?;
                let (mut lines, text) = self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
                let text = self.passed(&text, of);
                lines.push(format!("{v}.push({})", unsuffixed(&text)));
                let count = unsuffixed(&count);
                self.push(format!("{v}.truncate({count})"));
                return unit(self, format!("while {v}.len() < {count} {}", braces(&lines)));
            }
            "String::extend_from_within" => {
                let v = self.mut_place(args[0])?;
                let (low, high) = self.bounds(args[1], span)?;
                let low = if low.is_empty() { "0".to_owned() } else { low };
                let high = if high.is_empty() { format!("{v}.len()") } else { high };
                let part = self.temp("part", "str", &format!("{v}[{low}..{high}].clone()"));
                return unit(self, format!("std.text.push(mut {v}, {part})"));
            }
            "str::get" => {
                let s = self.val(args[0])?;
                let s = if self.is_path(&s) || is_literal(&s) { s } else { self.temp("s", "view str", &s) };
                if self.et(args[1]).is_usize() {
                    return no(span, "`str::get` of an index");
                }
                let (low, high) = self.bounds(args[1], span)?;
                let low = if low.is_empty() { "0".to_owned() } else { unsuffixed(&low) };
                let high = if high.is_empty() { format!("{s}.len()") } else { unsuffixed(&high) };
                format!("std.text.get_view({s}, {low}, {high})")
            }
            "slice::strip_prefix" | "slice::strip_suffix" => {
                let base = self.steady(args[0])?;
                let end = self.steady(args[1])?;
                let shown = self.tr.ty(t, span)?;
                let (test, part) = if name.ends_with("prefix") {
                    ("starts_with", format!("{base}[{end}.len()..{base}.len()]"))
                } else {
                    ("ends_with", format!("{base}[0..{base}.len() - {end}.len()]"))
                };
                self.temp("rest", &shown, &format!("if rs.{test}({base}, {end}) {{ .Some({part}) }} else {{ .None }}"))
            }
            "array::from_fn" => {
                let ty::Array(of, n) = t.kind() else { return no(span, "`from_fn`") };
                let Some(n) = n.try_to_target_usize(self.tr.tcx) else { return no(span, "an array length") };
                let clo = self.closure_of(args[0])?;
                let usize_ = self.tr.tcx.types.usize;
                if n <= 16 {
                    let mut list = Vec::new();
                    for i in 0..n {
                        let text = self.apply(&clo, vec![(format!("{i}u64"), usize_)], span)?;
                        let held = self.hold(&text, *of, "x", span)?;
                        list.push(self.passed(&held, *of));
                    }
                    format!("[{}]", list.join(", "))
                } else {
                    if self.int_name(*of).is_none() && !of.is_bool() {
                        return no(span, format!("a long array of `{of}`"));
                    }
                    let shown = self.tr.ty(t, span)?;
                    let zero = self.default_of(*of, span)?;
                    let made = self.temp("array", &shown, &format!("[{zero}; {n}]"));
                    let i = self.fresh("i");
                    let (mut lines, text) = self.buffer(|cx| cx.apply(&clo, vec![(i.clone(), usize_)], span))?;
                    lines.push(format!("{made}[{i}] = {text}"));
                    self.push(format!("for {i} in 0..{n} {}", braces(&lines)));
                    made
                }
            }
            "Formatter::debug_list"
            | "Formatter::debug_tuple"
            | "Formatter::debug_struct"
            | "Formatter::debug_set"
            | "Formatter::debug_map" => return no(span, format!("`{name}` that is kept")),
            "DebugList::finish" | "DebugTuple::finish" | "DebugStruct::finish" | "DebugInner::finish" => {
                self.debug_chain(args[0], span)?;
                ".Ok(())".into()
            }
            "Vec::push" => {
                if self.puts_back(args) {
                    return no(span, "pushing a part of what was popped from the same list of references");
                }
                let a = texts!();
                let of = self.et(args[1]);
                if of.is_ref() && of.peel_refs().is_slice() && self.in_param(&a[0]) {
                    let list = self.uncoerced(args[1]);
                    if let ExprKind::Array { fields } = &self.thir[list].kind
                        && of.peel_refs().builtin_index() != Some(self.tr.tcx.types.u8)
                    {
                        let what = if fields.is_empty() { "`&[]`" } else { "a list of constants" };
                        return no(span, format!("{what} kept in what a function is lent"));
                    }
                }
                let list = of.is_ref() && (of.peel_refs().is_str() || of.peel_refs().is_slice());
                // `&x.name[..]`
                let field = a[1].split_once("[..").filter(|(field, end)| *end == format!("{field}.len()]"));
                let field = field.map_or(a[1].as_str(), |(field, _)| field);
                let vec = of.peel_refs().is_slice() && self.tr.adt_is(self.listed_in(args[1]), "Vec");
                let x = if list && (vec || field.contains('.')) && self.is_path(field) {
                    // Blood takes a field for what it owns, not for a view of that.
                    let shown = self.tr.ty(of, span)?;
                    self.temp("part", &shown, field)
                } else {
                    self.stored(&a[1], of, span)?
                };
                let copied = self.is_view(&crate::texts::own_texts(&a[0]));
                let x = if copied {
                    crate::gaps::owned_text(x.strip_suffix(".clone()").unwrap_or(&x))
                } else {
                    self.passed(&x, of)
                };
                return unit(self, format!("{}.push({x})", a[0]));
            }
            "Vec::split_off" => {
                let a = texts!();
                format!("rs.split_off(mut {}, {})", a[0], unsuffixed(&a[1]))
            }
            "Vec::pop" => {
                let v = self.mut_place(args[0])?;
                format!("{v}.try_pop()")
            }
            "Vec::clear" | "String::clear" => {
                let v = self.mut_place(args[0])?;
                return unit(
                    self,
                    if name == "Vec::clear" { format!("{v}.clear()") } else { format!("std.text.clear(mut {v})") },
                );
            }
            "Vec::truncate" => {
                let a = texts!();
                return unit(self, format!("{}.truncate({})", a[0], unsuffixed(&a[1])));
            }
            "Vec::reserve" | "Vec::reserve_exact" => {
                let a = texts!();
                return unit(self, format!("{}.reserve({})", a[0], unsuffixed(&a[1])));
            }
            "Vec::shrink_to_fit" | "String::reserve" | "String::shrink_to_fit" => {
                let _ = texts!();
                "()".into()
            }
            "Vec::insert" | "Vec::remove" | "Vec::swap_remove" => {
                let mut a = texts!();
                let method = name.strip_prefix("Vec::").unwrap();
                if method == "insert" {
                    let of = self.et(args[2]);
                    let x = self.stored(&a[2], of, span)?;
                    a[2] = self.passed(&x, of);
                    if of.is_ref() && of.peel_refs().is_slice() && self.is_path(&a[2]) && !a[2].contains('[') {
                        a[2].push_str("[..].clone()");
                    }
                }
                let list = a[1..].iter().map(|x| unsuffixed(x)).collect::<Vec<_>>().join(", ");
                let text = format!("rs.{method}(mut {}, {list})", a[0]);
                if method == "insert" { return unit(self, text) } else { text }
            }
            "Vec::append" => {
                let a = texts!();
                let of = item(self, args[0]);
                if self.tr.is_copy(of) && self.tr.refers(of) {
                    // Blood swaps no value with a view in it.
                    self.extend_views(&a[0], &a[1], of, span)?;
                    return unit(self, format!("{} = []", a[1]));
                }
                return unit(self, format!("{}.append_move(std.mem.replace(mut {}, []))", a[0], a[1]));
            }
            "Vec::extend_from_within" => {
                let v = self.mut_place(args[0])?;
                let of = item(self, args[0]);
                self.cloneable(of, span)?;
                let (low, high) = self.bounds(args[1], span)?;
                let shown = self.tr.ty(of, span)?;
                let part =
                    self.temp("part", &format!("Vec<{shown}>"), &format!("std.slice.to_vec({v}[{low}..{high}])"));
                return unit(self, extend(of == self.tr.tcx.types.u8, &v, &part));
            }
            "Vec::extend_from_slice" => {
                let mut a = texts!();
                let bytes = item(self, args[0]) == self.tr.tcx.types.u8;
                if a[1].starts_with("if ") || a[1].starts_with("match ") {
                    let arms = a[1].lines().map(|l| l.trim_start().rsplit(" => ").next().unwrap());
                    if arms.filter(|l| l.starts_with("b\"")).count() > 1 {
                        // Literals of different lengths are one type only where it is said.
                        a[1] = self.temp("bytes", "[u8]", &a[1]);
                    }
                }
                let of = item(self, args[0]);
                if self.tr.is_copy(of) && self.tr.refers(of) {
                    self.extend_views(&a[0], &a[1], of, span)?;
                    return Ok(Some("()".into()));
                }
                return unit(self, extend(bytes, &a[0], &self.sliced(bytes, &a[1])));
            }
            "Vec::resize" => {
                let a = texts!();
                if !self.tr.is_copy(item(self, args[0])) {
                    return no(span, "`resize` with values that are not `Copy`");
                }
                return unit(self, format!("rs.resize(mut {}, {}, {})", a[0], unsuffixed(&a[1]), unsuffixed(&a[2])));
            }
            "Vec::with_capacity" => {
                let size = self.is_size(args[0]);
                let sizes = std::mem::replace(&mut self.sizing, size);
                let a = texts!();
                self.sizing = sizes;
                let shown = self.tr.ty(t, span)?;
                let inner = shown.strip_prefix("Vec").unwrap_or("").to_owned();
                let of = self.tr.tcx.layout_of(self.tr.env().as_query_input(generic_first(t)));
                let size = of.map_or(1, |l| l.size.bytes()).max(1);
                let count = unsuffixed(&a[0]).to_owned();
                // A number of things that there are needs no check.
                let known = is_literal(&count) || count.ends_with(".len()");
                let count = if known { count } else { format!("rs.capacity({count}, {size})") };
                format!("Vec.with_capacity{inner}({count})")
            }
            "String::with_capacity" => {
                let size = self.is_size(args[0]);
                let sizes = std::mem::replace(&mut self.sizing, size);
                let a = texts!();
                self.sizing = sizes;
                let count = unsuffixed(&a[0]).to_owned();
                if !is_literal(&count) && !count.ends_with(".len()") {
                    self.push(format!("let _ = rs.capacity({count}, 1)"));
                }
                "\"\"".into()
            }
            "Vec::dedup" => {
                let v = self.mut_place(args[0])?;
                if !self.tr.derived_eq(item(self, args[0])) {
                    return no(span, "`dedup` with an `==` written by hand");
                }
                return unit(self, format!("{v}.dedup()"));
            }
            "Vec::dedup_by_key" | "Vec::dedup_by" => {
                let v = self.mut_place(args[0])?;
                let clo = self.closure_of(args[1])?;
                let of = item(self, args[0]);
                let shown = self.tr.ty(of, span)?;
                if name == "Vec::dedup_by" {
                    if !self.tr.is_copy(of) {
                        if self.tr.dropped(of) != crate::host::Dropped::Never {
                            return no(span, "`dedup_by` of values that must be dropped");
                        }
                        // The items move to a new list, whose last one the closure may change.
                        let sig = self.closure_sig(&clo, span)?;
                        let list = format!("Vec<{shown}>");
                        let items = self.temp("items", &list, &format!("std.mem.replace(mut {v}, [])"));
                        let given = self.fresh("given");
                        let (lines, ()) = self.buffer(|cx| {
                            let x = cx.temp("x", &shown, &format!("move {given}"));
                            let (lines, ()) = cx.buffer(|cx| {
                                let last = cx.temp("last", "u64", &format!("{v}.len() - 1"));
                                let places = vec![(x.clone(), sig.0[0]), (format!("{v}[{last}]"), sig.0[1])];
                                let same = cx.apply(&clo, places, span)?;
                                cx.push(format!("if {same} {{ continue }}"));
                                Ok(())
                            })?;
                            cx.push(format!("if {v}.len() > 0 {}", braces(&lines)));
                            cx.push(format!("{v}.push(move {x})"));
                            Ok(())
                        })?;
                        self.push(format!("for {given} in move {items} {}", braces(&lines)));
                        return Ok(Some("()".to_owned()));
                    }
                    // The closure may change both items.
                    let sig = self.closure_sig(&clo, span)?;
                    let kept = self.temp("kept", "u64", "0");
                    let i = self.fresh("i");
                    let (lines, ()) = self.buffer(|cx| {
                        let x = cx.temp("x", &shown, &format!("{v}[{i}]"));
                        let (lines, ()) = cx.buffer(|cx| {
                            let last = cx.temp("last", &shown, &format!("{v}[{kept} - 1]"));
                            let same = cx.apply(&clo, vec![(x.clone(), sig.0[0]), (last.clone(), sig.0[1])], span)?;
                            let same = cx.temp("same", "bool", &same);
                            cx.push(format!("{v}[{kept} - 1] = {last}"));
                            cx.push(format!("if {same} {{ continue }}"));
                            Ok(())
                        })?;
                        cx.push(format!("if {kept} > 0 {}", braces(&lines)));
                        cx.push(format!("{v}[{kept}] = {x}"));
                        cx.push(format!("{kept} += 1"));
                        Ok(())
                    })?;
                    self.push(format!("for {i} in 0..{v}.len() {}", braces(&lines)));
                    return unit(self, format!("{v}.truncate({kept})"));
                }
                let (x, y) = (self.fresh("a"), self.fresh("b"));
                let sig = self.closure_sig(&clo, span)?;
                let key = name.ends_with("key");
                let (mut lines, text) = self.buffer(|cx| {
                    // Rust passes the later item first.
                    if key {
                        let l = cx.apply(&clo, vec![(y.clone(), sig.0[0])], span)?;
                        let r = cx.apply(&clo, vec![(x.clone(), sig.0[0])], span)?;
                        return cx.equal(sig.1, sig.1, &l, &r, span);
                    }
                    cx.apply(&clo, vec![(y.clone(), sig.0[0]), (x.clone(), sig.0[1])], span)
                })?;
                lines.push(text);
                return unit(
                    self,
                    format!("{v}.dedup_by({{ ({x}: {shown}, {y}: {shown}) -> bool => {} }})", braces(&lines)),
                );
            }
            "Vec::retain" => {
                let v = self.mut_place(args[0])?;
                let mut clo = self.closure_arg_text(args[1])?;
                if self.tr.adt_is(item(self, args[0]), "String") {
                    // Blood lends the texts themselves.
                    clo = clo.replacen(": view str)", ": str)", 1);
                }
                // And the views that a list holds.
                let held = self.tr.ty(item(self, args[0]), span)?;
                if let Some(of) = held.strip_prefix("view ").filter(|of| *of != "str") {
                    clo = clo.replacen(&format!(": {of})"), &format!(": {held})"), 1);
                }
                return unit(self, format!("{v}.retain({clo})"));
            }
            "slice::sort" | "slice::sort_unstable" => {
                let v = self.mut_place(args[0])?;
                let of = item(self, args[0]);
                if !self.tr.derived_ord(of) || matches!(of.kind(), ty::Tuple(_) | ty::Array(..)) {
                    let shown = self.tr.ty(of, span)?;
                    let order = self.order(of, "a", "b", span)?;
                    let sort = if name.ends_with("unstable") { "sort_unstable_by" } else { "sort_by" };
                    return unit(
                        self,
                        format!("std.slice.{sort}(mut {v}, {{ (a: {shown}, b: {shown}) -> Ordering => {order} }})"),
                    );
                }
                let sort = if name.ends_with("unstable") { "std.slice.sort_unstable" } else { "std.slice.sort" };
                return unit(self, format!("{sort}(mut {v})"));
            }
            "slice::sort_by"
            | "slice::sort_unstable_by"
            | "slice::sort_by_key"
            | "slice::sort_unstable_by_key"
            | "slice::sort_by_cached_key" => {
                let v = self.mut_place(args[0])?;
                self.only_compares(args[1])?;
                let clo = self.closure_of(args[1])?;
                let sort = if name.contains("unstable") { "sort_unstable_by" } else { "sort_by" };
                let of = item(self, args[0]);
                let shown = self.tr.ty(of, span)?;
                let (x, y) = (self.fresh("a"), self.fresh("b"));
                let sig = self.closure_sig(&clo, span)?;
                let (mut lines, text) = self.buffer(|cx| {
                    if name.ends_with("key") {
                        let l = cx.apply(&clo, vec![(x.clone(), sig.0[0])], span)?;
                        let r = cx.apply(&clo, vec![(y.clone(), sig.0[0])], span)?;
                        return cx.order(sig.1, &l, &r, span);
                    }
                    cx.apply(&clo, vec![(x.clone(), sig.0[0]), (y.clone(), sig.0[1])], span)
                })?;
                lines.push(text);
                let body = if lines.len() == 1 { lines[0].clone() } else { braces(&lines) };
                return unit(
                    self,
                    format!("std.slice.{sort}(mut {v}, {{ ({x}: {shown}, {y}: {shown}) -> Ordering => {body} }})"),
                );
            }
            "slice::rotate_left" | "slice::rotate_right" => {
                let a = texts!();
                let side = name.trim_start_matches("slice::");
                return unit(self, format!("rs.{side}(mut {}, {})", a[0], unsuffixed(&a[1])));
            }
            "slice::reverse" => {
                let v = self.mut_place(args[0])?;
                return unit(self, format!("rs.reverse(mut {v})"));
            }
            "slice::swap" => {
                let a = texts!();
                return unit(
                    self,
                    format!("std.slice.swap(mut {}, {}, {})", a[0], unsuffixed(&a[1]), unsuffixed(&a[2])),
                );
            }
            // The groups of `as_chunks_mut`, kept in a variable.
            "slice::fill" if self.pipe_place(args[0]).is_some() => {
                let pipe = self.pipe_place(args[0]).unwrap();
                let group = item(self, args[0]);
                let (value, shown) = (self.val(args[1])?, self.tr.ty(group, span)?);
                let value = self.temp("value", &shown, &value);
                self.each(pipe, Vec::new(), None, "group", span, &mut |cx, place| {
                    cx.push(format!("rs.copy_from(mut {place}, {value})"));
                    Ok(())
                })?;
                return Ok(Some("()".to_owned()));
            }
            "slice::fill" => {
                let a = texts!();
                return unit(self, format!("std.slice.fill(mut {}, {})", a[0], unsuffixed(&a[1])));
            }
            "slice::copy_from_slice" | "slice::clone_from_slice" => {
                let mut a = texts!();
                let of = item(self, args[0]);
                if !self.tr.is_copy(of) {
                    return no(span, format!("`{name}` of values that are not `Copy`"));
                }
                let changed = a[0].split(['.', '[']).next().unwrap();
                if crate::gaps::mentions(&a[1], changed) {
                    // As in `to.copy_from_slice(&from[..to.len()])`.
                    let shown = format!("[{}]", self.tr.ty(of, span)?);
                    a[1] = self.temp("from", &shown, &a[1]);
                }
                return unit(self, format!("rs.copy_from(mut {}, {})", a[0], a[1]));
            }
            "slice::copy_within" => {
                let to = self.mut_place(args[0])?;
                let (low, high) = self.bounds(args[1], span)?;
                let low = if low.is_empty() { "0".into() } else { self.temp("low", "u64", &low) };
                let high = if high.is_empty() { format!("{to}.len()") } else { high };
                let high = self.temp("high", "u64", &high);
                let at = self.val(args[2])?;
                return unit(self, format!("rs.copy_within(mut {to}, {low}, {high}, {})", unsuffixed(&at)));
            }
            "slice::len" if self.et(self.uncoerced(args[0])).peel_refs().is_array() => {
                // Blood counts the items of a slice, not of a view of an array.
                let source = self.uncoerced(args[0]);
                let text = if self.is_place(source) { self.place(source)? } else { self.val(source)? };
                let text = if self.is_path(&text) {
                    text
                } else {
                    let shown = self.tr.ty(self.et(source), span)?;
                    self.temp("items", &shown, &text)
                };
                format!("{text}{}.len()", if self.is_view(&text) { "[..]" } else { "" })
            }
            "slice::contains" => {
                let a = texts!();
                let list = if a[0].starts_with('[') {
                    // Else Blood gives all items the length of the first.
                    let of = self.et(self.borrowed_arg(args[0])).peel_refs();
                    self.hold(&a[0], of, "items", span)?
                } else {
                    a[0].clone()
                };
                let lent = item(self, args[0]).is_ref() && !is_literal(&a[1]);
                let of = match lent {
                    true if self.is_view(&crate::texts::own_texts(&list)) => "contains_view",
                    true if item(self, args[0]).peel_refs().is_str() => "contains_text",
                    true => "contains_view",
                    false => "contains",
                };
                let mut wanted = unsuffixed(&a[1]);
                if lent && item(self, args[0]).peel_refs().is_slice() && self.is_path(&wanted) && !wanted.ends_with(']')
                {
                    // A field with a list of its own is no view.
                    wanted.push_str("[..]");
                } else if lent && item(self, args[0]).peel_refs().is_str() && self.items.contains(&wanted) {
                    // Nor is an item of a loop.
                    wanted = self.temp("part", "view str", &wanted);
                }
                format!("rs.{of}({list}, {wanted})")
            }
            "slice::starts_with" | "slice::ends_with" => {
                let a = texts!();
                format!("rs.{}({}, {})", name.strip_prefix("slice::").unwrap(), a[0], a[1])
            }
            "slice::get" => {
                let base = self.place(args[0])?;
                let base = if self.is_path(&base) {
                    base
                } else {
                    let array = self.et(self.uncoerced(args[0])).peel_refs();
                    // Made in a loop, a slice of it would end with the turn, and its items with it.
                    let own = base.starts_with('[') && array.is_array();
                    let t = if own { array } else { self.et(args[0]) };
                    self.hold(&base, t, "items", span)?
                };
                let shown = self.tr.ty(t, span)?;
                // Blood doesn't always count the items behind a view of an array.
                let size = match self.et(self.uncoerced(args[0])).peel_refs().kind() {
                    ty::Array(_, n) => n.try_to_target_usize(self.tr.tcx).map(|n| format!("{n}u64")),
                    _ => None,
                };
                let size = size.unwrap_or_else(|| format!("{base}.len()"));
                if self.et(args[1]).is_usize() {
                    let index = self.val(args[1])?;
                    let index = if is_literal(&index) || self.is_path(&index) && !index.contains('[') {
                        unsuffixed(&index)
                    } else {
                        self.temp("at", "u64", &index)
                    };
                    return Ok(Some(format!(
                        "(if {index} < {size} {{ {shown}.Some({base}[{index}]) }} else {{ {shown}.None }})"
                    )));
                }
                let (low, high) = self.bounds(args[1], span)?;
                let low = if low.is_empty() {
                    "0".to_owned()
                } else if is_literal(&low) {
                    low
                } else {
                    self.temp("low", "u64", &low)
                };
                let high = if high.is_empty() {
                    size.clone()
                } else if is_literal(&high) {
                    high
                } else {
                    self.temp("high", "u64", &high)
                };
                let test = in_range(&low, &high, &size);
                self.temp("range", &shown, &format!("if {test} {{ .Some({base}[{low}..{high}]) }} else {{ .None }}"))
            }
            "slice::first_chunk" => {
                let shown = self.tr.ty(t, span)?;
                let of = generic_first(t).peel_refs();
                let ty::Array(_, n) = of.kind() else { return no(span, "`first_chunk`") };
                let n = n.try_to_target_usize(self.tr.tcx).ok_or((span, "`first_chunk`".to_owned()))?;
                let of_base = self.et(args[0]);
                let base = self.place(args[0])?;
                let base = if self.is_path(&base) { base } else { self.hold(&base, of_base, "items", span)? };
                if n > 64 {
                    return no(span, "`first_chunk` of more than 64 items");
                }
                let list: Vec<_> = (0..n).map(|i| format!("{base}[{i}]")).collect();
                let value = format!("[{}]", list.join(", "));
                self.temp("chunk", &shown, &format!("if {base}.len() >= {n} {{ .Some({value}) }} else {{ .None }}"))
            }
            "slice::first" | "slice::last" => {
                let base = self.place(args[0])?;
                let base = if self.is_path(&base) {
                    base
                } else {
                    let t = self.et(args[0]);
                    self.hold(&base, t, "items", span)?
                };
                let shown = self.tr.ty(t, span)?;
                let index = if name == "slice::first" { "0".to_owned() } else { format!("{base}.len() - 1") };
                format!("(if {base}.len() > 0 {{ {shown}.Some({base}[{index}]) }} else {{ {shown}.None }})")
            }
            "slice::split_first" | "slice::split_last" => {
                let base = self.place(args[0])?;
                // Blood keeps no part of a view that is itself changed later.
                let of = self.lent_from(args[0]);
                let moves = self.root_type(of).is_some_and(|t| {
                    let lent = t.is_ref() && self.lender(of).is_some_and(|var| self.is_mutable(var));
                    lent || crate::pats::is_mut_ref(t)
                        && t.peel_refs().is_slice()
                        && !t.builtin_deref(true).unwrap().is_slice()
                });
                let base = if self.is_path(&base) && !moves {
                    base
                } else {
                    let t = self.et(args[0]);
                    let shown = self.tr.ty(t, span)?;
                    self.temp("items", &shown, &base)
                };
                let shown = self.tr.ty(t, span)?;
                let pair = if name == "slice::split_first" {
                    format!("({base}[0], {base}[1..{base}.len()])")
                } else {
                    format!("({base}[{base}.len() - 1], {base}[0..{base}.len() - 1])")
                };
                self.temp("parts", &shown, &format!("if {base}.len() > 0 {{ .Some({pair}) }} else {{ .None }}"))
            }
            "slice::split_at" | "str::split_at" => {
                let base = self.place(args[0])?;
                let base = if self.is_path(&base) {
                    base
                } else {
                    let t = self.et(args[0]);
                    self.hold(&base, t, "items", span)?
                };
                let at = self.val(args[1])?;
                let at = if is_literal(&at) { at } else { self.temp("at", "u64", &at) };
                let shown = self.tr.ty(t, span)?;
                self.temp("parts", &shown, &format!("({base}[0..{at}], {base}[{at}..{base}.len()])"))
            }
            "slice::partition_point"
            | "slice::binary_search_by"
            | "slice::binary_search_by_key"
            | "slice::binary_search" => {
                let base = self.place(args[0])?;
                let base = match base.ends_with(".view()") {
                    true => format!("{base}[..]"),
                    false => self.whole_list(base, self.et(args[0])),
                };
                let of = item(self, args[0]);
                let shown = self.tr.ty(of, span)?;
                let x = self.fresh("probe");
                let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, of);
                let wanted = match name {
                    "slice::binary_search" | "slice::binary_search_by_key" => {
                        let w = self.view(args[1])?;
                        let of = self.et(args[1]).peel_refs();
                        let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, of);
                        // Blood may forget a variable from inside a branch that a closure reads.
                        let number = w.strip_suffix("()").and_then(|w| w.rsplit_once(".to_"));
                        let number = number.is_some_and(|(x, to)| self.is_path(x) && to.starts_with(['u', 'i']));
                        Some(if is_literal(&w) || self.is_path(&w) || number && of.is_integral() {
                            w
                        } else {
                            let shown = self.tr.ty(by_ref, span)?;
                            self.temp("wanted", &shown, &w)
                        })
                    }
                    _ => None,
                };
                let clo = match args.last() {
                    Some(&last) if self.is_function(last) => {
                        self.only_compares(last)?;
                        Some(self.closure_of(last)?)
                    }
                    _ => None,
                };
                let (mut lines, text) = self.buffer(|cx| match (&wanted, &clo) {
                    (None, Some(clo)) => cx.apply(clo, vec![(x.clone(), by_ref)], span),
                    (Some(w), Some(clo)) => {
                        let key = cx.apply(clo, vec![(x.clone(), by_ref)], span)?;
                        let k = cx.closure_sig(clo, span)?.1;
                        cx.order(k, &key, w, span)
                    }
                    (Some(w), None) => cx.order(of, &x, w, span),
                    _ => no(span, "a search"),
                })?;
                lines.push(text);
                let body = if lines.len() == 1 { lines[0].clone() } else { braces(&lines) };
                if name == "slice::partition_point" {
                    format!("std.slice.partition_point({base}, {{ ({x}: {shown}) -> bool => {body} }})")
                } else {
                    format!("rs.binary_search({base}, {{ ({x}: {shown}) -> Ordering => {body} }})")
                }
            }
            "slice::is_sorted" => {
                let base = self.place(args[0])?;
                let of = item(self, args[0]);
                let shown = self.tr.ty(of, span)?;
                let less = self.less(of, "b", "a", span)?;
                format!("rs.is_sorted_by({base}, {{ (a: {shown}, b: {shown}) -> bool => !({less}) }})")
            }
            "slice::is_sorted_by_key" | "slice::is_sorted_by" => {
                self.only_compares(args[1])?;
                let base = self.place(args[0])?;
                let of = item(self, args[0]);
                let shown = self.tr.ty(of, span)?;
                let clo = self.closure_of(args[1])?;
                let sig = self.closure_sig(&clo, span)?;
                let (x, y) = (self.fresh("a"), self.fresh("b"));
                let (mut lines, text) = self.buffer(|cx| {
                    if name.ends_with("key") {
                        let l = cx.apply(&clo, vec![(x.clone(), sig.0[0])], span)?;
                        let r = cx.apply(&clo, vec![(y.clone(), sig.0[0])], span)?;
                        return Ok(format!("!({})", cx.less(sig.1, &r, &l, span)?));
                    }
                    cx.apply(&clo, vec![(x.clone(), sig.0[0]), (y.clone(), sig.0[1])], span)
                })?;
                lines.push(text);
                format!(
                    "rs.is_sorted_by({base}, {{ ({x}: {shown}, {y}: {shown}) -> bool => {} }})",
                    if lines.len() == 1 { lines[0].clone() } else { braces(&lines) }
                )
            }
            "slice::concat" => {
                let of = item(self, args[0]).peel_refs();
                let mut list = self.peel(args[0]);
                while let ExprKind::Borrow { arg, .. }
                | ExprKind::Deref { arg }
                | ExprKind::PointerCoercion { source: arg, .. } = self.thir[list].kind
                {
                    list = self.peel(arg);
                }
                let text = of.is_str() || self.tr.adt_is(of, "String");
                let parts = match &self.thir[list].kind {
                    ExprKind::Array { fields } if !text => Some((fields.to_vec(), None)),
                    &ExprKind::Repeat { value, count } if !text => Some((vec![value], Some(count))),
                    _ => None,
                };
                if let Some((parts, count)) = parts {
                    // Blood lends no list of lists that are made in place.
                    let texts = self.operands(&parts, |cx, _, e| cx.place(e))?;
                    let shown = self.tr.ty(t, span)?;
                    let bytes = generic_first(t) == self.tr.tcx.types.u8;
                    let out = self.temp("list", &shown, "[]");
                    if let Some(count) = count {
                        let count = self.mono(count).try_to_target_usize(self.tr.tcx);
                        let Some(count) = count else { return no(span, "a repeat count") };
                        self.push(format!("for _ in 0..{count} {{ {} }}", extend(bytes, &out, &texts[0])));
                    } else {
                        for part in &texts {
                            self.push(extend(bytes, &out, part));
                        }
                    }
                    return Ok(Some(format!("move {out}")));
                }
                let base = self.place(args[0])?;
                if of.is_str() || self.tr.adt_is(of, "String") {
                    let out = self.temp("text", "str", "\"\"");
                    self.push(format!("for part in {base} {{ std.text.push(mut {out}, part) }}"));
                    return Ok(Some(format!("move {out}")));
                }
                let shown = self.tr.ty(t, span)?;
                let base = if base.starts_with('[') {
                    let part = self.tr.ty(generic_first(t), span)?;
                    self.temp("parts", &format!("Vec<[{part}]>"), &base)
                } else {
                    base
                };
                let bytes = generic_first(t) == self.tr.tcx.types.u8;
                let out = self.temp("list", &shown, "[]");
                self.push(format!("for part in {base} {{ {} }}", extend(bytes, &out, "part")));
                format!("move {out}")
            }
            "slice::join" => {
                let base = self.place(args[0])?;
                let of = item(self, args[0]).peel_refs();
                if !(of.is_str() || self.tr.adt_is(of, "String")) {
                    // Between lists of numbers: `join(&x)` with one, or `join(&[x, y][..])` with more.
                    let number = generic_first(t);
                    if !matches!(number.kind(), ty::Uint(_) | ty::Int(_)) || !self.is_path(&base) {
                        return no(span, "`join` of slices");
                    }
                    let separator = self.et(args[1]).peel_refs();
                    let list = separator.is_slice();
                    if !list && separator != number {
                        return no(span, "`join` of slices");
                    }
                    let given = if list { self.place(args[1])? } else { self.val(args[1])? };
                    let shown = self.tr.ty(number, span)?;
                    let kind = if list { format!("[{shown}]") } else { shown.clone() };
                    let given = self.temp("separator", &kind, &unsuffixed(&given));
                    let bytes = number == self.tr.tcx.types.u8;
                    let out = self.temp("list", &format!("Vec<{shown}>"), "[]");
                    let first = self.temp("first", "bool", "true");
                    let between = if list { extend(bytes, &out, &given) } else { format!("{out}.push({given})") };
                    let part = extend(bytes, &out, "part");
                    self.push(format!(
                        "for part in {base} {{\nif !{first} {{ {between} }}\n{first} = false\n{part}\n}}"
                    ));
                    return Ok(Some(format!("move {out}")));
                }
                let separator = self.val(args[1])?;
                let out = self.temp("text", "str", "\"\"");
                let first = self.temp("first", "bool", "true");
                self.push(format!("for part in {base} {{\nif !{first} {{ std.text.push(mut {out}, {separator}) }}\n{first} = false\nstd.text.push(mut {out}, part)\n}}"));
                format!("move {out}")
            }
            "slice::repeat" => {
                let a = texts!();
                format!("rs.repeat({}, {})", a[0], a[1])
            }
            "str::repeat" => {
                let a = texts!();
                format!("std.text.repeat({}, {})", self.no_view(a[0].clone()), a[1])
            }
            "vec::from_elem" => {
                let a = texts!();
                // Blood takes a literal for a `str`, also where views are wanted.
                let text = self.et(args[0]).is_ref() && is_literal(&a[0]);
                let slice = self.et(args[0]).is_ref() && self.et(args[0]).peel_refs().is_slice();
                let item = if text {
                    self.temp("item", "view str", &a[0])
                } else if slice && self.is_path(&a[0]) {
                    // It may name an array.
                    let shown = self.tr.ty(self.et(args[0]), span)?;
                    self.temp("item", &shown, &a[0])
                } else {
                    a[0].clone()
                };
                format!("Vec.filled({}, {item})", unsuffixed(&a[1]))
            }
            // A `Box<[T]>` is a `Vec` already.
            "slice::into_vec" => self.val(args[0])?,
            "boxed::box_assume_init_into_vec_unsafe" => {
                let value = self.vec_items(args[0], span)?;
                self.val(value)?
            }
            "array::each_ref" => {
                let xs = self.place(args[0])?;
                let ty::Array(item, n) = t.kind() else { unreachable!() };
                let n = n.try_to_target_usize(self.tr.tcx).filter(|n| *n <= 64);
                let shown = self.tr.ty(*item, span)?;
                let (Some(n), true) = (n, shown == "view str" || !shown.starts_with("view ")) else {
                    return no(span, format!("`each_ref` that gives `{t}`"));
                };
                format!("[{}]", (0..n).map(|i| format!("{xs}[{i}]")).collect::<Vec<_>>().join(", "))
            }
            "array::map" => {
                if let Some(text) = self.lent_array_map(args, t, span)? {
                    return Ok(Some(text));
                }
                if let Some(text) = self.map_each_ref(args, t, span)? {
                    return Ok(Some(text));
                }
                let of = self.et(args[0]);
                let (ty::Array(item, n), ty::Array(to, _)) = (of.kind(), t.kind()) else {
                    return no(span, "`map` on an array");
                };
                let Some(n) = n.try_to_target_usize(self.tr.tcx).filter(|n| *n <= 64) else {
                    return no(span, "`map` on a long array");
                };
                if !self.tr.is_copy(*item) && self.tr.dropped(*item) != crate::host::Dropped::Never {
                    return no(span, "`map` on an array of values that are not `Copy`");
                }
                let items: Vec<String> = match &self.thir.clone()[self.peel(args[0])].kind {
                    // Blood moves no item out of an array.
                    ExprKind::Array { fields } if !self.tr.is_copy(*item) => {
                        let shown = self.tr.ty(*item, span)?;
                        let mut names = Vec::new();
                        for &field in fields {
                            let x = self.val(field)?;
                            names.push(self.temp("item", &shown, &x));
                        }
                        names
                    }
                    _ => {
                        let xs = if self.tr.is_copy(of) && self.is_place(self.peel(args[0])) {
                            self.taken_list(args[0])?
                        } else {
                            let xs = self.val(args[0])?;
                            self.hold(&xs, of, "items", span)?
                        };
                        (0..n).map(|i| format!("{xs}[{i}]")).collect()
                    }
                };
                let clo = self.closure_of(args[1])?;
                let mut list = Vec::new();
                for x in items {
                    let text = self.apply(&clo, vec![(x, *item)], span)?;
                    let held = self.hold(&text, *to, "x", span)?;
                    list.push(self.passed(&held, *to));
                }
                format!("[{}]", list.join(", "))
            }
            "bool::then" => {
                let cond = self.val(args[0])?;
                let clo = self.closure_of(args[1])?;
                let shown = self.tr.ty(t, span)?;
                let (mut lines, text) = self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
                lines.push(format!(".Some({})", unsuffixed(&text)));
                let body = if lines.len() == 1 && !lines[0].contains('\n') {
                    format!("{{ {} }}", lines[0])
                } else {
                    braces(&lines)
                };
                self.kept("chosen", &shown, &format!("if {} {body} else {{ .None }}", on(&cond)), t)
            }
            "Ordering::then_with" => {
                let first = self.val(args[0])?;
                let first = self.temp("order", "Ordering", &first);
                let clo = self.closure_of(args[1])?;
                let (mut lines, text) = self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
                lines.push(format!("{first} = {text}"));
                self.push(format!("if {first} == .Equal {}", braces(&lines)));
                first
            }
            "mem::swap" | "mem::replace"
                if self
                    .et(args[0])
                    .builtin_deref(true)
                    .is_some_and(|t| t.ref_mutability().is_some_and(|m| m.is_mut())) =>
            {
                return no(span, "pointing a `&mut` variable at another place");
            }
            "mem::swap" => {
                let a = texts!();
                return unit(self, format!("std.mem.swap(mut {}, mut {})", a[0], a[1]));
            }
            "mem::replace" => {
                let a = texts!();
                if t.is_ref() || self.tr.is_copy(t) && self.tr.holds_view(t) {
                    // A view can be copied, and `replace` takes none.
                    let shown = self.tr.ty(t, span)?;
                    let old = self.temp("old", &shown, &a[0]);
                    self.push(format!("{} = {}", a[0], a[1]));
                    return Ok(Some(old));
                }
                if let Some(old) = self.swapped(&a[0], &a[1], t, span)? {
                    return Ok(Some(old));
                }
                format!("std.mem.replace(mut {}, {})", a[0], unsuffixed(&a[1]))
            }
            "mem::take" => {
                let place = self.mut_place(args[0])?;
                let of = self.et(args[0]).peel_refs();
                let empty = self.default_of(of, span)?;
                if let Some(old) = self.swapped(&place, &empty, of, span)? {
                    return Ok(Some(old));
                }
                format!("std.mem.replace(mut {place}, {})", unsuffixed(&empty))
            }
            "ptr::eq" => self.same_place(args, span)?,
            "mem::needs_drop" => generic.type_at(0).needs_drop(self.tr.tcx, self.tr.env()).to_string(),
            "mem::size_of" | "mem::size_of_val" => {
                let whole = generic.type_at(0);
                let list = whole.is_slice() || whole.is_str();
                let of = whole.builtin_index().filter(|_| list).unwrap_or(whole);
                if !of.is_sized(self.tr.tcx, self.tr.env()) && !of.is_str() {
                    return no(span, format!("the size of a `{of}`"));
                }
                let of = if of.is_str() { self.tr.tcx.types.u8 } else { of };
                let size = self
                    .tr
                    .tcx
                    .layout_of(self.tr.env().as_query_input(of))
                    .map_err(|_| (span, "a size".to_owned()))?
                    .size
                    .bytes();
                if name == "mem::size_of_val" {
                    let x = texts!().remove(0);
                    if list {
                        return Ok(Some(format!("{}.len() * {size}", atom(&x))));
                    }
                    if x.contains(['(', '[']) {
                        let of = self.et(args[0]);
                        self.hold(&x, of, "looked", span)?;
                    }
                }
                format!("{size}u64")
            }
            "RangeInclusive::new" => {
                let a = texts!();
                let shown = self.tr.ty(t, span)?;
                format!("{shown} {{ start: {}, end: {}, open: true }}", unsuffixed(&a[0]), unsuffixed(&a[1]))
            }
            "RangeInclusive::contains"
            | "RangeFrom::contains"
            | "RangeTo::contains"
            | "RangeToInclusive::contains"
            | "Range::contains"
                if !self.is_place(self.borrowed_arg(args[0])) =>
            {
                let range = self.borrowed_arg(args[0]);
                let inner = self.peel(range);
                let ids: Vec<_> = match &self.thir.clone()[inner].kind {
                    ExprKind::Adt(adt) => adt.fields.iter().map(|f| f.expr).collect(),
                    ExprKind::Call { args, .. } => args.to_vec(),
                    _ => return no(span, format!("`{name}`")),
                };
                let all: Vec<_> = ids.iter().copied().chain([args[1]]).collect();
                let mut ends = self.operands(&all, |cx, i, e| if i == ids.len() { cx.view(e) } else { cx.val(e) })?;
                let x = ends.pop().unwrap();
                let of = self.et(args[1]).peel_refs();
                let x = self.hold(&x, of, "x", span)?;
                let side = |t: &str| atom(&unsuffixed(t));
                if self.int_name(of).is_none() && !self.is_wide(of) {
                    return no(span, format!("`{name}` of `{of}`"));
                }
                match name.split("::").next().unwrap() {
                    "RangeInclusive" => format!("({x} >= {} && {x} <= {})", side(&ends[0]), side(&ends[1])),
                    "Range" => format!("({x} >= {} && {x} < {})", side(&ends[0]), side(&ends[1])),
                    "RangeFrom" => format!("{x} >= {}", side(&ends[0])),
                    "RangeTo" => format!("{x} < {}", side(&ends[0])),
                    _ => format!("{x} <= {}", side(&ends[0])),
                }
            }
            "RangeInclusive::start" | "RangeInclusive::end" => {
                let place = self.place(args[0])?;
                format!("{place}.{}", name.strip_prefix("RangeInclusive::").unwrap())
            }
            // Text
            "String::push_str" | "Write::write_str" | "Formatter::write_str" => {
                let out = self.formatter_place(args[0])?;
                let mut text = self.val(args[1])?;
                if text.trim_start_matches('(').starts_with("match ") && text.contains("rs.panic<view str>") {
                    // Only a variable says that the arms are views.
                    text = self.temp("text", "view str", &text);
                }
                let of = self.et(args[0]).peel_refs();
                if !self.tr.adt_is(of, "String") && !self.tr.adt_is(of, "Formatter") {
                    return no(span, format!("`{name}` on `{of}`"));
                }
                self.push(format!("std.text.push(mut {out}, {text})"));
                if name.starts_with("String") { "()".into() } else { ".Ok(())".into() }
            }
            "String::push" | "Write::write_char" | "Formatter::write_char" => {
                let out = self.formatter_place(args[0])?;
                let c = self.val(args[1])?;
                self.push(format!("std.text.push_scalar(mut {out}, {c})"));
                if name.starts_with("String") { "()".into() } else { ".Ok(())".into() }
            }
            "Write::write_fmt" | "Formatter::write_fmt" => {
                let of = self.et(args[0]).peel_refs();
                if !self.tr.adt_is(of, "String") && !self.tr.adt_is(of, "Formatter") {
                    return no(span, format!("`{name}` on `{of}`"));
                }
                let out = self.formatter_place(args[0])?;
                self.format_onto(args[1], &out)?;
                ".Ok(())".into()
            }
            "Formatter::pad" => {
                let place = self.mut_place(args[0])?;
                let text = self.val(args[1])?;
                self.push(format!("rs.push_padded(mut {place}.out, {text}, {place}.spec)"));
                ".Ok(())".into()
            }
            "Formatter::alternate" => format!("{}.spec.alternate", self.place(args[0])?),
            "Display::fmt" | "Debug::fmt" | "LowerHex::fmt" | "UpperHex::fmt" => {
                let of = self.et(args[0]).peel_refs();
                let place = self.mut_place(args[1])?;
                let x = self.val(args[0])?;
                if self.tr.is_anyhow(of) && name.starts_with("Display") {
                    self.push(format!("rs.Error.display(mut {place}.out, {x}, {place}.spec.alternate)"));
                    return Ok(Some(".Ok(())".into()));
                }
                if self.tr.is_anyhow(of) && name == "Debug::fmt" {
                    self.push(format!("rs.Error.debug(mut {place}.out, {x}, {place}.spec.alternate)"));
                    return Ok(Some(".Ok(())".into()));
                }
                // The callee sees the caller's width and flags.
                if (of.is_str() || self.tr.adt_is(of, "String")) && name == "Display::fmt" {
                    self.push(format!("rs.push_padded(mut {place}.out, {x}, {place}.spec)"));
                    return Ok(Some(".Ok(())".into()));
                }
                if (of.is_str() || self.tr.adt_is(of, "String")) && name == "Debug::fmt" {
                    self.push(format!("rs.push_debug(mut {place}.out, {x})"));
                    return Ok(Some(".Ok(())".into()));
                }
                if self.int_name(of).is_some() && matches!(of.kind(), ty::Uint(_)) && name.ends_with("Hex::fmt") {
                    let value = self.to_int(of, "u64", &x, span)?;
                    let upper = name == "UpperHex::fmt";
                    self.push(format!(
                        "rs.push_number(mut {place}.out, false, rs.digits({value}, 16, {upper}), \"0x\", {place}.spec)"
                    ));
                    return Ok(Some(".Ok(())".into()));
                }
                if self.int_name(of).is_some() && !of.is_char() && !name.ends_with("Hex::fmt") {
                    let signed = matches!(of.kind(), ty::Int(_));
                    let wide = self.to_int(of, if signed { "i64" } else { "u64" }, &x, span)?;
                    let (minus, value) = if signed {
                        (format!("{} < 0", atom(&x)), format!("rs.magnitude({wide})"))
                    } else {
                        ("false".into(), wide)
                    };
                    self.push(format!(
                        "rs.push_number(mut {place}.out, {minus}, rs.digits({value}, 10, false), \"\", {place}.spec)"
                    ));
                    return Ok(Some(".Ok(())".into()));
                }
                if let Some(line) = self.fmt_of_text(name, &x, of, &place, span)? {
                    self.push(line);
                    return Ok(Some(".Ok(())".into()));
                }
                return no(span, format!("`{name}` of `{of}`"));
            }
            "fmt::format" => {
                let text = self.format_text(args[0])?;
                if is_literal(&text) || !self.is_path(&text) { text } else { format!("move {text}") }
            }
            "String::pop" => {
                let place = self.mut_place(args[0])?;
                format!("rs.pop_char(mut {place})")
            }
            "String::truncate" => {
                let a = texts!();
                return unit(self, format!("rs.truncate_text(mut {}, {})", a[0], unsuffixed(&a[1])));
            }
            "String::into_boxed_str" | "Vec::into_boxed_slice" | "str::into_string" | "String::into_bytes" => {
                let text = self.val(args[0])?;
                if name.ends_with("bytes") {
                    format!("std.slice.to_vec(rs.bytes({}))", text.trim_start_matches("move "))
                } else {
                    text
                }
            }
            "io::_print" | "io::_eprint" | "stdio::_print" | "stdio::_eprint" => {
                let text = self.format_text(args[0])?;
                self.needs.insert("std.sys.Stdio");
                return unit(self, format!("rs.{}({text})", if name.ends_with("eprint") { "eprint" } else { "print" }));
            }
            "Vec::into_flattened" => {
                let row = generic_first(self.et(args[0]));
                let Some(of) = row.builtin_index().filter(|t| self.tr.is_copy(*t)) else {
                    return no(span, format!("`into_flattened` of a list of `{row}`"));
                };
                let of = self.tr.ty(of, span)?;
                let list = self.tr.ty(self.et(args[0]), span)?;
                let mut rows = self.val(args[0])?.trim_start_matches("move ").to_owned();
                if !self.is_path(&rows) {
                    rows = self.temp("rows", &list, &rows);
                }
                let flat = self.temp("flat", &format!("Vec<{of}>"), "[]");
                let at = self.fresh("row");
                self.push(format!("for {at} in {rows} {{ {} }}", extend(of == "u8", &flat, &format!("{at}[..]"))));
                format!("move {flat}")
            }
            "Instant::now" | "time::now" => "std.perf.now_ns()".into(),
            "Instant::elapsed" => format!("std.perf.now_ns() - {}", atom(&self.val(args[0])?)),
            "Duration::as_nanos" => format!("rs.U128.from({})", self.val(args[0])?),
            "env::args" => return no(span, "`env::args` here"),
            // Maps and queues
            "VecDeque::new" => "std.VecDeque.new()".into(),
            "VecDeque::push_back" | "VecDeque::push_front" => {
                let a = texts!();
                return unit(
                    self,
                    format!("{}.{}({})", a[0], name.strip_prefix("VecDeque::").unwrap(), unsuffixed(&a[1])),
                );
            }
            "VecDeque::pop_front" | "VecDeque::pop_back" => {
                let a = texts!();
                format!("{}.{}()", a[0], name.strip_prefix("VecDeque::").unwrap())
            }
            "AddAssign::add_assign"
            | "SubAssign::sub_assign"
            | "BitOrAssign::bitor_assign"
            | "BitAndAssign::bitand_assign"
            | "BitXorAssign::bitxor_assign"
            | "MulAssign::mul_assign" => {
                let op = match name.split("::").next().unwrap() {
                    "AddAssign" => BinOp::Add,
                    "SubAssign" => BinOp::Sub,
                    "MulAssign" => BinOp::Mul,
                    "BitOrAssign" => BinOp::BitOr,
                    "BitAndAssign" => BinOp::BitAnd,
                    _ => BinOp::BitXor,
                };
                let value = self.val(args[1])?;
                let place = self.mut_place(args[0])?;
                let (l, r) = (self.et(args[0]).peel_refs(), self.et(args[1]).peel_refs());
                if self.tr.adt_is(l, "String") {
                    return unit(self, format!("std.text.push(mut {place}, {value})"));
                }
                let text = if self.tr.is_time(l) {
                    self.time_sum(name, [(&place, l), (&value, r)], l, span)?
                } else {
                    self.binary(op, l, r, &place, &value, span)?
                };
                return unit(self, format!("{place} = {text}"));
            }
            "PartialEq::eq" | "PartialEq::ne" => {
                let texts = self.operands(args, |cx, _, e| cx.view(cx.borrowed_arg(e)))?;
                let (l, r) = (self.et(args[0]), self.et(args[1]));
                let text = self.equal(l, r, &texts[0], &texts[1], span)?;
                if name.ends_with("ne") { negated(&text) } else { text }
            }
            "cmp::max_by_key" | "cmp::min_by_key" => return no(span, format!("`{name}`")),
            _ => return Ok(None),
        }))
    }

    /// The array inside the expansion of `vec![..]`.
    pub fn vec_items(&self, e: ExprId, span: Span) -> R<ExprId> {
        let mut e = self.peel(e);
        loop {
            match &self.thir[e].kind {
                ExprKind::Call { args, .. } => {
                    let Some(&last) = args.last() else { return no(span, "`vec!`") };
                    e = self.peel(last);
                }
                ExprKind::Array { .. } | ExprKind::Repeat { .. } => return Ok(e),
                ExprKind::PointerCoercion { source, .. } => e = self.peel(*source),
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => e = self.peel(*arg),
                _ => return no(span, "`vec!` of this form"),
            }
        }
    }

    pub fn borrowed_arg(&self, e: ExprId) -> ExprId {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, .. } => self.peel(*arg),
            _ => self.peel(e),
        }
    }

    fn panicking(&mut self, method: &str, args: &[ExprId], span: Span) -> R<String> {
        let message = match method {
            "panic" | "panic_explicit" | "panic_str" | "panic_display" | "panic_str_2015" | "unreachable_display" => {
                match args.first() {
                    Some(&arg) => {
                        let arg = self.borrowed_arg(arg);
                        let of = self.et(arg).peel_refs();
                        let mut text = self.view(arg)?;
                        if !of.is_str() && !self.tr.adt_is(of, "String") {
                            let message = self.temp("message", "str", "\"\"");
                            self.show_plain("display", &text, of, &message, span)?;
                            text = message;
                        }
                        if method == "unreachable_display" {
                            format!("\"internal error: entered unreachable code: ${{{text}}}\"")
                        } else {
                            text
                        }
                    }
                    None => "\"explicit panic\"".into(),
                }
            }
            "panic_fmt" | "begin_panic" | "panic_nounwind_fmt" => self.format_text(args[0])?,
            "assert_failed" => {
                // assert_failed(kind, &left, &right, Option<Arguments>)
                let sign = match self.val(args[0])?.trim_start_matches("move ") {
                    "Eq" => "==",
                    "Ne" => "!=",
                    _ => return no(span, "this assertion"),
                };
                let given = match &self.thir.clone()[self.peel(args[3])].kind {
                    ExprKind::Adt(adt) => match adt.fields.first() {
                        Some(f) => Some(self.format_text(f.expr)?),
                        None => None,
                    },
                    ExprKind::Call { args, .. } => match args.first() {
                        Some(&a) => Some(self.format_text(a)?),
                        None => None,
                    },
                    _ => None,
                };
                let text = self.temp("message", "str", &format!("\"assertion `left {sign} right` failed\""));
                if let Some(given) = given {
                    self.push(format!("std.text.push(mut {text}, \": \")"));
                    self.push(format!("std.text.push(mut {text}, {given})"));
                }
                for (label, arg) in [("left", args[1]), ("right", args[2])] {
                    let of = self.et(arg);
                    let x = self.view(self.borrowed_arg(arg))?;
                    self.push(format!(
                        "std.text.push(mut {text}, \"\\n{}{label}: \")",
                        if label == "left" { "  " } else { " " }
                    ));
                    self.tr.failing = true;
                    let shown = self.show_plain("debug", &x, of, &text, span);
                    self.tr.failing = false;
                    shown?;
                }
                text
            }
            _ => return no(span, format!("`panicking::{method}`")),
        };
        let line = self.panic(&message);
        self.push(line);
        Ok("()".into())
    }
}

pub fn generic_first(t: Ty<'_>) -> Ty<'_> {
    match t.kind() {
        ty::Adt(_, args) => args.types().next().unwrap_or(t),
        _ => t,
    }
}

/// Whether `low..high` is there in `size` items. Two literals have no type to compare in.
fn in_range(low: &str, high: &str, size: &str) -> String {
    match (low.parse::<u64>(), high.parse::<u64>()) {
        (Ok(low), Ok(high)) if low <= high => format!("{high} <= {size}"),
        (Ok(_), Ok(_)) => "false".to_owned(),
        _ => format!("{low} <= {high} && {high} <= {size}"),
    }
}

/// Whether a text is an `if` with arms that say no type, like `.None`.
pub fn bare_choice(text: &str) -> bool {
    let bare = [".Some(", ".None", ".Ok(", ".Err("];
    (text.starts_with("(if ") || text.starts_with("if "))
        && (bare.iter().any(|v| text.contains(&format!("{{ {v}")))
            || text.lines().any(|l| bare.iter().any(|v| l.trim_start().starts_with(v))))
}
