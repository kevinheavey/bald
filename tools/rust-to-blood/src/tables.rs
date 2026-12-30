//! `hashbrown::HashTable`, whose hashes and comparisons come from the caller.
//!
//! `rs.HashTable` keeps the items in a list, so an entry is the index of its
//! item, and what an entry refers to is a place. Rust doesn't say how often it
//! calls the two closures or in which order it looks at items, so a closure
//! that does anything but give a value is refused.
use crate::entries::Entry;
use crate::exprs::{Clo, Cx, braces, has_return, thir_of};
use crate::host::Dropped;
use crate::iters::{Pipe, Src};
use crate::lent::Sought;
use crate::models::generic_first;
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// What `rs.HashTable.slot` gives if there is no such item.
const NONE: &str = "std.u64.MAX";

impl<'tcx> Tr<'tcx> {
    /// The items of a `HashTable`.
    pub fn table_item_type(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        (!def.did().is_local() && self.path(def.did()) == "hashbrown::HashTable").then(|| args.type_at(0))
    }

    pub fn table_type(&mut self, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some(item) = self.table_item_type(t) else { return Ok(None) };
        let ty::Adt(_, args) = t.kind() else { unreachable!() };
        if args.types().nth(1).is_some_and(|a| !self.adt_is(a, "Global") && !self.is_arena_alloc(a)) {
            return no(span, "a hash table with an allocator of its own");
        }
        if self.dropped(item) != Dropped::Never {
            return no(span, format!("a hash table of `{item}`"));
        }
        Ok(Some(format!("rs.HashTable<{}>", self.ty(item, span)?)))
    }

    /// Whether this is an entry of a `HashTable`.
    fn is_slot(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if !def.did().is_local()
            && self.path(def.did()).starts_with("hashbrown::hash_table::")
            && ["Entry", "OccupiedEntry", "VacantEntry"].contains(&self.tcx.item_name(def.did()).as_str()))
    }

    /// Whether this is what `find_entry` gives.
    fn is_found_slot(&self, t: Ty<'tcx>) -> bool {
        self.adt_is(t, "Result") && matches!(t.kind(), ty::Adt(_, args) if self.is_slot(args.type_at(0)))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    fn table_method(&self, e: ExprId) -> Option<(String, Vec<ExprId>)> {
        let (name, args) = self.lookup_call(e)?;
        Some((name.strip_prefix("HashTable::")?.to_owned(), args))
    }

    /// Whether this makes an entry of a `HashTable` that a `match` may look at.
    pub fn is_table_entry(&self, e: ExprId) -> bool {
        self.table_method(e).is_some_and(|(method, _)| method == "entry" || method == "find_entry")
            || self.var_entry(e).is_some_and(|entry| entry.at.is_some())
                && (self.tr.is_slot(self.et(e)) || self.tr.is_found_slot(self.et(e)))
    }

    fn var_entry(&self, e: ExprId) -> Option<Entry<'tcx>> {
        let var: HirId = match &self.thir[self.peel(self.borrowed_arg(e))].kind {
            ExprKind::VarRef { id } => id.0,
            ExprKind::UpvarRef { var_hir_id, .. } => var_hir_id.0,
            _ => return None,
        };
        self.entries.get(&var).cloned()
    }

    fn pure(&mut self, e: ExprId, span: Span) -> R<Clo<'tcx>> {
        let clo = self.closure_of(e)?;
        if self.closure_acts(&clo) {
            return no(span, "a closure for a `HashTable` that may do more than give a value");
        }
        Ok(clo)
    }

    /// The table, the hash and the index of the item that a lookup finds.
    fn look_up(&mut self, args: &[ExprId], span: Span) -> R<Entry<'tcx>> {
        let t = self.et(args[0]).peel_refs();
        let Some(item) = self.tr.table_item_type(t) else { return no(span, format!("a lookup in `{t}`")) };
        self.tr.ty(t, span)?;
        let changes = self.et(args[0]).ref_mutability() == Some(ty::Mutability::Mut);
        let texts = self.operands(args, |cx, i, e| match i {
            0 if changes => cx.mut_place(e),
            0 => cx.steady(e),
            1 => cx.val(e),
            _ => Ok(String::new()),
        })?;
        let table = if changes { self.settled_place(&texts[0])? } else { texts[0].clone() };
        let hash = self.temp("hash", "u64", &texts[1]);
        let same = self.pure(args[2], span)?;
        if let Some(&hasher) = args.get(3) {
            self.pure(hasher, span)?;
        }
        let same = self.closure_text(&same, span)?;
        let at = self.temp("at", "u64", &format!("rs.HashTable.slot({table}, {hash}, {same})"));
        self.fixed.insert(at.clone());
        Ok(Entry { map: table, key: hash, of: (item, item), tree: false, at: Some(at) })
    }

    fn add(&mut self, entry: &Entry<'tcx>, value: &str, span: Span) -> R<String> {
        let kept = self.to_keep(false, value, entry.of.0, span)?;
        Ok(format!("rs.HashTable.add(mut {}, {}, {kept})", entry.map, entry.key))
    }

    /// The entry that an expression gives, or `find_entry`'s result.
    pub fn slot(&mut self, e: ExprId) -> R<Entry<'tcx>> {
        let span = self.span(e);
        if let Some(entry) = self.var_entry(e) {
            return Ok(entry);
        }
        let inner = self.peel(self.borrowed_arg(e));
        let thir = self.thir.clone();
        if let ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } =
            &thir[inner].kind
            && let ExprKind::Call { args, .. } = &thir[self.peel(*scrutinee)].kind
            && let Some((name, of)) = self.lookup_call(args[0])
            && name == "Result::ok"
            && self.tr.is_found_slot(self.et(of[0]))
        {
            let entry = self.slot(of[0])?;
            let (lines, ()) = self.buffer(|cx| cx.return_(Some(".None".into()), span))?;
            self.push(format!("if {} == {NONE} {}", entry.at.as_ref().unwrap(), braces(&lines)));
            return Ok(entry);
        }
        let Some((name, args)) = self.lookup_call(inner) else { return no(span, "an entry from elsewhere") };
        match name.as_str() {
            "HashTable::entry" | "HashTable::find_entry" => self.look_up(&args, span),
            "HashTable::insert_unique" => {
                let t = self.et(args[0]).peel_refs();
                let Some(item) = self.tr.table_item_type(t) else { return no(span, format!("adding to `{t}`")) };
                self.tr.ty(t, span)?;
                let texts = self.operands(&args, |cx, i, e| match i {
                    0 => cx.mut_place(e),
                    3 => Ok(String::new()),
                    _ => cx.val(e),
                })?;
                self.pure(args[3], span)?;
                let table = self.settled_place(&texts[0])?;
                let mut entry =
                    Entry { map: table, key: unsuffixed(&texts[1]), of: (item, item), tree: false, at: None };
                let added = self.add(&entry, &texts[2], span)?;
                let at = self.temp("at", "u64", &added);
                self.fixed.insert(at.clone());
                entry.at = Some(at);
                Ok(entry)
            }
            "Entry::or_insert" | "Entry::or_insert_with" if self.tr.is_slot(self.et(args[0])) => {
                let entry = self.slot(args[0])?;
                let at = entry.at.clone().unwrap();
                let (mut lines, value) = if name == "Entry::or_insert" {
                    // Rust makes it even if there is an item.
                    let value = self.val(args[1])?;
                    (Vec::new(), self.hold(&value, entry.of.0, "item", span)?)
                } else {
                    let clo = self.closure_of(args[1])?;
                    self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?
                };
                let (more, added) = self.buffer(|cx| cx.add(&entry, &value, span))?;
                lines.extend(more);
                lines.push(format!("{at} = {added}"));
                self.push(format!("if {at} == {NONE} {}", braces(&lines)));
                Ok(entry)
            }
            "VacantEntry::insert" if self.tr.is_slot(self.et(args[0])) => {
                let mut entry = self.slot(args[0])?;
                let value = self.val(args[1])?;
                let added = self.add(&entry, &value, span)?;
                let at = self.temp("at", "u64", &added);
                self.fixed.insert(at.clone());
                entry.at = Some(at);
                Ok(entry)
            }
            _ => no(span, format!("the entry from `{name}`")),
        }
    }

    fn slot_place(&mut self, e: ExprId) -> R<String> {
        let entry = self.slot(e)?;
        Ok(format!("{}.items[{}]", entry.map, entry.at.unwrap()))
    }

    /// `let entry = table.entry(…)` and its kind.
    pub fn bind_slot(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let t = self.et(init);
        if !self.tr.is_slot(t) && !self.tr.is_found_slot(t) {
            return Ok(false);
        }
        match &pat.kind {
            PatKind::Binding { mode, var, subpattern: None, .. } if mode.0 == rustc_ast::ByRef::No => {
                let entry = self.slot(init)?;
                self.entries.insert(var.0, entry);
            }
            PatKind::Wild => _ = self.slot(init)?,
            _ => return no(pat.span, "this pattern for an entry"),
        }
        Ok(true)
    }

    /// An entry as a statement.
    pub fn discard_slot(&mut self, e: ExprId) -> R<bool> {
        let t = self.et(e);
        if self
            .lookup_call(e)
            .is_some_and(|(name, args)| name == "OccupiedEntry::remove" && self.tr.is_slot(self.et(args[0])))
        {
            let (_, args) = self.lookup_call(e).unwrap();
            let entry = self.slot(args[0])?;
            self.push(format!("let _ = rs.HashTable.remove(mut {}, {})", entry.map, entry.at.unwrap()));
            return Ok(true);
        }
        if !self.tr.is_slot(t) || self.var_entry(e).is_some() {
            return Ok(false);
        }
        self.slot(e)?;
        Ok(true)
    }

    /// The place that a call returning `&mut` into a table refers to.
    pub fn table_place(&mut self, name: &str, args: &[ExprId]) -> R<Option<String>> {
        if matches!(name, "OccupiedEntry::get_mut" | "OccupiedEntry::into_mut")
            && self.tr.is_slot(self.et(args[0]).peel_refs())
        {
            return self.slot_place(args[0]).map(Some);
        }
        Ok(None)
    }

    /// `find_mut`: the condition under which there is an item, and its place.
    pub fn table_lookup(&mut self, args: &[ExprId], span: Span) -> R<(String, String)> {
        let entry = self.look_up(args, span)?;
        let at = entry.at.unwrap();
        Ok((format!("{at} != {NONE}"), format!("{}.items[{at}]", entry.map)))
    }

    /// `lookup.map(|x| &mut x.part)` in a function that returns it.
    pub fn seek_map(&mut self, args: &[ExprId], sought: &mut Sought, span: Span) -> R<()> {
        let by_mut = generic_first(self.et(args[0]));
        let Some((cond, place)) = self.mut_lookup(args[0])? else { return no(span, "`map` on this lookup") };
        let clo = self.closure_of(args[1])?;
        let (lines, ()) = self.buffer(|cx| {
            let part = cx.mapped_place(&clo, &place, by_mut, span)?;
            cx.sought(&part, sought, span)
        })?;
        self.push(format!("if {cond} {}", braces(&lines)));
        Ok(())
    }

    /// The place that a closure refers to when it is given `text`.
    fn mapped_place(&mut self, clo: &Clo<'tcx>, text: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let Clo::Inline { def, args: generic, env } = clo else { return no(span, "a function that returns `&mut`") };
        let (thir, body) = thir_of(self.tr, *def)?;
        if has_return(&thir) {
            return no(span, "a `&mut` that a closure returns early");
        }
        self.inside(thir, generic, (**env).clone(), |cx| {
            if let Some(pat) = cx.thir.clone().params.iter().nth(1).and_then(|p| p.pat.as_ref()) {
                cx.bind(pat, text, t)?;
            }
            cx.mut_place(body)
        })
    }

    /// `at.map(|i| &mut list[i])`
    pub fn seek_known(&mut self, args: &[ExprId], sought: &mut Sought, span: Span) -> R<()> {
        let of = generic_first(self.et(args[0]));
        if !self.tr.is_copy(of) || crate::order::holds_mut(self.et(args[0])) {
            return no(span, "this way to make an `Option<&mut T>`");
        }
        let given = self.view(args[0])?;
        let clo = self.closure_of(args[1])?;
        let name = self.fresh("known");
        self.fixed.insert(name.clone());
        let (lines, ()) = self.buffer(|cx| {
            let place = cx.mapped_place(&clo, &name, of, span)?;
            cx.sought(&place, sought, span)
        })?;
        self.push(format!("if {given} is .Some({name}) {}", braces(&lines)));
        Ok(())
    }

    /// Calls on tables and their entries.
    pub fn table_call(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if self.tr.table_item_type(t).is_some()
            && matches!(
                name,
                "HashTable::new"
                    | "HashTable::with_capacity"
                    | "HashTable::new_in"
                    | "HashTable::with_capacity_in"
                    | "Default::default"
            )
        {
            self.tr.ty(t, span)?;
            for &arg in args {
                if name.ends_with("_in") && arg == *args.last().unwrap() {
                    self.arena_alloc(arg)?;
                    continue;
                }
                if self.effects(arg) {
                    let size = self.val(arg)?;
                    self.push(format!("let _ = {size}"));
                }
            }
            return Ok(Some("rs.HashTable.new()".into()));
        }
        let Some(&first) = args.first() else { return Ok(None) };
        let of = self.et(first).peel_refs();
        if self.tr.is_slot(of) {
            return Ok(Some(match name {
                "OccupiedEntry::get" => self.slot_place(first)?,
                "OccupiedEntry::remove" => {
                    let entry = self.slot(first)?;
                    let shown = self.tr.ty(entry.of.0, span)?;
                    let call = format!("rs.HashTable.remove(mut {}, {})", entry.map, entry.at.unwrap());
                    let removed = self.temp("removed", &shown, &call);
                    // Nothing can be done with the vacant entry that comes with it.
                    format!("({}, ())", self.passed(&removed, entry.of.0))
                }
                _ => return no(span, format!("`{name}` on an entry of a `HashTable`")),
            }));
        }
        let Some(method) = name.strip_prefix("HashTable::") else { return Ok(None) };
        if self.tr.table_item_type(of).is_none() {
            return Ok(None);
        }
        self.tr.ty(of, span)?;
        Ok(Some(match method {
            "len" => format!("rs.HashTable.len({})", self.place(first)?),
            "is_empty" => format!("(rs.HashTable.len({}) == 0)", self.place(first)?),
            "clear" => {
                let place = self.mut_place(first)?;
                self.push(format!("rs.HashTable.clear(mut {place})"));
                "()".into()
            }
            "reserve" => {
                self.pure(args[2], span)?;
                if self.effects(args[1]) {
                    let size = self.val(args[1])?;
                    self.push(format!("let _ = {size}"));
                }
                "()".into()
            }
            "find" => {
                let entry = self.look_up(args, span)?;
                let shown = self.tr.ty(t, span)?;
                let at = entry.at.unwrap();
                let found = format!("if {at} != {NONE} {{ .Some({}.items[{at}]) }} else {{ .None }}", entry.map);
                self.temp("found", &shown, &found)
            }
            _ => return no(span, format!("`{name}`")),
        }))
    }

    /// The items of a table, whose order must not be seen.
    pub fn table_items(&mut self, table: ExprId, item: Ty<'tcx>, span: Span) -> R<Option<Pipe<'tcx>>> {
        let t = self.et(table);
        let Some(of) = self.tr.table_item_type(t.peel_refs()) else { return Ok(None) };
        if !t.is_ref() || t.ref_mutability() == Some(ty::Mutability::Mut) {
            return no(span, format!("taking the items out of `{t}`"));
        }
        let shown = self.tr.ty(of, span)?;
        let place = self.steady(table)?;
        let base = self.temp("items", &format!("[{shown}]"), &format!("{place}.items[..]"));
        let src = Src::Slice { base, lo: String::new(), hi: String::new(), back: false };
        Ok(Some(Pipe { src: Src::Table(Box::new(src)), stages: Vec::new(), item, from: item, live: false }))
    }
}
