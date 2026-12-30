//! `match` on the entry of a hash table or tree. Blood has no entries, so the key
//! is looked up where the entry is made, and again where it is used.
use crate::exprs::{Cx, braces};
use crate::host::Dropped;
use crate::tr::{R, no};
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// What stands for an `OccupiedEntry` or `VacantEntry` in a variable.
#[derive(Clone)]
pub struct Entry<'tcx> {
    pub map: String,
    pub key: String,
    pub of: (Ty<'tcx>, Ty<'tcx>),
    pub tree: bool,
    /// The index of the item, for an entry of a `HashTable`.
    pub at: Option<String>,
}

/// A pattern, unless it is an `else`, with its guard and body. An `if` may have no `else`.
type Arm<'p, 'tcx> = (Option<&'p Pat<'tcx>>, Option<ExprId>, Option<ExprId>);

impl<'tcx> Cx<'_, 'tcx> {
    pub fn is_entry(&self, e: ExprId) -> bool {
        self.entry_args(e).is_some() || self.is_table_entry(e)
    }

    pub fn match_entry(&mut self, e: ExprId, arms: &[Arm<'_, 'tcx>], discard: bool, span: Span) -> R<String> {
        if self.is_table_entry(e) {
            let entry = self.slot(e)?;
            let there = format!("{} != std.u64.MAX", entry.at.as_ref().unwrap());
            return self.entry_arms(&there, &entry, arms, discard, span);
        }
        let args = self.entry_args(e).unwrap();
        let of = self.et(args[0]).peel_refs();
        let ty::Adt(_, kinds) = of.kind() else { return no(span, "an entry") };
        let (key, value) = (kinds.type_at(0), kinds.type_at(1));
        let tree = self.tr.is_tree(of);
        if self.tr.ty(self.et(args[1]), span)? != self.tr.ty(key, span)? {
            return no(span, "an entry found by another type");
        }
        // A key that is equal but not the same would take the place of the old one.
        if !(if tree { self.tr.exact(key) } else { self.tr.alike(key) })
            || tree && (self.tr.refers(key) || self.tr.refers(value))
            || [key, value].iter().any(|t| self.tr.dropped(*t) != Dropped::Never)
        {
            return no(span, format!("matching on an entry of `{of}`"));
        }
        self.no_array_key(of, "an entry", span)?;
        self.tr.ty(of, span)?;
        let texts = self.operands(&args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        let map = self.settled_place(&texts[0])?;
        let (shown, given) = match self.tr.table_key(key, span)? {
            Some(name) if !tree => (name, self.key_to_keep(tree, &texts[1], key, key, span)?),
            _ => (self.tr.ty(key, span)?, texts[1].clone()),
        };
        let key_name = self.temp("key", &shown, &given);
        let owner = if tree { "std.BTreeMap" } else { "std.Map" };
        let there = self.temp("there", "bool", &format!("{owner}.contains({map}, {key_name})"));
        let entry = Entry { map, key: key_name, of: (key, value), tree, at: None };
        self.entry_arms(&there, &entry, arms, discard, span)
    }

    fn entry_arms(
        &mut self,
        there: &str,
        entry: &Entry<'tcx>,
        arms: &[Arm<'_, 'tcx>],
        discard: bool,
        span: Span,
    ) -> R<String> {
        let ((pat, guard, body), rest) = arms.split_first().unwrap();
        let (vars, entries) = (self.vars.clone(), self.entries.clone());
        let mut cond = match pat {
            Some(pat) => self.entry_pattern(there, entry, pat)?,
            None => String::new(),
        };
        if let Some(guard) = guard {
            let guard = self.guard(*guard)?;
            cond = if cond.is_empty() { guard } else { format!("{cond} && {guard}") };
        } else if rest.is_empty() {
            // One of the arms matches, so the last one needs no test.
            cond.clear();
        }
        let mut lines = Vec::new();
        if let Some(body) = body {
            lines = self.body(*body, discard)?;
            if !discard {
                self.say_slice(&mut lines, *body);
            }
        }
        (self.vars, self.entries) = (vars, entries);
        if cond.is_empty() {
            return Ok(lines.join("\n"));
        }
        if rest.is_empty() {
            return no(span, "a guard on the last arm for an entry");
        }
        let (mut other, last) = self.buffer(|cx| cx.entry_arms(there, entry, rest, discard, span))?;
        if !last.is_empty() {
            other.push(last);
        }
        let other = if other.is_empty() { String::new() } else { format!(" else {}", braces(&other)) };
        Ok(format!("if {cond} {}{other}", braces(&lines)))
    }

    /// The condition for a pattern, whose variable stands for the entry.
    fn entry_pattern(&mut self, there: &str, entry: &Entry<'tcx>, pat: &Pat<'tcx>) -> R<String> {
        let other = || no(pat.span, "this pattern for an entry");
        let (adt, index, subpatterns) = match &pat.kind {
            PatKind::Wild => return Ok(String::new()),
            PatKind::Variant { adt_def, variant_index, subpatterns, .. } => (adt_def, *variant_index, subpatterns),
            _ => return other(),
        };
        for sub in subpatterns {
            match &sub.pattern.kind {
                PatKind::Wild => {}
                PatKind::Binding { mode, var, subpattern: None, .. } if mode.0 == rustc_ast::ByRef::No => {
                    self.entries.insert(var.0, entry.clone());
                }
                _ => return other(),
            }
        }
        Ok(match adt.variant(index).name.as_str() {
            "Occupied" | "Ok" => there.to_owned(),
            "Vacant" | "Err" if entry.at.is_some() => format!("!({there})"),
            "Vacant" => format!("!{there}"),
            _ => return other(),
        })
    }

    fn entry_of(&self, e: ExprId) -> Option<Entry<'tcx>> {
        let var: HirId = match &self.thir[self.peel(self.borrowed_arg(e))].kind {
            ExprKind::VarRef { id } => id.0,
            _ => return None,
        };
        self.entries.get(&var).cloned()
    }

    /// `entry.insert(value)` as a statement, for a vacant entry.
    pub fn fill_entry(&mut self, e: ExprId) -> R<bool> {
        if self.discard_slot(e)? || self.entry_statement(e)? {
            return Ok(true);
        }
        let (name, args) = self.lookup_call(e).unwrap_or_default();
        let hashed = name == "RawVacantEntryMut::insert_hashed_nocheck";
        if !hashed && name != "VacantEntry::insert" {
            return Ok(false);
        }
        let span = self.span(e);
        let Some(entry) = self.entry_of(args[0]) else { return no(span, "an entry from elsewhere") };
        let (key, value) = if hashed {
            if self.effects(args[1]) {
                return no(span, format!("`{name}` with this hash"));
            }
            let mut texts = self.operands(&args[2..], |cx, _, e| cx.val(e))?;
            let value = texts.pop().unwrap();
            (self.key_to_keep(entry.tree, &texts[0], entry.of.0, entry.of.0, span)?, value)
        } else {
            let value = self.val(args[1])?;
            (self.passed(&entry.key, entry.of.0), value)
        };
        let owner = if entry.tree { "std.BTreeMap" } else { "std.Map" };
        self.push(format!("{owner}.insert(mut {}, {key}, {value})", entry.map));
        Ok(true)
    }

    /// `entry.get_mut()` and `entry.into_mut()`, for an occupied entry.
    pub fn entered_place(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if !matches!(crate::raw_entries::plain_name(name), "OccupiedEntry::get_mut" | "OccupiedEntry::into_mut") {
            return Ok(None);
        }
        let Some(entry) = self.entry_of(args[0]) else { return no(span, "an entry from elsewhere") };
        let (key, value) = entry.of;
        let taken = !entry.tree && self.tr.refers(key) && (self.tr.is_copy(value) || self.tr.has_empty(value));
        if entry.tree || self.tr.refers(key) && !taken || self.tr.refers(value) {
            return no(span, format!("`{name}` of this map"));
        }
        if taken {
            // Blood lends no value to change by a key with references in it.
            let Entry { map, key, .. } = entry;
            let shown = self.tr.ty(value, span)?;
            let found = if self.tr.is_copy(value) {
                format!("std.Map.get_cloned({map}, {key})")
            } else {
                format!("std.Map.replace(mut {map}, {key}.clone(), {})", self.default_of(value, span)?)
            };
            let found = self.temp("entry", &shown, &format!("rs.unwrap({found})"));
            let back = format!("std.Map.insert(mut {map}, {key}.clone(), {})", self.passed(&found, value));
            self.found_in.insert(back.clone(), vec![map]);
            self.refills.push((self.loops.len(), back));
            return Ok(Some(found));
        }
        let at = format!("std.Map.index_of_opt({}, {}) ?? std.u64.MAX", entry.map, entry.key);
        let at = self.temp("at", "u64", &at);
        self.fixed.insert(at.clone());
        let values = self.fresh("values");
        self.push(format!("let {values} = std.Map.values_view_mut(mut {})", entry.map));
        Ok(Some(format!("{values}[{at}]")))
    }

    pub fn entry_call(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let method = match crate::raw_entries::plain_name(name).split_once("::") {
            Some(("OccupiedEntry", method)) => method,
            Some(("VacantEntry", method @ "key")) => method,
            _ => return Ok(None),
        };
        let Some(entry) = self.entry_of(args[0]) else { return no(span, "an entry from elsewhere") };
        let Entry { map, key, of, tree, .. } = entry;
        let owner = if tree { "std.BTreeMap" } else { "std.Map" };
        Ok(Some(match method {
            "key" if !tree && self.tr.table_key(of.0, span)?.is_some() => format!("{key}.key"),
            "key" => key,
            "get" => {
                let found = self.found_at(tree, &map, &key, of.1, t, span)?;
                let shown = self.tr.ty(t, span)?;
                let text = self.fork(
                    &found,
                    ("Some", "v"),
                    |_, v| Ok(v.to_owned()),
                    ("None", ""),
                    |_, _| Ok(format!("rs.unreachable<{shown}>()")),
                )?;
                self.temp("entry", &shown, &text)
            }
            "insert" => {
                let value = self.val(args[1])?;
                let key = self.clone_text(&key, of.0, span)?;
                format!("rs.unwrap({owner}.replace(mut {map}, {key}, {value}))")
            }
            "remove" if !tree && self.tr.refers(of.0) => {
                format!("rs.unwrap(std.Map.shift_remove(mut {map}, {key}))")
            }
            "remove" => format!("rs.unwrap({owner}.remove(mut {map}, {key}))"),
            _ => return no(span, format!("`{name}`")),
        }))
    }
}
