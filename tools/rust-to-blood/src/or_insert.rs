//! `map.entry(k).or_insert(v)` and its kind: a `&mut` to a value in a map.
//!
//! A hash map lends the list of its values, so the value is changed where it
//! is. A tree lends nothing to change, and nor does a map whose keys are
//! references: the value is taken out, and goes back when the `&mut` ends.
use crate::exprs::{Clo, Cx, braces};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{FnOut, R, Tr, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    /// Whether this is a list, a table or a text, of which an empty one takes no memory.
    pub fn has_empty(&self, t: Ty<'tcx>) -> bool {
        self.collection(t).is_some() || ["Vec", "VecDeque", "String"].iter().any(|name| self.adt_is(t, name))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The place that `or_insert`, `or_insert_with` or `or_default` refers to.
    pub fn entry_place(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        let Some(how) = name.strip_prefix("Entry::").or(name.strip_prefix("EntryRef::")) else { return Ok(None) };
        let ("or_insert" | "or_insert_with" | "or_insert_with_key" | "or_default", Some((made, of))) =
            (how, self.lookup_call(args[0]))
        else {
            return Ok(None);
        };
        let (made, of, modify) = match made.as_str() {
            "Entry::and_modify" => match self.lookup_call(of[0]) {
                Some((made, inner)) => (made, inner, Some(of[1])),
                None => return no(span, "an entry that is not used where it is made"),
            },
            _ => (made, of, None),
        };
        let by_ref = made == "HashMap::entry_ref";
        if !by_ref && made != "HashMap::entry" && made != "BTreeMap::entry" {
            return no(span, "an entry that is not used where it is made");
        }
        let map = self.et(of[0]).peel_refs();
        let ty::Adt(_, kinds) = map.kind() else { return Ok(None) };
        let (key, value) = (kinds.type_at(0), kinds.type_at(1));
        let tree = self.tr.is_tree(map);
        let lent_key = self.tr.refers(key);
        let in_place = !tree && !lent_key && !self.tr.refers(value) && !self.holds_entered(value);
        let owner = if tree { "std.BTreeMap" } else { "std.Map" };
        // Blood takes no list of references out of a table.
        if self.tr.refers(value) && (tree || !self.tr.is_copy(value)) {
            return no(span, format!("an entry of `{map}`"));
        }
        let shown = self.tr.ty(value, span)?;
        let texts = self.operands(&of, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        let place = self.settled_place(&texts[0])?;
        if by_ref && !in_place {
            return no(span, format!("an entry of `{map}`"));
        }
        let given = match by_ref {
            true => self.sought_key(texts[1].clone(), self.et(of[1]), key, false, span)?,
            false => self.key_to_keep(tree, &texts[1], key, key, span)?,
        };
        self.no_array_key(map, "an entry", span)?;
        let key_type = match self.tr.table_key(key, span)? {
            Some(name) if !tree => name,
            _ if tree => self.tr.kept(key, span)?,
            _ => self.tr.ty(key, span)?,
        };
        self.no_array_key(map, "an entry", span)?;
        if in_place && place.starts_with("values") {
            // Blood takes the list of values for a view of the outer map, and changes nothing in it.
            return no(span, "an entry of a map in an entry of a map");
        }
        let name = self.temp("key", &key_type, &given);
        let key = if tree && self.tr.refers(key) { format!("move {name}") } else { self.passed(&name, key) };
        if let Some(change) = modify {
            let found = (owner, place, name, key);
            return self.changed_entry(found, value, in_place, change, (how, args), span).map(Some);
        }
        let (lines, new) = match how {
            "or_insert" => {
                // Rust makes it even if there is a value.
                let new = self.val(args[1])?;
                let new = self.hold(&new, value, "value", span)?;
                (Vec::new(), self.passed(&new, value))
            }
            "or_insert_with" => {
                let clo = self.closure_of(args[1])?;
                self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?
            }
            "or_insert_with_key" => {
                let clo = self.closure_of(args[1])?;
                let of = self.closure_sig(&clo, span)?.0[0];
                self.buffer(|cx| cx.apply(&clo, vec![(name.clone(), of)], span))?
            }
            _ => self.buffer(|cx| cx.default_of(value, span))?,
        };
        let new = unsuffixed(&new);
        let made = |found: &str, new: String| {
            let mut lines = lines.clone();
            lines.push(new);
            let new = if lines.len() == 1 { lines[0].clone() } else { braces(&lines) };
            format!("match {found} {{\n.Some(v) => v\n.None => {new}\n}}")
        };
        // Blood takes no value out by a key with references in it, so an empty one replaces it.
        let replaced = !tree && lent_key && !self.tr.refers(value) && self.tr.has_empty(value);
        if !tree && lent_key && !replaced && !self.tr.is_copy(value) {
            return no(span, format!("`{how}` on a table that holds references, which Blood can't compile"));
        }
        if in_place {
            let at = if how == "or_insert" {
                format!("std.Map.ensure(mut {place}, {key}, {new})")
            } else {
                let found = format!("std.Map.index_of_opt({place}, {name})");
                made(&found, format!("std.Map.put(mut {place}, {key}, {new})"))
            };
            let at = self.temp("at", "u64", &at);
            self.fixed.insert(at.clone());
            let values = self.fresh("values");
            self.push(format!("let {values} = std.Map.values_view_mut(mut {place})"));
            return Ok(Some(format!("{values}[{at}]")));
        }
        let take = if self.tr.is_copy(value) {
            format!("{owner}.get_cloned({place}, {name})")
        } else if replaced {
            format!("std.Map.replace(mut {place}, {name}.clone(), {})", self.default_of(value, span)?)
        } else {
            format!("{owner}.remove(mut {place}, {name})")
        };
        let entry = self.temp("entry", &shown, &made(&take, new));
        let back = format!("{owner}.insert(mut {place}, {key}, {})", self.passed(&entry, value));
        self.found_in.insert(back.clone(), vec![place]);
        self.refills.push((self.loops.len(), back));
        Ok(Some(entry))
    }

    /// Whether `value` holds a hash map of a type that this function looks for entries in.
    fn holds_entered(&self, value: Ty<'tcx>) -> bool {
        let inner: Vec<_> =
            value.walk().filter_map(|a| a.as_type()).filter(|&t| self.tr.collection(t) == Some("HashMap")).collect();
        !inner.is_empty() && self.enters(&self.thir, &inner)
    }

    fn enters(&self, thir: &Thir<'tcx>, maps: &[Ty<'tcx>]) -> bool {
        thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Call { ty, args, .. } => {
                matches!(ty.kind(), ty::FnDef(def, _) if matches!(self.std_name(*def).as_str(), "HashMap::entry" | "HashMap::entry_ref"))
                    && maps.contains(&self.mono(thir[args[0]].ty).peel_refs())
            }
            ExprKind::Closure(made) => {
                self.tr.tcx.thir_body(made.closure_id).is_ok_and(|(inside, _)| self.enters(&inside.borrow(), maps))
            }
            _ => false,
        })
    }

    /// The value that `make` gives to a vacant entry.
    fn entry_value(&mut self, how: &str, args: &[ExprId], value: Ty<'tcx>, span: Span) -> R<String> {
        let new = match how {
            "or_insert" => self.val(args[1])?,
            "or_insert_with" => {
                let clo = self.closure_of(args[1])?;
                self.apply(&clo, Vec::new(), span)?
            }
            "or_insert_with_key" => return no(span, "`or_insert_with_key` after `and_modify`"),
            _ => self.default_of(value, span)?,
        };
        Ok(unsuffixed(&new))
    }

    /// `map.entry(k).and_modify(change).or_insert(v)` and its kind.
    fn changed_entry(
        &mut self,
        (owner, map, name, key): (&str, String, String, String),
        value: Ty<'tcx>,
        in_place: bool,
        change: ExprId,
        (how, args): (&str, &[ExprId]),
        span: Span,
    ) -> R<String> {
        let clo = self.closure_of(change)?;
        let of = self.closure_sig(&clo, span)?.0[0];
        let changed = |cx: &mut Self, place: &str| {
            let open = cx.refills.len();
            cx.discard_call(&clo, vec![(place.to_owned(), of)], span)?;
            cx.put_back(open);
            Ok(())
        };
        let shown = self.tr.ty(value, span)?;
        let values = self.fresh("values");
        let view = format!("let {values} = std.Map.values_view_mut(mut {map})");
        if in_place {
            let at = self.temp("at", "u64", &format!("std.Map.index_of_opt({map}, {name}) ?? std.u64.MAX"));
            let place = format!("{values}[{at}]");
            let (mut lines, ()) = self.buffer(|cx| changed(cx, &place))?;
            lines.insert(0, view.clone());
            self.push(format!("if {at} != std.u64.MAX {}", braces(&lines)));
            // Rust makes the value of `or_insert` even if there is one.
            let given = if how == "or_insert" {
                let new = self.entry_value(how, args, value, span)?;
                let new = self.hold(&new, value, "value", span)?;
                Some(self.passed(&new, value))
            } else {
                None
            };
            let (lines, ()) = self.buffer(|cx| {
                let new = given.map_or_else(|| cx.entry_value(how, args, value, span), Ok)?;
                cx.push(format!("{at} = std.Map.put(mut {map}, {key}, {new})"));
                Ok(())
            })?;
            self.push(format!("if {at} == std.u64.MAX {}", braces(&lines)));
            self.push(view);
            return Ok(place);
        }
        let take = if self.tr.is_copy(value) {
            format!("{owner}.get_cloned({map}, {name})")
        } else {
            format!("{owner}.remove(mut {map}, {name})")
        };
        let taken = self.temp("taken", &format!("Option<{shown}>"), &take);
        let v = self.fresh("v");
        let (lines, ()) = self.buffer(|cx| {
            let given = cx.passed(&v, value);
            let lent = cx.temp("lent", &shown, &given);
            changed(cx, &lent)?;
            let back = cx.passed(&lent, value);
            cx.push(format!("{taken} = .Some({back})"));
            Ok(())
        })?;
        let whole = if self.tr.is_copy(value) { taken.clone() } else { format!("move {taken}") };
        self.push(format!("match {whole} {{\n.Some({v}) => {}\n.None => {{ {taken} = .None }}\n}}", braces(&lines)));
        let given = if how == "or_insert" {
            let new = self.entry_value(how, args, value, span)?;
            let new = self.hold(&new, value, "value", span)?;
            Some(self.passed(&new, value))
        } else {
            None
        };
        let (mut lines, new) = self.buffer(|cx| given.map_or_else(|| cx.entry_value(how, args, value, span), Ok))?;
        lines.push(new);
        let new = if lines.len() == 1 { lines[0].clone() } else { braces(&lines) };
        let entry = self.temp("entry", &shown, &format!("match {whole} {{\n.Some(v) => v\n.None => {new}\n}}"));
        let back = format!("{owner}.insert(mut {map}, {key}, {})", self.passed(&entry, value));
        self.found_in.insert(back.clone(), vec![map]);
        self.refills.push((self.loops.len(), back));
        Ok(entry)
    }

    /// Call a closure for what it does.
    fn discard_call(&mut self, clo: &Clo<'tcx>, args: Vec<(String, Ty<'tcx>)>, span: Span) -> R<()> {
        let text = self.apply(clo, args, span)?;
        if text != "()" {
            self.push(text);
        }
        Ok(())
    }

    /// The items of a constant list of texts, in a function that can store them in what it was lent.
    /// Blood takes a text from the list for a part of it, but not one that a function returns.
    pub fn stored_texts(&mut self, e: ExprId, span: Span) -> R<Option<Pipe<'tcx>>> {
        let tcx = self.tr.tcx;
        let ExprKind::NamedConst { def_id, args, .. } = self.thir[self.peel(e)].kind else { return Ok(None) };
        let ty::Array(item, _) = *self.et(e).kind() else { return Ok(None) };
        let params: Vec<_> = self.thir.params.iter().map(|p| self.mono(p.ty)).collect();
        if !(item.is_ref() && item.peel_refs().is_str()) || !self.tr.stores_views(&params) {
            return Ok(None);
        }
        let args = tcx.erase_and_anonymize_regions(self.mono(args));
        let Ok(Some(instance)) = ty::Instance::try_resolve(tcx, self.tr.env(), def_id, args) else { return Ok(None) };
        let id = rustc_middle::mir::interpret::GlobalId { instance, promoted: None };
        let Ok(Ok(valtree)) = tcx.const_eval_global_id_for_typeck(self.tr.env(), id, span) else { return Ok(None) };
        let list = ty::Value { ty: self.et(e), valtree };
        let texts = list.to_branch().iter().map(|c| self.tr.valtree(c.to_value(), span)).collect::<R<Vec<_>>>()?;
        let Some((last, others)) = texts.split_last() else { return Ok(None) };
        let mut arms: Vec<_> = others.iter().enumerate().map(|(i, text)| format!("{i} => {text}")).collect();
        arms.push(format!("_ => {last}"));
        let title = format!("{}_text", tcx.item_name(def_id).as_str().to_lowercase());
        let name = self.tr.helper(format!("texts {list:?}"), title, |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("fn {name}(i: u64)"),
                result: " -> view str".into(),
                body: format!("{{\nmatch i {{\n{}\n}}\n}}", arms.join("\n")),
                calls: Default::default(),
                needs: Default::default(),
            })
        })?;
        self.calls.insert(name.clone());
        let index = tcx.types.usize;
        let text = Clo::Param { name, inputs: vec![index], output: item };
        let src = Src::Range {
            lo: "0".into(),
            hi: texts.len().to_string(),
            inclusive: false,
            t: "u64".into(),
            back: false,
            open: String::new(),
        };
        Ok(Some(Pipe { src, stages: vec![Stage::Map(text, item)], item, from: index, live: false }))
    }
}
