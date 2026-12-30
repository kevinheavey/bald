//! Hash tables that give away, change or drop their items, and the entries of
//! those whose values are references.
use crate::exprs::{Cx, braces};
use crate::iters::{Pipe, Src};
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// A list from its first item to its last.
fn listed<'tcx>(base: String) -> Src<'tcx> {
    Src::Slice { base, lo: String::new(), hi: String::new(), back: false }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The items of a hash table by value or as `&mut`, where their order is hidden.
    pub fn hash_items(&mut self, table: ExprId, part: &str, span: Span) -> R<Option<Pipe<'tcx>>> {
        let given = self.et(table);
        let t = given.peel_refs();
        let (Some(kind @ ("HashMap" | "HashSet")), ty::Adt(_, args)) = (self.tr.collection(t), t.kind()) else {
            return Ok(None);
        };
        let tcx = self.tr.tcx;
        let key = args.type_at(0);
        let pipe = |src, item| Pipe { src, stages: Vec::new(), item, from: item, live: false };
        let pair = |a, b| Src::Zip(Box::new(a), Box::new(b));
        let known = |src, item| Ok(Some(pipe(Src::Table(Box::new(src)), item)));
        if given.is_ref() {
            // `&mut` to the values.
            if kind != "HashMap" || given.ref_mutability() != Some(ty::Mutability::Mut) {
                return Ok(None);
            }
            let value = args.type_at(1);
            if self.tr.refers(key) || self.tr.refers(value) {
                // Blood lends nothing to change in a map that holds references.
                return no(span, format!("iterating over `{given}`"));
            }
            let place = self.mut_place(table)?;
            let place = self.settled_place(&place)?;
            let of_key = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, key);
            let of_value = Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, value);
            let keys = match part {
                "values" => None,
                _ => {
                    let shown = self.tr.ty(key, span)?;
                    Some(self.temp("keys", &format!("Vec<{shown}>"), &format!("std.Map.keys({place})")))
                }
            };
            let values = self.fresh("values");
            self.push(format!("let {values} = std.Map.values_view_mut(mut {place})"));
            let values = pipe(listed(values), of_value);
            return match keys {
                None => known(values.src, of_value),
                Some(keys) => {
                    let item = Ty::new_tup(tcx, &[of_key, of_value]);
                    known(pair(pipe(listed(keys), of_key), values), item)
                }
            };
        }
        let value = (kind == "HashMap").then(|| args.type_at(1));
        for t in [Some(key), value].into_iter().flatten() {
            if self.tr.dropped(t) != crate::host::Dropped::Never {
                return no(span, format!("taking the items out of `{t}`"));
            }
        }
        let place = self.steady(table)?;
        let text = kind == "HashSet" && self.tr.text_key(key).is_some();
        // What is copied may stay where it is, but Blood ties a reference from there to the table.
        let mut list = |t: Ty<'tcx>, name: &str, call: &str, copy: &str| {
            let shown = self.tr.ty(t, span)?;
            Ok(if self.tr.is_copy(t) && !self.tr.refers(t) {
                pipe(listed(self.temp(name, &format!("[{shown}]"), &format!("{call}({place})"))), t)
            } else {
                pipe(Src::Owned { vec: self.temp(name, &format!("Vec<{shown}>"), &format!("{copy}({place})")) }, t)
            })
        };
        let keys = |list: &mut dyn FnMut(Ty<'tcx>, &str, &str, &str) -> R<Pipe<'tcx>>| match kind {
            "HashSet" if !text => list(key, "items", "std.Set.items_view", "std.Set.items"),
            _ => list(key, "keys", "std.Map.keys_view", "std.Map.keys"),
        };
        let values = |list: &mut dyn FnMut(Ty<'tcx>, &str, &str, &str) -> R<Pipe<'tcx>>| {
            list(value.unwrap(), "values", "std.Map.values_view", "std.Map.values")
        };
        match (part, value) {
            ("keys", _) | (_, None) => known(keys(&mut list)?.src, key),
            ("values", Some(value)) => known(values(&mut list)?.src, value),
            (_, Some(value)) => {
                let (keys, values) = (keys(&mut list)?, values(&mut list)?);
                known(pair(keys, values), Ty::new_tup(tcx, &[key, value]))
            }
        }
    }

    /// `retain` on a hash table, whose closure must not tell the order.
    pub fn hash_retain(&mut self, args: &[ExprId], span: Span) -> R<Option<String>> {
        let of = self.et(args[0]).peel_refs();
        let (Some(kind @ ("HashMap" | "HashSet")), ty::Adt(_, kinds)) = (self.tr.collection(of), of.kind()) else {
            return Ok(None);
        };
        let key = kinds.type_at(0);
        let value = (kind == "HashMap").then(|| kinds.type_at(1));
        let place = self.mut_place(args[0])?;
        let place = self.settled_place(&place)?;
        let test = self.closure_of(args[1])?;
        let drops = [Some(key), value].into_iter().flatten().any(|t| self.tr.dropped(t) != crate::host::Dropped::Never);
        if drops || self.closure_acts(&test) {
            return no(span, format!("`{kind}::retain` where its order could be seen"));
        }
        let (tcx, k) = (self.tr.tcx, self.fresh("key"));
        let of_key = (k.clone(), Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, key));
        let text = kind == "HashSet" && self.tr.text_key(key).is_some();
        let (owner, keys) =
            if value.is_none() && !text { ("std.Set", "std.Set.items") } else { ("std.Map", "std.Map.keys") };
        // Blood's `remove` takes no table whose keys are views, so what stays goes to a new one.
        let fresh = if key.is_ref() {
            if !value.is_none_or(|v| self.tr.is_copy(v)) {
                return no(span, format!("`{kind}::retain` of `{of}`"));
            }
            let shown = self.tr.ty(of, span)?;
            Some(self.temp("kept", &shown, &format!("{owner}.new()")))
        } else {
            None
        };
        let (lines, ()) = self.buffer(|cx| {
            if let Some(fresh) = &fresh {
                // A key of the loop is a view of the list of keys.
                let (part, shown) = (cx.fresh("part"), cx.tr.ty(key, span)?);
                cx.push(format!("let {part}: {shown} = {k}"));
                let Some(value) = value else {
                    let kept = cx.apply(&test, vec![(part.clone(), of_key.1)], span)?;
                    cx.push(format!("if {kept} {{ let _ = {owner}.insert(mut {fresh}, {part}) }}"));
                    return Ok(());
                };
                let (v, shown) = (cx.fresh("value"), cx.tr.ty(value, span)?);
                cx.push(format!("let {v}: {shown} = rs.unwrap(std.Map.get_cloned({place}, {part}))"));
                let of_value = (v.clone(), Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, value));
                let kept = cx.apply(&test, vec![(part.clone(), of_key.1), of_value], span)?;
                cx.push(format!("if {kept} {{ std.Map.insert(mut {fresh}, {part}, {v}) }}"));
                return Ok(());
            }
            let Some(value) = value else {
                let kept = cx.apply(&test, vec![of_key], span)?;
                cx.push(format!("if !({kept}) {{ let _ = {owner}.remove(mut {place}, {k}) }}"));
                return Ok(());
            };
            // Each value is taken out and put back, as the closure may change it.
            let (v, shown) = (cx.fresh("value"), cx.tr.ty(value, span)?);
            cx.push(format!("let {v}: {shown} = rs.unwrap(std.Map.remove(mut {place}, {k}))"));
            let of_value = (v.clone(), Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, value));
            let kept = cx.apply(&test, vec![of_key, of_value], span)?;
            let (k, v) = (cx.passed(&k, key), cx.passed(&v, value));
            cx.push(format!("if {kept} {{ std.Map.insert(mut {place}, {k}, {v}) }}"));
            Ok(())
        })?;
        self.push(format!("for {k} in {keys}({place}) {}", braces(&lines)));
        if let Some(fresh) = fresh {
            self.push(format!("{place} = move {fresh}"));
        }
        Ok(Some("()".into()))
    }

    /// `entry(k).or_insert(v)`, `entry(k).or_default().push(x)` and
    /// `entry(k).and_modify(f).or_insert(v)` on a hash map as statements.
    pub fn entry_statement(&mut self, e: ExprId) -> R<bool> {
        let span = self.span(e);
        let Some((name, args)) = self.lookup_call(e) else { return Ok(false) };
        let mut inner = self.borrowed_arg(*args.first().unwrap_or(&e));
        if let ExprKind::Deref { arg } = &self.thir[inner].kind {
            inner = self.peel(*arg);
        }
        let Some((made, of)) = self.lookup_call(inner) else { return Ok(false) };
        match (name.as_str(), made.as_str()) {
            ("Entry::or_insert", "HashMap::entry") => {
                let map = self.et(of[0]).peel_refs();
                let ty::Adt(_, kinds) = map.kind() else { return Ok(false) };
                if self.tr.text_key(kinds.type_at(0)).is_some() && !self.tr.refers(kinds.type_at(1))
                    || self.tr.dropped(kinds.type_at(1)) != crate::host::Dropped::Never
                {
                    return Ok(false);
                }
                self.tr.ty(map, span)?;
                let parts = [of[0], of[1], args[1]];
                let texts = self.entry_parts(&parts, &[kinds.type_at(0), kinds.type_at(1)], span)?;
                self.push(format!("let _ = std.Map.ensure(mut {}, {}, {})", texts[0], texts[1], unsuffixed(&texts[2])));
                Ok(true)
            }
            ("Vec::push", "Entry::or_default") => {
                let Some((_, of)) = self.lookup_call(of[0]).filter(|(name, _)| name == "HashMap::entry") else {
                    return Ok(false);
                };
                let map = self.et(of[0]).peel_refs();
                let ty::Adt(_, kinds) = map.kind() else { return Ok(false) };
                let item = self.et(args[1]);
                if !self.tr.refers(item) || !self.tr.adt_is(kinds.type_at(1), "Vec") {
                    return Ok(false);
                }
                self.tr.ty(map, span)?;
                let texts = self.entry_parts(&[of[0], of[1], args[1]], &[kinds.type_at(0), item], span)?;
                self.push(format!("std.Map.push_entry(mut {}, {}, {})", texts[0], texts[1], texts[2]));
                Ok(true)
            }
            ("Entry::or_insert", "Entry::and_modify") => {
                let Some((_, entry)) = self.lookup_call(of[0]).filter(|(name, _)| name == "HashMap::entry") else {
                    return Ok(false);
                };
                let map = self.et(entry[0]).peel_refs();
                let ty::Adt(_, kinds) = map.kind() else { return Ok(false) };
                let (key, value) = (kinds.type_at(0), kinds.type_at(1));
                // Blood takes no list of references out of a table.
                if self.tr.refers(value) && !self.tr.is_copy(value) {
                    return Ok(false);
                }
                if self.tr.dropped(value) != crate::host::Dropped::Never || !self.only_gives(args[1]) {
                    return Ok(false);
                }
                self.tr.ty(map, span)?;
                let shown = (self.tr.ty(key, span)?, self.tr.ty(value, span)?);
                let texts = self.operands(&entry, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
                let place = self.settled_place(&texts[0])?;
                let given = self.to_keep(false, &texts[1], key, span)?;
                let name = self.temp("key", &shown.0, &given);
                let change = self.closure_of(of[1])?;
                let mut_value = Ty::new_mut_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, value);
                let taken = if self.tr.is_copy(value) { "std.Map.get_cloned(" } else { "std.Map.remove(mut " };
                let (there, ()) = self.buffer(|cx| {
                    let old = cx.temp("value", &shown.1, &format!("rs.unwrap({taken}{place}, {name}))"));
                    let done = cx.apply(&change, vec![(old.clone(), mut_value)], span)?;
                    if done != "()" {
                        cx.push(done);
                    }
                    let (k, v) = (cx.passed(&name, key), cx.passed(&old, value));
                    cx.push(format!("std.Map.insert(mut {place}, {k}, {v})"));
                    Ok(())
                })?;
                let (new, ()) = self.buffer(|cx| {
                    let text = cx.val(args[1])?;
                    let text = cx.hold(&text, value, "value", span)?;
                    let (k, v) = (cx.passed(&name, key), cx.passed(&text, value));
                    cx.push(format!("std.Map.insert(mut {place}, {k}, {})", unsuffixed(&v)));
                    Ok(())
                })?;
                self.push(format!("if std.Map.contains({place}, {name}) {} else {}", braces(&there), braces(&new)));
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// The map, key and value of an entry in a call that keeps the last two.
    fn entry_parts(&mut self, args: &[ExprId], kinds: &[Ty<'tcx>], span: Span) -> R<Vec<String>> {
        let mut texts = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        for (x, &t) in texts[1..].iter_mut().zip(kinds) {
            let kept = self.to_keep(false, x, t, span)?;
            *x = if self.tr.refers(t) { self.stored(&kept, t, span)? } else { kept };
        }
        Ok(texts)
    }
}
