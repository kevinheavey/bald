//! Clones that Blood's `clone` can't make: those with a `Clone` in them that is written by hand.
//!
//! Each type gets a function that clones it part by part, as the derived `Clone` does.
use crate::exprs::{Cx, atom, braces};
use crate::tr::{FnOut, R, no};
use rustc_hir::def::CtorKind;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this type has a `Clone` of its own that is written by hand.
    fn clones_by_hand(&self, t: Ty<'tcx>) -> bool {
        let tcx = self.tr.tcx;
        matches!(t.kind(), ty::Adt(def, _) if def.did().is_local())
            && (self.tr.trait_impl(t, tcx.lang_items().clone_trait(), None))
                .is_some_and(|found| !tcx.is_automatically_derived(found))
    }

    /// A clone of `x`, which `cloneable` refuses. `None` if this can't make it either.
    pub fn clone_parts(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if self.clones_by_hand(t) {
            let tcx = self.tr.tcx;
            let of = tcx.lang_items().clone_trait().unwrap();
            let method = tcx.associated_items(of).in_definition_order().find(|i| i.name().as_str() == "clone");
            let (def, args) = self.resolve(method.unwrap().def_id, tcx.mk_args(&[t.into()]), span)?;
            let name = self.tr.lone_instance(def, args, span)?;
            self.calls.insert(name.clone());
            return Ok(Some(format!("{name}({x})")));
        }
        let sized = |t: Ty<'tcx>| t.is_sized(self.tr.tcx, self.tr.env());
        let whole = match t.kind() {
            ty::Tuple(_) => true,
            ty::Adt(_, args) if t.is_box() => sized(args.type_at(0)),
            _ if self.tr.once_of(t).is_some() => true,
            ty::Adt(def, _) if def.did().is_local() => {
                !self.tr.carries(t) && self.tr.kept_fields(*def).count() == def.all_fields().count()
            }
            ty::Adt(..) => ["Vec", "Option", "HashMap"].iter().any(|n| self.tr.adt_is(t, n)),
            _ => false,
        };
        if !whole || !self.is_path(x.trim_end_matches(".view()")) {
            return Ok(None);
        }
        let shown = self.tr.ty(t, span)?;
        let key = format!("clone {shown}");
        let name = match self.tr.known_helper(&key) {
            // Each function that asks for one that was refused is refused where it asks.
            Some(name) if self.tr.failed.contains(&name) => return Ok(None),
            Some(name) => name,
            None => {
                let short = self.tr.short(t);
                let name = self.tr.reserve_helper(key, format!("clone_{short}"));
                let saved = std::mem::take(&mut self.calls);
                let made = self.buffer(|cx| cx.clone_body(t, &shown, span));
                let calls = std::mem::replace(&mut self.calls, saved);
                let (mut lines, value) = made.inspect_err(|_| {
                    self.tr.failed.insert(name.clone());
                })?;
                lines.push(value);
                self.tr.fns.push(FnOut {
                    name: name.clone(),
                    head: format!("fn {name}(x: {shown})"),
                    result: format!(" -> {shown}"),
                    body: braces(&lines),
                    calls,
                    needs: BTreeSet::new(),
                });
                name
            }
        };
        self.calls.insert(name.clone());
        Ok(Some(format!("{name}({x})")))
    }

    /// A clone of what a pattern finds, which can't be a cell: Blood would copy that.
    fn clone_found(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let apart = t.is_box() || ["Vec", "HashMap"].iter().any(|n| self.tr.adt_is(t, n));
        if !apart && self.tr.holds_cell(t, &mut Default::default()) {
            return no(span, format!("a clone of an enum with a cell in it: `{t}`"));
        }
        self.clone_text(x, t, span)
    }

    fn clone_body(&mut self, t: Ty<'tcx>, shown: &str, span: Span) -> R<String> {
        let tcx = self.tr.tcx;
        match t.kind() {
            ty::Tuple(ts) => {
                let parts = ts.iter().enumerate().map(|(i, t)| self.clone_text(&format!("x.{i}"), t, span));
                Ok(format!("({})", parts.collect::<R<Vec<_>>>()?.join(", ")))
            }
            ty::Adt(def, _) if def.did().is_local() && def.is_struct() => {
                let mut parts = Vec::new();
                for i in 0..def.non_enum_variant().fields.len() {
                    let (name, of) = self.field(t, i, span)?;
                    parts.push(format!("{name}: {}", self.clone_text(&format!("x.{name}"), of, span)?));
                }
                Ok(format!("{shown} {{ {} }}", parts.join(", ")))
            }
            ty::Adt(def, args) if def.did().is_local() && def.is_enum() => {
                let mut arms = Vec::new();
                let open = self.tr.open_parts(t).is_some();
                for (index, variant) in def.variants().iter_enumerated() {
                    let name = crate::tr::variant_name(variant);
                    let mut given = Vec::new();
                    let (mut lines, made) = self.buffer(|cx| {
                        let mut made = Vec::new();
                        for (i, f) in variant.fields.iter().enumerate() {
                            let of = tcx.normalize_erasing_regions(cx.tr.env(), f.ty(tcx, args));
                            let (part, field) = (format!("part_{i}"), crate::tr::field_name(f));
                            let value = if open {
                                let lent = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, of);
                                let shown = cx.tr.ty(if cx.tr.is_copy(of) || of.is_ref() { of } else { lent }, span)?;
                                let from = cx.open_part("x", t, index, i, span)?;
                                cx.push(format!("let {part}: {shown} = {from}"));
                                cx.clone_text(&part, of, span)?
                            } else {
                                cx.clone_found(&part, of, span)?
                            };
                            let named = variant.ctor_kind().is_none();
                            given.push(if named { format!("{field}: {part}") } else { part });
                            made.push(if named { format!("{field}: {value}") } else { value });
                        }
                        Ok(made)
                    })?;
                    let of = |list: &[String]| match variant.ctor_kind() {
                        Some(CtorKind::Const) => format!(".{name}"),
                        Some(CtorKind::Fn) => format!(".{name}({})", list.join(", ")),
                        None => format!(".{name} {{ {} }}", list.join(", ")),
                    };
                    lines.push(of(&made));
                    if open {
                        given = vec!["_".to_owned(); given.len()];
                    }
                    let taken =
                        if open && variant.ctor_kind().is_none() { format!(".{name} {{ .. }}") } else { of(&given) };
                    arms.push(format!("{taken} => {}", braces(&lines)));
                }
                Ok(format!("match x {{\n{}\n}}", arms.join("\n")))
            }
            ty::Adt(_, args) if t.is_box() => {
                Ok(format!("Box.new({})", self.clone_text("x.view()", args.type_at(0), span)?))
            }
            _ if let Some(inner) = self.tr.once_of(t) => {
                if self.tr.boxed_once(t).is_none() {
                    return Ok("std.cell.Cell.new(x.get())".into());
                }
                let of = self.tr.ty(inner, span)?;
                self.push(format!("let held = rs.held<{of}>(x)"));
                self.push(format!("let made: {shown} = rs.Once.new<{of}>()"));
                let (mut lines, value) = self.buffer(|cx| {
                    cx.push(format!("let value: view {of} = held.view()"));
                    cx.clone_text("value", inner, span)
                })?;
                lines.push(format!("rs.Once.fill<{of}>(made, {value})"));
                self.push(format!("if rs.Once.is_full(x) {}", braces(&lines)));
                self.push("rs.Held.back(mut held)");
                Ok("move made".into())
            }
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") => {
                self.push(format!("let made: {shown} = Vec.with_capacity(x.len())"));
                let (mut lines, item) = self.buffer(|cx| cx.clone_text("x[i]", args.type_at(0), span))?;
                lines.push(format!("made.push({item})"));
                self.push(format!("for i in 0..x.len() {}", braces(&lines)));
                Ok("move made".into())
            }
            ty::Adt(_, args) if self.tr.adt_is(t, "Option") => {
                let (mut lines, item) = self.buffer(|cx| cx.clone_found("item", args.type_at(0), span))?;
                lines.push(format!(".Some({item})"));
                Ok(format!("match x {{\n.Some(item) => {}\n.None => .None\n}}", braces(&lines)))
            }
            ty::Adt(_, args) if shown.starts_with("std.Map<") => {
                let (k, v) = (args.type_at(0), args.type_at(1));
                if self.tr.table_key(k, span)?.is_some() {
                    return no(span, format!("a clone of a table with such a key: `{t}`"));
                }
                let (of_k, of_v) = (self.tr.ty(k, span)?, self.tr.ty(v, span)?);
                self.push(format!("let keys: [{of_k}] = std.Map.keys_view(x)"));
                self.push(format!("let values: [{of_v}] = std.Map.values_view(x)"));
                self.push(format!("let made: {shown} = std.Map.with_capacity(x.len())"));
                let (mut lines, (key, value)) =
                    self.buffer(|cx| Ok((cx.clone_text("keys[i]", k, span)?, cx.clone_text("values[i]", v, span)?)))?;
                lines.push(format!("let _ = std.Map.replace(mut made, {}, {})", atom(&key), atom(&value)));
                self.push(format!("for i in 0..keys.len() {}", braces(&lines)));
                Ok("move made".into())
            }
            _ => no(span, format!("a clone of `{t}`")),
        }
    }
}
