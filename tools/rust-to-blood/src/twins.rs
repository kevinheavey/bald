//! Structs and enums that hold references, in a tree. Blood's trees refuse views,
//! so the tree has a type like it that owns what the references refer to, and two
//! functions copy a value to and from it.

use std::collections::BTreeSet;

use rustc_hir::def::CtorKind;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

use crate::paths::Named;
use crate::tr::{FnOut, R, Tr, field_name, no, variant_name};

impl<'tcx> Tr<'tcx> {
    pub fn has_twin(&self, t: Ty<'tcx>) -> bool {
        matches!(t.peel_refs().kind(), ty::Adt(def, _) if def.did().is_local()) && self.refers(t.peel_refs())
    }

    /// Whether a type with a twin is in `t`.
    pub fn holds_twin(&self, t: Ty<'tcx>) -> bool {
        self.has_twin(t) || matches!(t.peel_refs().kind(), ty::Tuple(ts) if ts.iter().any(|t| self.holds_twin(t)))
    }

    fn twin_key(&self, t: Ty<'tcx>, use_: &str) -> String {
        format!("{use_} {}", self.tcx.erase_and_anonymize_regions(t.peel_refs()))
    }

    /// The function that makes the twin of a value (`"keep"`), or the value (`"lend"`).
    pub fn twin_function(&self, t: Ty<'tcx>, use_: &str) -> Option<String> {
        self.known_helper(&self.twin_key(t, use_))
    }

    pub fn twin(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let t = t.peel_refs();
        let key = self.twin_key(t, "twin");
        if let Some(name) = self.known_helper(&key) {
            return if self.failed.contains(&name) { no(span, format!("a tree that holds `{t}`")) } else { Ok(name) };
        }
        let shown = self.ty(t, span)?;
        let short = self.short(t);
        let name = self.reserve_helper(key, format!("{shown}Kept"));
        let keep = self.reserve_helper(self.twin_key(t, "keep"), format!("keep_{short}"));
        let lend = self.reserve_helper(self.twin_key(t, "lend"), format!("lend_{short}"));
        let made = self.make_twin(t, &shown, [&name, &keep, &lend], span);
        if made.is_err() {
            self.failed.insert(name.clone());
        }
        made.map(|()| name)
    }

    fn make_twin(&mut self, t: Ty<'tcx>, shown: &str, [name, keep, lend]: [&str; 3], span: Span) -> R<()> {
        let ty::Adt(def, args) = *t.kind() else { unreachable!() };
        if !self.lent_fields(t).is_empty() {
            return no(span, format!("a tree that holds `{t}`"));
        }
        let mut calls = [BTreeSet::new(), BTreeSet::new()];
        let mut texts = [String::new(), String::new(), String::new()];
        for variant in def.variants() {
            // Each field's name, type in the twin, and copies.
            let mut fields = Vec::new();
            for (i, f) in variant.fields.iter().enumerate() {
                let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                if self.holds(of, def) || self.owned_text(def, f) || self.owned_list(def, f) {
                    return no(span, format!("a tree that holds `{t}`"));
                }
                let field = field_name(f);
                let x = if def.is_enum() { format!("a{i}") } else { format!("x.{field}") };
                let kept = self.owned(of, span)?;
                let to = self.copied(&x, of, true, &mut calls[0], span)?;
                let back = self.copied(&x, of, false, &mut calls[1], span)?;
                fields.push((field, x, [kept, to, back]));
            }
            let word = if def.is_enum() { variant_name(variant) } else { String::new() };
            let list = |sep: &str, make: &dyn Fn(&(String, String, [String; 3])) -> String| match variant.ctor_kind() {
                Some(CtorKind::Const) if def.is_enum() => String::new(),
                Some(CtorKind::Fn) if def.is_enum() => {
                    format!("({})", fields.iter().map(make).collect::<Vec<_>>().join(", "))
                }
                _ => {
                    let named: Vec<_> = fields.iter().map(|f| format!("{}: {}", f.0, make(f))).collect();
                    format!(" {{{sep}{}{sep}}}", named.join(if sep == "\n" { "\n" } else { ", " }))
                }
            };
            texts[0]
                .push_str(&format!("{word}{}\n", list(if def.is_enum() { " " } else { "\n" }, &|f| f.2[0].clone())));
            for i in [1, 2] {
                let made = list(" ", &|f| f.2[i].clone());
                texts[i].push_str(&if def.is_enum() {
                    format!(".{word}{} => .{word}{made}\n", list(" ", &|f| f.1.clone()))
                } else {
                    made
                });
            }
        }
        let [parts, to, back] = texts;
        let text = if def.is_enum() {
            format!("pub enum {name} {{\n{parts}}}\n")
        } else {
            format!("pub struct {name}{parts}")
        };
        self.type_text.insert(name.to_owned(), format!("// What a tree keeps of a `{shown}`.\n{text}"));
        let [to_calls, back_calls] = calls;
        for (f, from, to, body, calls) in [(keep, shown, name, to, to_calls), (lend, name, shown, back, back_calls)] {
            self.fns.push(FnOut {
                name: f.to_owned(),
                head: format!("pub fn {f}(x: {from})"),
                result: format!(" -> {to}"),
                body: if def.is_enum() {
                    format!("{{\nmatch x {{\n{body}}}\n}}")
                } else {
                    format!("{{\n{to}{body}\n}}")
                },
                calls,
                needs: BTreeSet::new(),
            });
        }
        Ok(())
    }

    /// A copy of the field `x` for the twin, or for the value.
    pub fn copied(&mut self, x: &str, t: Ty<'tcx>, keep: bool, calls: &mut BTreeSet<String>, span: Span) -> R<String> {
        if !self.refers(t) {
            return Ok(if self.is_copy(t) { x.to_owned() } else { format!("{x}.clone()") });
        }
        if let ty::Tuple(ts) = t.kind() {
            let parts = ts.iter().enumerate().map(|(i, t)| self.copied(&format!("{x}.{i}"), t, keep, calls, span));
            return Ok(format!("({})", parts.collect::<R<Vec<_>>>()?.join(", ")));
        }
        if let Some((item, n)) = self.few_items(t) {
            let items = (0..n).map(|i| self.copied(&format!("{x}[{i}]"), item, keep, calls, span));
            return Ok(format!("[{}]", items.collect::<R<Vec<_>>>()?.join(", ")));
        }
        let of = t.peel_refs();
        if !t.is_ref() {
            if let Some(name) = self.container_copy(t, keep, span)? {
                calls.insert(name.clone());
                return Ok(format!("{name}({x})"));
            }
            self.twin(of, span)?;
            let name = self.twin_function(of, if keep { "keep" } else { "lend" }).unwrap();
            calls.insert(name.clone());
            return Ok(format!("{name}({x})"));
        }
        // Blood's lists and maps hold these themselves.
        if self.is_record(of) {
            return self.copied(x, of, keep, calls, span);
        }
        let path = self.named(of) == Some(Named::Path);
        Ok(match of.kind() {
            ty::Str if keep => format!("rs.own_text({x})"),
            // Blood takes a slice of an item's text for a view of something that is gone.
            ty::Str if x.contains('[') => format!("rs.item_text({x})"),
            ty::Str => format!("{x}[..]"),
            _ if path && keep => format!("rs.PathBuf.new({x})"),
            _ if path => format!("rs.PathBuf.view({x})"),
            ty::Slice(_) if keep => format!("std.slice.to_vec({x})"),
            ty::Slice(_) => format!("{x}[..]"),
            // Small, so it is no view.
            _ if self.by_value(of) && !self.refers(of) => x.to_owned(),
            _ => return no(span, format!("a tree that holds a struct with `{t}`")),
        })
    }
}
