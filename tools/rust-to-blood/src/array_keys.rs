//! Trees whose keys are arrays.
//!
//! Blood's arrays have no order, so such a tree keeps each key in a type of its own that has one.
//! A key goes into it at each lookup and `insert`, and comes out of it where the tree is listed.
use crate::exprs::{Cx, atom};
use crate::tr::{FnOut, R, Tr, no};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'tcx> Tr<'tcx> {
    /// Whether a tree keeps a type of its own for this key.
    pub fn is_array_key(&self, key: Ty<'tcx>) -> bool {
        matches!(key.kind(), ty::Array(item, _) if item.is_integral() || item.is_bool())
    }

    /// The type for a key, with its order.
    pub fn array_key(&mut self, key: Ty<'tcx>, span: Span) -> R<String> {
        let id = format!("array key {key}");
        if let Some(name) = self.known_helper(&id) {
            return Ok(name);
        }
        let ty::Array(item, count) = key.kind() else { return no(span, format!("a tree ordered by `{key}`")) };
        let Some(count) = count.try_to_target_usize(self.tcx) else {
            return no(span, format!("the length of `{key}`"));
        };
        let (shown, item) = (self.ty(key, span)?, self.ty(*item, span)?);
        let name = self.reserve_helper(id, format!("{}{}x{count}Key", item[..1].to_uppercase(), &item[1..]));
        let order = format!(
            "impl std.Ord for {name} {{\nfn cmp(a: {name}, b: {name}) -> std.Ordering {{ std.slice.cmp(a.items[..], b.items[..]) }}\nfn unordered(_v: {name}) -> bool {{ false }}\n}}\n"
        );
        let text = format!(
            "// A tree's key of type `{shown}`, whose order Blood doesn't have.\npub struct {name} {{ items: {shown} }}\n\n{order}"
        );
        self.type_text.insert(name.clone(), text);
        Ok(name)
    }

    /// The function that lists what a tree or set with such keys holds, with the arrays themselves.
    fn array_lister(&mut self, key: Ty<'tcx>, part: &str, span: Span) -> R<String> {
        let id = format!("array {part} {key}");
        if let Some(name) = self.known_helper(&id) {
            return Ok(name);
        }
        let (kept, shown) = (self.array_key(key, span)?, self.ty(key, span)?);
        let name = self.reserve_helper(id, format!("{kept}.{part}"));
        let (of, tree, item, given, x) = match part {
            "entries" => ("<V: std.Clone>", "std.BTreeMap", format!("({shown}, V)"), "k, v", "(k.items, v.clone())"),
            "keys" => ("<V>", "std.BTreeMap", shown, "k, _", "k.items"),
            _ => ("", "std.BTreeSet", shown, "k", "k.items"),
        };
        let types = if tree == "std.BTreeMap" { format!("{kept}, V") } else { kept };
        self.fns.push(FnOut {
            name: name.clone(),
            head: format!("pub fn {name}{of}(tree: {tree}<{types}>)"),
            result: format!(" -> Vec<{item}>"),
            body: format!(
                "{{\nlet all: Vec<{item}> = []\n{tree}.for_each(tree) {{ {given} => all.push({x}) }}\nall\n}}"
            ),
            calls: BTreeSet::new(),
            needs: BTreeSet::new(),
        });
        Ok(name)
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// What a tree keeps for the key `x`, if that is an array.
    pub fn own_array(&mut self, x: &str, key: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if !self.tr.is_array_key(key) {
            return Ok(None);
        }
        let name = self.tr.array_key(key, span)?;
        Ok(Some(format!("{name} {{ items: {x} }}")))
    }

    /// A call that lists the items of a tree with such keys.
    pub fn listed_arrays(&mut self, tree: &str, key: Ty<'tcx>, part: &str, span: Span) -> R<Option<String>> {
        if !self.tr.is_array_key(key) {
            return Ok(None);
        }
        let name = self.tr.array_lister(key, part, span)?;
        self.calls.insert(name.clone());
        Ok(Some(format!("{name}({})", atom(tree))))
    }

    /// Refuse what is not translated for a tree with such keys.
    pub fn no_array_key(&self, tree: Ty<'tcx>, what: &str, span: Span) -> R<()> {
        match tree.peel_refs().kind() {
            ty::Adt(_, args) if self.tr.is_tree(tree.peel_refs()) && self.tr.is_array_key(args.type_at(0)) => {
                no(span, format!("{what} of `{}`", tree.peel_refs()))
            }
            _ => Ok(()),
        }
    }
}
