//! Hash tables, trees, heaps, and slices of arrays.
//!
//! Blood's trees refuse to hold views, so a tree of references holds copies of
//! what they refer to. Its hash tables may hold views. Iterating over a hash
//! table and taking a heap apart are left to `order.rs`: the order differs from Rust's.
use crate::exprs::{Clo, Cx, Var, atom, braces, is_literal, split_tuple, thir_of};
use crate::iters::{Pipe, Src, Stage};
use crate::models::generic_first;
use crate::paths::Named;
use crate::tr::{FnOut, R, Tr, field_name, no, unsuffixed};
use rustc_hir::def_id::LocalDefId;
use rustc_middle::thir::{self, ExprId, ExprKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// Without scopes, borrows and blocks that hold only a value.
pub fn bare(thir: &thir::Thir<'_>, e: ExprId) -> ExprId {
    match &thir[e].kind {
        ExprKind::Scope { value, .. } => bare(thir, *value),
        ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => bare(thir, *arg),
        ExprKind::Block { block } if thir[*block].stmts.len() < 2 => match (&thir[*block].stmts[..], thir[*block].expr)
        {
            ([], Some(tail)) => bare(thir, tail),
            ([only], None) => match &thir[*only].kind {
                thir::StmtKind::Expr { expr, .. } => bare(thir, *expr),
                _ => e,
            },
            _ => e,
        },
        _ => e,
    }
}

/// The function of the crate that is called with only `self`, whose text a body gives.
fn part_of_self(thir: &thir::Thir<'_>, e: ExprId) -> Option<LocalDefId> {
    let ExprKind::Call { fun, args, .. } = &thir[bare(thir, e)].kind else { return None };
    let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return None };
    let own = args.len() == 1 && matches!(thir[bare(thir, args[0])].kind, ExprKind::VarRef { .. });
    own.then(|| def.as_local()).flatten()
}

impl<'tcx> Tr<'tcx> {
    /// The name of a table, tree or heap type.
    pub fn collection(&self, t: Ty<'tcx>) -> Option<&'static str> {
        let ty::Adt(def, _) = t.kind() else { return None };
        if def.did().is_local() {
            return None;
        }
        Some(match self.path(def.did()).as_str() {
            "std::collections::BTreeMap" => "BTreeMap",
            "std::collections::BTreeSet" => "BTreeSet",
            "std::collections::HashMap" | "hashbrown::HashMap" => "HashMap",
            "std::collections::HashSet" | "hashbrown::HashSet" => "HashSet",
            "std::collections::BinaryHeap" => "BinaryHeap",
            _ => return None,
        })
    }

    pub fn is_tree(&self, t: Ty<'tcx>) -> bool {
        matches!(self.collection(t), Some("BTreeMap" | "BTreeSet"))
    }

    pub fn refers(&self, t: Ty<'tcx>) -> bool {
        t.is_ref() || self.holds_view(t)
    }

    /// Whether a function lends a constant table of lists or of large arrays, given nothing that it
    /// could be of. No view of a constant leaves a function in Blood, except of texts and bytes.
    pub fn lends_table(&self, sig: &ty::FnSig<'tcx>) -> bool {
        let output = sig.output();
        let of = output.peel_refs();
        let lists = of.builtin_index().is_some_and(|item| {
            let mut parts = item.walk().filter_map(|part| part.as_type());
            parts.any(|t| t.is_ref() && t.peel_refs().builtin_index().is_some())
        });
        let given = |t: &Ty<'tcx>| t.is_ref() || self.holds_view(*t);
        output.is_ref() && (lists || of.is_array() && !self.by_value(of)) && !sig.inputs().iter().any(given)
    }

    /// Whether a function lists references into a tree. Blood gives a tree's items as copies, of which
    /// no view leaves the function.
    pub fn lists_tree(&self, sig: &ty::FnSig<'tcx>) -> bool {
        self.adt_is(sig.output(), "Vec")
            && self.refers(generic_first(sig.output()))
            && sig.inputs().iter().any(|t| t.is_ref() && self.is_tree(t.peel_refs()))
    }

    /// Whether a cell is in a value or in what it refers to.
    pub fn changes(&self, t: Ty<'tcx>) -> bool {
        t.walk().filter_map(|part| part.as_type()).any(|t| self.holds_cell(t, &mut Default::default()))
    }

    pub fn collection_type(&mut self, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let (Some(name), ty::Adt(_, args)) = (self.collection(t), t.kind()) else { return Ok(None) };
        let first = args.type_at(0);
        Ok(Some(match name {
            "BTreeMap" | "BTreeSet" => {
                let array = self.is_array_key(first);
                if !array && !self.has_order(first) && !self.own_order(first, span)? {
                    return no(span, format!("a tree ordered by `{first}`"));
                }
                if self.changes(t) {
                    // Reading a tree copies what it holds.
                    return no(span, format!("a tree that holds a cell: `{t}`"));
                }
                if self.holds_twin(first) {
                    return no(span, format!("a tree ordered by `{first}`"));
                }
                let key = if array { self.array_key(first, span)? } else { self.kept(first, span)? };
                if name == "BTreeSet" {
                    format!("std.BTreeSet<{key}>")
                } else {
                    format!("std.BTreeMap<{key}, {}>", self.kept(args.type_at(1), span)?)
                }
            }
            "BinaryHeap" => {
                if !self.has_order(first) || self.refers(first) {
                    return no(span, format!("a heap of `{first}`"));
                }
                format!("std.BinaryHeap<{}>", self.ty(first, span)?)
            }
            _ => {
                let made = self.table_key(first, span)?;
                let hashed = made.is_some();
                let key = match made {
                    Some(name) => name,
                    None => self.ty(first, span)?,
                };
                let by_text = name == "HashSet" && self.text_key(first).is_some();
                if !by_text && !hashed && !self.has_hash(first, span)? && !self.own_hash(first, span)? {
                    return no(span, format!("a hash table of `{first}`"));
                }
                if by_text {
                    self.key_text(first, span)?;
                    format!("std.Map<{key}, ()>")
                } else if name == "HashSet" {
                    format!("std.Set<{key}>")
                } else {
                    format!("std.Map<{key}, {}>", self.ty(args.type_at(1), span)?)
                }
            }
        }))
    }

    /// Whether these are hash tables that Blood compares as Rust does: by what they hold.
    pub fn equal_tables(&self, a: Ty<'tcx>, b: Ty<'tcx>) -> bool {
        let (ty::Adt(da, of), ty::Adt(db, with)) = (a.kind(), b.kind()) else { return false };
        let values = if self.adt_is(a, "HashSet") { 1 } else { 2 };
        da == db
            && (values == 1 || self.adt_is(a, "HashMap"))
            && self.collection(a).is_some()
            && of.types().take(values).eq(with.types().take(values))
            && of
                .types()
                .take(values)
                .all(|t| self.derived_eq(t) && (!t.is_ref() || t.peel_refs().is_str() && values == 1))
    }

    /// Whether a value of this type has a hash table in it.
    pub fn has_table(&self, t: Ty<'tcx>) -> bool {
        match t.kind() {
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.has_table(*t),
            ty::Tuple(ts) => ts.iter().any(|t| self.has_table(t)),
            ty::Adt(def, args) if def.did().is_local() => def.all_fields().any(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                !self.holds(field, *def) && self.has_table(field)
            }),
            ty::Adt(_, args) => {
                self.adt_is(t, "HashSet") || self.adt_is(t, "HashMap") || args.types().any(|t| self.has_table(t))
            }
            _ => false,
        }
    }

    /// The function that lends the text of a type of this crate, which is hashed and found by it.
    /// Blood's sets are found only by their items, and its maps also by what hashes alike.
    /// Besides, the `hash` of the crate that Blood's stands for.
    pub fn text_key(&self, t: Ty<'tcx>) -> Option<(LocalDefId, LocalDefId)> {
        let tcx = self.tcx;
        if !matches!(t.kind(), ty::Adt(def, _) if def.did().is_local()) || !self.derived_eq(t) {
            return None;
        }
        let borrow = tcx.get_diagnostic_item(rustc_span::Symbol::intern("Borrow"))?;
        let found = self.trait_impl(t, Some(borrow), Some(tcx.types.str_))?;
        let method = tcx.associated_items(found).in_definition_order().find(|i| i.is_fn())?.def_id.as_local()?;
        // A text finds its key only if both hash alike, so `hash` must hash the same text and nothing else.
        let hash = tcx.all_impls(tcx.get_diagnostic_item(rustc_span::sym::Hash)?).find(|&i| {
            let of = tcx.type_of(i).instantiate_identity().skip_norm_wip();
            i.is_local() && matches!((of.kind(), t.kind()), (ty::Adt(a, _), ty::Adt(b, _)) if a == b)
        })?;
        let hash = tcx.associated_items(hash).in_definition_order().find(|i| i.is_fn())?.def_id.as_local()?;
        let (thir, body) = tcx.thir_body(hash).ok()?;
        let thir = thir.borrow();
        let ExprKind::Call { fun, args, .. } = &thir[bare(&thir, body)].kind else { return None };
        let hashes = matches!(thir[*fun].ty.kind(), ty::FnDef(def, _) if tcx.opt_item_name(*def).is_some_and(|n| n.as_str() == "hash") && !def.is_local());
        let same = hashes && thir[args[0]].ty.peel_refs().is_str() && {
            let (other, body) = tcx.thir_body(method).ok()?;
            let given = part_of_self(&thir, args[0]);
            given.is_some() && given == part_of_self(&other.borrow(), body)
        };
        same.then_some((method, hash))
    }

    /// The function for a copy of that text, and the `Hash` that goes with it.
    pub fn key_text(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.ty(t, span)?;
        let name = format!("{shown}.key_text");
        let Some((def, hash)) = self.text_key(t) else { return no(span, "a key without a text") };
        self.translated.insert(hash);
        if self.fns.iter().any(|f| f.name == name) {
            return Ok(name);
        }
        let (thir, body) = thir_of(self, def)?;
        let mut cx = Cx::new(self, thir, ty::List::empty());
        let key = cx.fresh("key");
        let Some(thir::PatKind::Binding { var, .. }) =
            cx.thir.clone().params.iter().next().and_then(|p| p.pat.as_ref().map(|p| p.kind.clone()))
        else {
            return no(span, "the text of a key");
        };
        cx.vars.insert(var.0, Var::Text(key.clone()));
        let (mut lines, text) = cx.buffer(|cx| {
            let text = cx.val(body)?;
            Ok(cx.temp("text", "view str", &text))
        })?;
        lines.push(format!("{text}.to_owned()"));
        let (calls, needs) = (std::mem::take(&mut cx.calls), std::mem::take(&mut cx.needs));
        self.fns.push(FnOut {
            name: name.clone(),
            head: format!(
                "impl std.Hash for {shown} {{\nfn hash(key: Self) -> u64 {{ {name}(key).hash() }}\n}}\n\n@overflow(wrap)\npub fn {name}({key}: {shown})"
            ),
            result: " -> str".into(),
            body: braces(&lines),
            calls,
            needs,
        });
        Ok(name)
    }

    /// Whether Blood orders the values that a tree or heap keeps for `t` as Rust does.
    pub fn has_order(&self, t: Ty<'tcx>) -> bool {
        match t.kind() {
            ty::Ref(_, t, ty::Mutability::Not) | ty::Slice(t) => self.has_order(*t),
            ty::Bool | ty::Char | ty::Str => true,
            ty::Int(_) | ty::Uint(_) => true,
            ty::Tuple(ts) => (2..=4).contains(&ts.len()) && ts.iter().all(|t| self.has_order(t)),
            ty::Adt(_, args) if ["Vec", "Box"].iter().any(|n| self.adt_is(t, n)) => {
                let item = args.type_at(0);
                (self.adt_is(t, "Vec") || item.is_slice() || item.is_str()) && self.has_order(item)
            }
            ty::Adt(_, args) if self.adt_is(t, "Reverse") => self.has_order(args.type_at(0)),
            ty::Adt(..) if self.adt_is(t, "String") || self.named(t).is_some() || self.is_time(t) => true,
            ty::Adt(def, _) if def.did().is_local() => self.derived_eq(t) && self.derived_ord(t),
            _ => false,
        }
    }

    /// Whether Blood finds a key of this type as Rust does. Its own types get `Hash`.
    fn has_hash(&mut self, t: Ty<'tcx>, span: Span) -> R<bool> {
        Ok(match t.kind() {
            ty::Ref(_, of, ty::Mutability::Not) => {
                let of = &self.bytes_type(*of);
                let plain = of.is_str() || of.is_slice() || of.is_ref() || self.by_value(*of);
                plain && self.has_hash(*of, span)?
            }
            ty::Slice(t) => self.has_hash(*t, span)?,
            // Blood's arrays have no `Hash`.
            ty::Array(..) => false,
            ty::Bool | ty::Char | ty::Str => true,
            ty::Int(_) | ty::Uint(_) => true,
            ty::Tuple(ts) => {
                let mut good = (2..=4).contains(&ts.len());
                for t in ts.iter() {
                    good &= self.has_hash(t, span)?;
                }
                good
            }
            ty::Adt(_, args) if ["Vec", "Box"].iter().any(|n| self.adt_is(t, n)) => {
                let item = args.type_at(0);
                (self.adt_is(t, "Vec") || item.is_slice() || item.is_str()) && self.has_hash(item, span)?
            }
            ty::Adt(_, args) if self.adt_is(t, "Option") => {
                !args.type_at(0).is_ref() && self.has_hash(args.type_at(0), span)?
            }
            ty::Adt(_, args) if self.adt_is(t, "NonZero") => self.has_hash(args.type_at(0), span)?,
            ty::Adt(..) if self.adt_is(t, "String") || self.adt_is(t, "Discriminant") => true,
            ty::Adt(..) if self.cow_of(t).is_some_and(|t| t.is_str()) => true,
            ty::Adt(..) if matches!(self.named(t), Some(Named::PathBuf | Named::OsString | Named::BString)) => true,
            ty::Adt(def, _) if def.did().is_local() => {
                let name = self.ty(t, span)?;
                if self.text_key(t).is_some() {
                    self.key_text(t, span)?;
                    return Ok(true);
                }
                if self.hashed.contains(&name) {
                    return Ok(true);
                }
                // One that holds itself has it if its other parts do.
                if !self.hashing.insert(name.clone()) {
                    return Ok(true);
                }
                let found = self.parts_have_hash(t, &name, span);
                self.hashing.remove(&name);
                found?
            }
            _ => false,
        })
    }

    fn parts_have_hash(&mut self, t: Ty<'tcx>, name: &str, span: Span) -> R<bool> {
        let ty::Adt(def, args) = t.kind() else { return Ok(false) };
        if self.table_keys.contains_key(name) || self.hash_by_hand(t, name, span)? {
            return Ok(true);
        }
        if !self.derived_eq(t) {
            return Ok(false);
        }
        for f in def.all_fields() {
            let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
            // A derived `Hash` goes through an array itself.
            let field = if let ty::Array(item, _) = *field.kind() { item } else { field };
            if !self.has_hash(field, span)? {
                return Ok(false);
            }
        }
        self.hashed.insert(name.to_owned());
        Ok(true)
    }

    /// Write `Eq` and `Hash` for a struct in which Blood can't derive them, because of a `&str`
    /// or an array. Rust's own `Hash` doesn't matter: equal keys hash alike with each.
    fn hash_by_hand(&mut self, t: Ty<'tcx>, name: &str, span: Span) -> R<bool> {
        let ty::Adt(def, args) = t.kind() else { return Ok(false) };
        if !def.is_struct() || !self.same_parts(t) {
            return Ok(false);
        }
        let (mut hashes, mut equal, mut plain) = (Vec::new(), Vec::new(), true);
        for f in &def.non_enum_variant().fields {
            let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
            let at = format!("a.{}", field_name(f));
            let hash = self.part_hash(field, &at);
            plain &= hash.is_none();
            hashes.push(match hash {
                Some(hash) => hash,
                None if self.has_hash(field, span)? => at.clone(),
                None => return Ok(false),
            });
            equal.push(format!("{at} == b.{}", field_name(f)));
        }
        if plain {
            return Ok(false);
        }
        let eq = if self.derived_eq(t) {
            String::new()
        } else {
            format!(
                "impl std.Eq for {name} {{\nfn eq(a: {name}, b: {name}) -> bool {{ {} }}\n}}\n\n",
                equal.join(" && ")
            )
        };
        self.write_hash(name, &eq, hashes);
        self.table_keys.insert(name.to_owned(), name.to_owned());
        Ok(true)
    }

    fn write_hash(&mut self, name: &str, eq: &str, mut parts: Vec<String>) {
        // Blood hashes tuples of up to four.
        while parts.len() > 4 {
            let rest = parts.split_off(parts.len() - 4);
            parts.push(format!("({})", rest.join(", ")));
        }
        let of = if parts.len() == 1 { parts.remove(0) } else { format!("({})", parts.join(", ")) };
        let text =
            format!("{eq}impl std.Hash for {name} {{\nfn hash(a: {name}) -> u64 {{ std.Hash.hash({of}) }}\n}}\n");
        self.type_text.get_mut(name).unwrap().push_str(&format!("\n{text}"));
    }

    /// What to hash for a part that has no `Hash`, or is a text that is lent.
    fn part_hash(&self, t: Ty<'tcx>, at: &str) -> Option<String> {
        match t.kind() {
            ty::Array(of, _)
                if matches!(of.kind(), ty::Uint(_) | ty::Int(_))
                    && !matches!(of.kind(), ty::Uint(ty::UintTy::U128) | ty::Int(ty::IntTy::I128)) =>
            {
                Some(format!("{at}[..]"))
            }
            ty::Ref(_, of, ty::Mutability::Not) if of.is_str() => Some(at.to_owned()),
            _ => None,
        }
    }

    /// The struct that stands for a key of arrays or of many parts in a hash table, since only a
    /// type of the package can be given a `Hash`. Going over such keys is refused.
    pub fn table_key(&mut self, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let hashes: Vec<_> = match t.kind() {
            ty::Array(..) => self.part_hash(t, "a.key").into_iter().collect(),
            ty::Tuple(ts) if ts.iter().any(|t| t.is_array()) => {
                ts.iter().enumerate().filter_map(|(i, t)| self.part_hash(t, &format!("a.key.{i}"))).collect()
            }
            // Blood has `Eq` and `Hash` for tuples of up to four.
            ty::Tuple(ts) if ts.len() > 4 && self.is_copy(t) => {
                let mut hashes = Vec::new();
                for (i, t) in ts.iter().enumerate() {
                    let at = format!("a.key.{i}");
                    match self.part_hash(t, &at) {
                        Some(hash) if t.peel_refs().is_str() => hashes.push(hash),
                        None if self.has_hash(t, span)? => hashes.push(at),
                        _ => return Ok(None),
                    }
                }
                hashes
            }
            _ => return Ok(None),
        };
        if hashes.len() != if let ty::Tuple(ts) = t.kind() { ts.len() } else { 1 } {
            return Ok(None);
        }
        let shown = self.ty(t, span)?;
        let of = format!("key {shown}");
        if let Some(name) = self.table_keys.get(&of) {
            return Ok(Some(name.clone()));
        }
        let short = self.short(t);
        let name = self.unique(format!("Key_{short}"));
        self.table_keys.insert(of, name.clone());
        let (mut derived, mut eq) = ("Copy, Eq", String::new());
        if let ty::Tuple(ts) = t.kind()
            && ts.len() > 4
        {
            let parts: Vec<_> = (0..ts.len()).map(|i| format!("a.key.{i} == b.key.{i}")).collect();
            derived = "Copy";
            eq = format!(
                "impl std.Eq for {name} {{\nfn eq(a: {name}, b: {name}) -> bool {{ {} }}\n}}\n\n",
                parts.join(" && ")
            );
        }
        self.type_text.insert(name.clone(), format!("@derive({derived})\npub struct {name} {{\nkey: {shown}\n}}\n"));
        self.write_hash(&name, &eq, hashes);
        Ok(Some(name))
    }

    /// The type that a tree has for its keys or values of type `t`.
    pub fn kept(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        if !self.refers(t) {
            return self.ty(t, span);
        }
        match t.kind() {
            ty::Ref(_, of, ty::Mutability::Not) => match of.kind() {
                ty::Str => Ok("str".into()),
                ty::Slice(item) if !self.refers(*item) => Ok(format!("Vec<{}>", self.ty(*item, span)?)),
                ty::Adt(..) if self.named(*of) == Some(Named::Path) => Ok("rs.PathBuf".into()),
                ty::Adt(..) if self.named(*of).is_some_and(Named::is_bytes) => Ok("Vec<u8>".into()),
                ty::Dynamic(..) | ty::Slice(_) => no(span, format!("a tree that holds `{t}`")),
                _ => self.kept(*of, span),
            },
            ty::Tuple(ts) => {
                let ts = ts.iter().map(|t| self.kept(t, span)).collect::<R<Vec<_>>>()?;
                Ok(format!("({})", ts.join(", ")))
            }
            _ if self.has_twin(t) => self.twin(t, span),
            _ => no(span, format!("a tree that holds `{t}`")),
        }
    }
}

fn is_mut(t: Ty<'_>) -> bool {
    t.ref_mutability() == Some(ty::Mutability::Mut)
}

/// What to iterate over.
#[derive(Clone, Copy, PartialEq)]
enum Part {
    Entries,
    Keys,
    Values,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// What a tree keeps for the value `x`.
    fn own(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if !self.tr.refers(t) {
            return Ok(unsuffixed(&self.passed(x, t)));
        }
        if let ty::Tuple(ts) = t.peel_refs().kind() {
            let x = self.hold(x, t, "entry", span)?;
            let parts = split_tuple(&x).unwrap_or_else(|| (0..ts.len()).map(|i| format!("{}.{i}", atom(&x))).collect());
            let parts = parts.iter().zip(ts.iter()).map(|(x, t)| self.own(x, t, span)).collect::<R<Vec<_>>>()?;
            return Ok(format!("({})", parts.join(", ")));
        }
        let of = t.peel_refs();
        if is_literal(x) && x.starts_with('"') {
            return Ok(x.to_owned());
        }
        Ok(match of.kind() {
            ty::Str => format!("rs.own_text({x})"),
            ty::Adt(..) if self.tr.adt_is(of, "String") => format!("rs.own_text({x})"),
            ty::Slice(_) => format!("std.slice.to_vec({x})"),
            ty::Adt(..) if self.tr.named(of) == Some(Named::Path) => format!("rs.PathBuf.new({x})"),
            ty::Adt(..) if self.tr.named(of).is_some_and(Named::is_bytes) => format!("std.slice.to_vec({x})"),
            _ if self.tr.has_twin(of) => {
                self.tr.twin(of, span)?;
                self.twin_call(x, of, "keep")
            }
            _ => {
                let shown = self.tr.ty(t, span)?;
                if !shown.starts_with("view ") {
                    return Ok(unsuffixed(&self.clone_text(x, of, span)?));
                }
                let name = if self.is_view(x) { x.to_owned() } else { self.temp("part", &shown, x) };
                format!("{name}.to_owned()")
            }
        })
    }

    /// The Rust value of type `t` in the place `x` of a tree.
    pub fn lent(&mut self, x: &str, t: Ty<'tcx>) -> String {
        if !self.tr.refers(t) {
            return x.to_owned();
        }
        if let ty::Tuple(ts) = t.kind() {
            let parts: Vec<_> = ts.iter().enumerate().map(|(i, t)| self.lent(&format!("{x}.{i}"), t)).collect();
            return format!("({})", parts.join(", "));
        }
        let of = t.peel_refs();
        match of.kind() {
            ty::Slice(_) => format!("{x}[..]"),
            ty::Adt(..) if self.tr.named(of) == Some(Named::Path) => format!("rs.PathBuf.view({x})"),
            ty::Adt(..) if self.tr.named(of).is_some_and(Named::is_bytes) => format!("{x}[..]"),
            _ if self.tr.has_twin(of) => self.twin_call(x, of, "lend"),
            _ => x.to_owned(),
        }
    }

    /// A list with what a list from a tree lends. A view of an item needs a place.
    fn lend_all(&mut self, vec: &str, item: Ty<'tcx>, span: Span) -> R<String> {
        let own = self.tr.ty(item, span)?;
        let lent = self.temp("lent", &format!("Vec<{own}>"), "[]");
        let i = self.fresh("i");
        let text = self.lent(&format!("{vec}[{i}]"), item);
        self.push(format!("for {i} in 0..{vec}.len() {{ {lent}.push({text}) }}"));
        Ok(lent)
    }

    fn twin_call(&mut self, x: &str, t: Ty<'tcx>, use_: &str) -> String {
        let name = self.tr.twin_function(t, use_).unwrap();
        self.calls.insert(name.clone());
        format!("{name}({x})")
    }

    /// An item of a tree that holds references, as Rust has it.
    pub fn lend_item(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if let ty::Tuple(ts) = t.kind() {
            let parts = ts
                .iter()
                .enumerate()
                .map(|(i, t)| self.lend_item(&format!("{x}.{i}"), t, span))
                .collect::<R<Vec<_>>>()?;
            return Ok(format!("({})", parts.join(", ")));
        }
        let of = if t.is_ref() { t.builtin_deref(true).unwrap() } else { t };
        if !self.tr.refers(of) && !(t.is_ref() && of.is_str()) {
            return Ok(x.to_owned());
        }
        let shown = self.tr.ty(t, span)?;
        if shown.starts_with("view (") {
            return no(span, format!("`{t}` from a tree"));
        }
        let text = self.lent(x, if t.is_ref() && self.tr.refers(of) { of } else { t });
        let name = self.temp("part", &shown, &text);
        self.items.insert(name.clone());
        Ok(name)
    }

    /// The only field of a struct whose `Borrow` lends all of that, as in `struct Name(Vec<u8>)`.
    fn lent_whole(&mut self, key: Ty<'tcx>, given: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = key.kind() else { return None };
        if !def.is_struct() || !def.did().is_local() || def.all_fields().count() != 1 || !self.tr.same_parts(key) {
            return None;
        }
        let tcx = self.tr.tcx;
        let found = self.tr.trait_impl(key, tcx.get_diagnostic_item(rustc_span::sym::Borrow), Some(given))?;
        let lend = tcx.associated_items(found).in_definition_order().find(|i| i.is_fn())?.def_id;
        let (thir, mut e) = crate::exprs::thir_of(self.tr, lend.as_local()?).ok()?;
        loop {
            e = match &thir[e].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::Block { block } if thir[*block].stmts.is_empty() => thir[*block].expr?,
                ExprKind::Call { ty, args, .. } if matches!(ty.kind(), ty::FnDef(def, _) if self.std_name(*def) == "Deref::deref") => {
                    args[0]
                }
                ExprKind::Field { .. } => break,
                _ => return None,
            }
        }
        let field = def.all_fields().next()?;
        Some(tcx.normalize_erasing_regions(self.tr.env(), field.ty(tcx, args)))
    }

    /// A key to look for in a collection of `key`s.
    pub fn sought_key(&mut self, x: String, given: Ty<'tcx>, key: Ty<'tcx>, tree: bool, span: Span) -> R<String> {
        if !tree && let Some(name) = self.tr.table_key(key, span)? {
            if given.peel_refs() != key {
                return no(span, format!("finding a `{key}` by a `{given}`"));
            }
            return Ok(format!("{name} {{ key: {} }}", x.trim_start_matches("move ")));
        }
        if tree && self.tr.is_array_key(key) {
            if given.peel_refs() != key {
                return no(span, format!("finding a `{key}` by a `{given}`"));
            }
            return Ok(self.own_array(x.trim_start_matches("move "), key, span)?.unwrap());
        }
        let (given, key) = (given.peel_refs(), key.peel_refs());
        if given != key
            && let Some(part) = self.lent_whole(key, given)
        {
            let part = self.sought_key(x, given, part, tree, span)?;
            return self.tr.construct(key, rustc_abi::FIRST_VARIANT, vec![(0, part)], span);
        }
        let text = |t: Ty<'tcx>, cx: &Self| t.is_str() || cx.tr.adt_is(t, "String");
        let x = x.trim_start_matches("move ").to_owned();
        if text(given, self) && (text(key, self) || self.tr.adt_is(key, "Box") && generic_first(key).is_str()) {
            return Ok(x);
        }
        if text(given, self) && self.tr.cow_of(key).is_some_and(|t| t.is_str()) {
            return Ok(format!("rs.CowStr.Borrowed({x})"));
        }
        let list = |t: Ty<'tcx>, cx: &Self| match t.kind() {
            ty::Slice(item) => Some(*item),
            ty::Adt(_, args) if cx.tr.adt_is(t, "Vec") => Some(args.type_at(0)),
            ty::Adt(_, args) if cx.tr.adt_is(t, "Box") => args.type_at(0).builtin_index(),
            _ => None,
        };
        if let (Some(a), Some(b)) = (list(given, self), list(key, self))
            && self.tr.ty(a, span)? == self.tr.ty(b, span)?
            && !self.tr.refers(a)
        {
            // A tree keeps a slice as a vector.
            let vector = !key.is_slice() || tree;
            return Ok(if given.is_slice() && vector { format!("std.slice.to_vec({x})") } else { x });
        }
        match (self.tr.named(given), self.tr.named(key)) {
            (Some(Named::Path), Some(Named::Path | Named::PathBuf)) => return Ok(format!("rs.PathBuf.new({x})")),
            (Some(Named::PathBuf), Some(Named::PathBuf | Named::Path)) => return Ok(x),
            (Some(Named::OsStr), Some(Named::OsStr | Named::OsString)) => return Ok(format!("std.slice.to_vec({x})")),
            (Some(Named::OsString), Some(Named::OsString | Named::OsStr)) => return Ok(x),
            (None, None) => {}
            (Some(Named::BStr | Named::BString) | None, Some(Named::BStr | Named::BString)) => {
                let bytes = self.name_bytes(&x, given, span)?;
                return Ok(format!("std.slice.to_vec({bytes})"));
            }
            _ => return no(span, format!("finding a `{key}` by a `{given}`")),
        }
        let same = if tree {
            self.tr.kept(given, span)? == self.tr.kept(key, span)?
        } else {
            self.tr.ty(given, span)? == self.tr.ty(key, span)?
        };
        if !same {
            return no(span, format!("finding a `{key}` by a `{given}`"));
        }
        if tree && self.tr.refers(given) { self.own(&x, given, span) } else { Ok(x) }
    }

    /// A value for a hash table, which may be a view.
    fn table_item(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if t.is_ref() && (t.peel_refs().is_str() && !self.is_path(x) || t.peel_refs().is_slice()) {
            // Only a variable can be given away.
            let shown = self.tr.ty(t, span)?;
            let name = self.temp("part", &shown, x);
            return Ok(if shown == "view str" { format!("{name}.clone()") } else { name });
        }
        if let (Some(parts), ty::Tuple(ts)) = (split_tuple(x), t.kind())
            && self.tr.holds_view(t)
            && parts.len() == ts.len()
        {
            let parts = parts.iter().zip(ts.iter()).map(|(x, t)| self.table_item(x, t, span)).collect::<R<Vec<_>>>()?;
            return Ok(format!("({})", parts.join(", ")));
        }
        let whole = |of: Ty<'tcx>| self.tr.is_record(of) || self.tr.adt_is(of, "String");
        if t.is_ref() && whole(t.peel_refs()) && self.is_path(x) {
            // The table has a value of its own.
            return Ok(format!("{x}.clone()"));
        }
        Ok(unsuffixed(&self.passed(x, t)))
    }

    /// A key or value to keep in a collection.
    pub fn to_keep(&mut self, tree: bool, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if tree { self.own(x, t, span) } else { self.table_item(x, t, span) }
    }

    /// The same for a key.
    pub fn key_to_keep(&mut self, tree: bool, x: &str, given: Ty<'tcx>, key: Ty<'tcx>, span: Span) -> R<String> {
        if !tree && self.tr.table_key(key, span)?.is_some() {
            return self.sought_key(x.to_owned(), given, key, tree, span);
        }
        match if tree { self.own_array(x, given, span)? } else { None } {
            Some(text) => Ok(text),
            None => self.to_keep(tree, x, given, span),
        }
    }

    pub fn empty_collection(&self, t: Ty<'tcx>) -> Option<&'static str> {
        Some(match self.tr.collection(t)? {
            "BTreeMap" => "std.BTreeMap.new()",
            "BTreeSet" => "std.BTreeSet.new()",
            "HashMap" => "std.Map.new()",
            "HashSet" if self.tr.text_key(generic_first(t)).is_some() => "std.Map.new()",
            "HashSet" => "std.Set.new()",
            _ => "std.BinaryHeap.new()",
        })
    }

    /// Add an item of an iterator to a collection.
    pub fn put_collection(&mut self, t: Ty<'tcx>, place: &str, x: &str, item: Ty<'tcx>, span: Span) -> R<bool> {
        let (Some(name), ty::Adt(_, args)) = (self.tr.collection(t), t.kind()) else { return Ok(false) };
        let tree = self.tr.is_tree(t);
        let key = args.type_at(0);
        // `collect` keeps the last of two paths that are equal but not the same, and `insert` the first.
        let last = tree && self.gathered.contains(place) && key.walk().any(|a| self.is_name(a));
        if name.ends_with("Map") {
            let ty::Tuple(ts) = item.kind() else { return no(span, "collecting into a map") };
            let x = self.hold(x, item, "entry", span)?;
            let parts = split_tuple(&x).unwrap_or_else(|| vec![format!("{x}.0"), format!("{x}.1")]);
            // `extend` also takes pairs of references to `Copy` values.
            let side = |given: Ty<'tcx>, wanted: Ty<'tcx>| if wanted.is_ref() { given } else { given.peel_refs() };
            let mut k = self.key_to_keep(tree, &parts[0], side(ts[0], key), key, span)?;
            let v = self.to_keep(tree, &parts[1], side(ts[1], args.type_at(1)), span)?;
            if last {
                let shown = self.tr.kept(key, span)?;
                k = self.temp("key", &shown, &k);
                self.push(format!("let _ = std.BTreeMap.remove(mut {place}, {k})"));
                k = format!("move {k}");
            }
            self.push(format!("std.{}.insert(mut {place}, {k}, {v})", if tree { "BTreeMap" } else { "Map" }));
            return Ok(true);
        }
        let given = if key.is_ref() { item } else { item.peel_refs() };
        let mut k = self.key_to_keep(tree, x, given, key, span)?;
        if last {
            let shown = self.tr.kept(key, span)?;
            k = self.temp("key", &shown, &k);
            self.push(format!("let _ = std.BTreeSet.remove(mut {place}, {k})"));
            k = format!("move {k}");
        }
        self.push(match name {
            "BinaryHeap" => format!("std.BinaryHeap.push(mut {place}, {k})"),
            "BTreeSet" => format!("let _ = std.BTreeSet.insert(mut {place}, {k})"),
            "HashSet" if self.tr.text_key(key).is_some() => format!("std.Map.insert(mut {place}, {k}, ())"),
            _ => format!("let _ = std.Set.insert(mut {place}, {k})"),
        });
        Ok(true)
    }

    pub fn is_name(&self, a: ty::GenericArg<'tcx>) -> bool {
        a.as_type().is_some_and(|t| self.tr.named(t).is_some())
    }

    /// A collection from an array of its items, or a heap from a vector.
    pub fn collection_from(&mut self, x: &str, from: Ty<'tcx>, to: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if self.tr.collection(to) == Some("BinaryHeap") && self.tr.adt_is(from, "Vec") {
            self.tr.ty(to, span)?;
            return Ok(Some(format!("std.BinaryHeap.from_vec({x})")));
        }
        let (Some(empty), ty::Array(item, _)) = (self.empty_collection(to), from.kind()) else { return Ok(None) };
        let item = *item;
        let shown = self.tr.ty(to, span)?;
        let list = self.tr.ty(item, span)?;
        let given = self.temp("items", &format!("Vec<{list}>"), x);
        let made = self.temp("made", &shown, empty);
        self.gathered.insert(made.clone());
        let src = if self.tr.is_copy(item) {
            Src::Slice { base: given, lo: String::new(), hi: String::new(), back: false }
        } else {
            Src::Owned { vec: given }
        };
        let pipe = Pipe { src, stages: Vec::new(), item, from: item, live: false };
        self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| cx.put(to, &made, &x, item, span))?;
        Ok(Some(format!("move {made}")))
    }

    /// The items of a tree in a list of their own.
    fn tree_pipe(&mut self, tree: &str, t: Ty<'tcx>, part: Part, span: Span) -> R<Pipe<'tcx>> {
        let ty::Adt(_, args) = t.peel_refs().kind() else { unreachable!() };
        let map = self.tr.adt_is(t.peel_refs(), "BTreeMap");
        let item = match part {
            Part::Entries if map => Ty::new_tup(self.tr.tcx, &[args.type_at(0), args.type_at(1)]),
            Part::Values => args.type_at(1),
            _ => args.type_at(0),
        };
        let (hint, call) = match part {
            Part::Entries if map => ("entries", "std.BTreeMap.entries_cloned"),
            Part::Entries => ("items", "std.BTreeSet.to_vec_cloned"),
            Part::Keys => ("keys", "std.BTreeMap.keys_cloned"),
            Part::Values => ("values", "rs.tree_values"),
        };
        let name = if part == Part::Entries && !map { "items" } else { hint };
        if part != Part::Values
            && let Some(list) = self.listed_arrays(tree, args.type_at(0), name, span)?
        {
            return self.tree_items(hint, &list, item, map && part == Part::Entries, t.is_ref(), span);
        }
        self.tree_items(hint, &format!("{call}({tree})"), item, map && part == Part::Entries, t.is_ref(), span)
    }

    /// An iterator over a list of what a tree kept. `pair` if an item is a key with its value.
    fn tree_items(
        &mut self,
        hint: &str,
        list: &str,
        item: Ty<'tcx>,
        pair: bool,
        by_ref: bool,
        span: Span,
    ) -> R<Pipe<'tcx>> {
        let tcx = self.tr.tcx;
        let shown = self.tr.kept(item, span)?;
        let vec = self.temp(hint, &format!("Vec<{shown}>"), list);
        let of = |t| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
        let given = match item.kind() {
            _ if !by_ref => item,
            ty::Tuple(ts) if pair => Ty::new_tup(tcx, &[of(ts[0]), of(ts[1])]),
            _ => of(item),
        };
        let twins = self.tr.holds_twin(item);
        let vec = if twins && by_ref { self.lend_all(&vec, item, span)? } else { vec };
        let views = self.tr.refers(item);
        if !by_ref && !self.tr.is_copy(item) {
            if views {
                return no(span, format!("taking `{item}` out of a tree"));
            }
            return Ok(Pipe { src: Src::Owned { vec }, stages: Vec::new(), item, from: item, live: false });
        }
        let stages = if views && !twins { vec![Stage::Lent] } else { Vec::new() };
        let src = Src::Slice { base: vec, lo: String::new(), hi: String::new(), back: false };
        Ok(Pipe { src, stages, item: given, from: given, live: false })
    }

    /// `IntoIterator::into_iter` of a tree.
    pub fn collection_items(&mut self, e: ExprId, t: Ty<'tcx>, span: Span) -> R<Option<Pipe<'tcx>>> {
        if let (Some(kind @ ("HashMap" | "HashSet")), ty::Adt(_, args), true) =
            (self.tr.collection(t.peel_refs()), t.peel_refs().kind(), t.is_ref() && !is_mut(t))
        {
            let tcx = self.tr.tcx;
            let of = |t| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
            let key = of(args.type_at(0));
            let item = if kind == "HashSet" { key } else { Ty::new_tup(tcx, &[key, of(args.type_at(1))]) };
            return self.table_pipe(e, "iter", item, span).map(Some);
        }
        if let Some(pipe) = self.hash_items(e, "all", span)? {
            return Ok(Some(pipe));
        }
        if self.tr.table_item_type(t.peel_refs()).is_some() {
            let tcx = self.tr.tcx;
            let item = self.tr.table_item_type(t.peel_refs()).unwrap();
            return self.table_items(e, Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, item), span);
        }
        if !self.tr.is_tree(t.peel_refs()) || is_mut(t) {
            return Ok(None);
        }
        let place = self.steady(e)?;
        self.tree_pipe(&place, t, Part::Entries, span).map(Some)
    }

    /// Iterators over collections, by the name of the function that makes them.
    pub fn collection_pipe(
        &mut self,
        name: &str,
        args: &[ExprId],
        item: Ty<'tcx>,
        span: Span,
    ) -> R<Option<Pipe<'tcx>>> {
        let Some(&first) = args.first() else { return Ok(None) };
        let t = self.et(first);
        let part = match name {
            "HashTable::iter" => return self.table_items(first, item, span),
            "HashMap::iter_mut" => return self.hash_items(first, "all", span),
            "HashMap::values_mut" | "HashMap::into_values" => return self.hash_items(first, "values", span),
            "HashMap::into_keys" => return self.hash_items(first, "keys", span),
            "HashMap::iter" | "HashMap::keys" | "HashMap::values" | "HashSet::iter" => {
                let part = name.split_once("::").unwrap().1;
                return self.table_pipe(first, part, item, span).map(Some);
            }
            "BTreeMap::iter" | "BTreeSet::iter" => Part::Entries,
            "BTreeMap::keys" | "BTreeMap::into_keys" => Part::Keys,
            "BTreeMap::values" | "BTreeMap::into_values" => Part::Values,
            "BTreeMap::range" | "BTreeSet::range" => return self.range_pipe(args, None, span).map(Some),
            "Iterator::take" => {
                // Rust looks no further than it is asked to.
                let Some(range) = self.range_call(first) else { return Ok(None) };
                return self.range_pipe(&range, Some(args[1]), span).map(Some);
            }
            "BTreeSet::difference" | "BTreeSet::intersection" => {
                self.no_array_key(t, name, span)?;
                let sets = self.operands(args, |cx, _, e| cx.steady(e))?;
                let of = generic_first(t.peel_refs());
                if self.tr.ty(t, span)? != self.tr.ty(self.et(args[1]), span)? {
                    return no(span, format!("`{name}` of sets of different types"));
                }
                let kind = name.strip_prefix("BTreeSet::").unwrap();
                let list = format!("rs.tree_{kind}({}, {})", sets[0], sets[1]);
                return self.tree_items("items", &list, of, false, true, span).map(Some);
            }
            "Clone::clone" if self.tr.is_iterator(t.peel_refs()) => {
                let mut pipe = self.pipeline(first)?;
                if let Src::Local { call } = &pipe.src
                    && let Some(kept) = call.strip_prefix("rs.IntoIter.next(mut ")
                    && self.tr.is_copy(pipe.from)
                {
                    let shown = self.tr.ty(pipe.from, span)?;
                    let list = format!("rs.IntoIter.left({kept}");
                    let vec = self.temp("left", &format!("Vec<{shown}>"), &list);
                    pipe.src = Src::Owned { vec };
                    pipe.live = false;
                }
                return self.clone_pipe(pipe, span).map(Some);
            }
            "slice::chunks_mut" | "slice::chunks_exact_mut" => {
                let place = self.mut_place(first)?;
                let base = self.settled_place(&place)?;
                let size = self.val(args[1])?;
                let size = if is_literal(&size) { unsuffixed(&size) } else { self.temp("size", "u64", &size) };
                if size == "0" || !is_literal(&size) {
                    self.push(format!("if {size} == 0 {{ rs.panic<()>(\"chunk size must be non-zero\") }}"));
                }
                let exact = name == "slice::chunks_exact_mut";
                let src = Src::Pieces { base, size, windows: false, exact, back: false, at: String::new() };
                return Ok(Some(Pipe { src, stages: Vec::new(), item, from: item, live: false }));
            }
            _ => return Ok(None),
        };
        let place = self.steady(first)?;
        self.tree_pipe(&place, t, part, span).map(Some)
    }

    /// The arguments of a call to `range`.
    fn range_call(&self, e: ExprId) -> Option<Vec<ExprId>> {
        self.lookup_call(e).filter(|(name, _)| name == "BTreeMap::range" || name == "BTreeSet::range").map(|c| c.1)
    }

    /// A call for the items of a tree in a range, and their type.
    fn range_text(&mut self, args: &[ExprId], rest: &str, span: Span) -> R<String> {
        let t = self.et(args[0]).peel_refs();
        let map = self.tr.adt_is(t, "BTreeMap");
        let key = generic_first(t);
        self.no_array_key(t, "a range", span)?;
        let tree = self.steady(args[0])?;
        let ends = self.range_bounds(args[1], key, span)?;
        let kind = if map { "tree" } else { "set" };
        Ok(format!("rs.{kind}_range{rest}({tree}, {}, {}", ends.0, ends.1))
    }

    fn range_pipe(&mut self, args: &[ExprId], most: Option<ExprId>, span: Span) -> R<Pipe<'tcx>> {
        let t = self.et(args[0]).peel_refs();
        let map = self.tr.adt_is(t, "BTreeMap");
        let ty::Adt(_, of) = t.kind() else { unreachable!() };
        let item = if map { Ty::new_tup(self.tr.tcx, &[of.type_at(0), of.type_at(1)]) } else { of.type_at(0) };
        let call = self.range_text(args, "", span)?;
        let most = match most {
            Some(e) if self.effects(e) => {
                // The bounds were given first.
                return no(span, "a limit with effects on a range of a tree");
            }
            Some(e) => unsuffixed(&self.val(e)?),
            None => "std.u64.MAX".into(),
        };
        self.tree_items("found", &format!("{call}, {most})"), item, map, true, span)
    }

    /// Both ends of a range of keys as Blood's `Bound`.
    fn range_bounds(&mut self, e: ExprId, key: Ty<'tcx>, span: Span) -> R<(String, String)> {
        let t = self.et(e);
        let inner = self.peel(e);
        let thir = self.thir.clone();
        let (ids, kinds): (Vec<ExprId>, Vec<&str>) = match &thir[inner].kind {
            ExprKind::Tuple { fields } => {
                let mut ids = Vec::new();
                let mut kinds = Vec::new();
                for &field in fields.iter() {
                    let ExprKind::Adt(adt) = &thir[self.peel(field)].kind else {
                        return no(span, "a `Bound` in a variable");
                    };
                    ids.extend(adt.fields.iter().map(|f| f.expr));
                    kinds.push(match adt.adt_def.variant(adt.variant_index).name.as_str() {
                        "Included" => "Included",
                        "Excluded" => "Excluded",
                        _ => "Unbounded",
                    });
                }
                (ids, kinds)
            }
            ExprKind::Adt(adt) => {
                let kinds = match self.tr.tcx.item_name(adt.adt_def.did()).as_str() {
                    "Range" => vec!["Included", "Excluded"],
                    "RangeFrom" => vec!["Included", "Unbounded"],
                    "RangeTo" => vec!["Unbounded", "Excluded"],
                    "RangeToInclusive" => vec!["Unbounded", "Included"],
                    "RangeFull" => vec!["Unbounded", "Unbounded"],
                    _ => return no(span, format!("a range of a tree by `{t}`")),
                };
                (adt.fields.iter().map(|f| f.expr).collect(), kinds)
            }
            ExprKind::Call { args, .. } if self.tr.adt_is(t, "RangeInclusive") && args.len() == 2 => {
                (args.to_vec(), vec!["Included", "Included"])
            }
            _ => return no(span, format!("a range of a tree by `{t}` here")),
        };
        let mut texts = self.operands(&ids, |cx, _, e| cx.val(e))?;
        for (x, &e) in texts.iter_mut().zip(&ids) {
            let given = self.et(e);
            *x = self.own(x, given, span)?;
            if self.tr.kept(given, span)? != self.tr.kept(key, span)? {
                return no(span, format!("a range of `{key}` by `{given}`"));
            }
        }
        let mut texts = texts.into_iter();
        let mut ends = kinds.into_iter().map(|kind| match kind {
            "Unbounded" => ".Unbounded".to_owned(),
            _ => format!(".{kind}({})", texts.next().unwrap()),
        });
        Ok((ends.next().unwrap(), ends.next().unwrap()))
    }

    /// An `Option` with what a lookup in a tree finds, from a list of at most one item.
    fn first_found(&mut self, list: &str, item: Ty<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let (kept, shown) = (self.tr.kept(item, span)?, self.tr.ty(t, span)?);
        if shown == format!("Option<{kept}>") {
            return Ok(self.temp("found", &shown, list));
        }
        let vec = self.temp("found", &format!("Vec<{kept}>"), &format!("rs.option_list({list})"));
        let vec = if self.tr.holds_twin(item) { self.lend_all(&vec, item, span)? } else { vec };
        let value = if self.tr.holds_twin(item) { format!("{vec}[0]") } else { self.lent(&format!("{vec}[0]"), item) };
        let value = if value.ends_with("[0]") && self.tr.ty(generic_first(t), span)?.starts_with('(') {
            // A pair of references is made of its halves.
            format!("({value}.0, {value}.1)")
        } else {
            value
        };
        Ok(self.temp("first", &shown, &format!("if {vec}.len() > 0 {{ .Some({value}) }} else {{ .None }}")))
    }

    /// `get` as an `Option` of a view, or of a value if that is small.
    fn found(&mut self, tree: bool, map: &str, key: &str, value: Ty<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let owner = if tree { "std.BTreeMap" } else { "std.Map" };
        if tree && self.tr.refers(value) {
            let lent = self.lent("v", value);
            let call = format!("{owner}.get_view({map}, {key})");
            let text = if lent == "v" {
                call
            } else {
                self.fork(
                    &call,
                    ("Some", "v"),
                    |cx, v| Ok(format!(".Some({})", cx.lent(v, value))),
                    ("None", ""),
                    |_, _| Ok(".None".into()),
                )?
            };
            let own = self.tr.ty(value, span)?;
            if self.tr.holds_twin(value) && shown != format!("Option<{own}>") {
                // A view needs a place for what is lent.
                let lent = self.temp("lent", &format!("Option<{own}>"), &text);
                return Ok(self.temp(
                    "found",
                    &shown,
                    &format!("match {lent} {{\n.Some(v) => .Some(v)\n.None => .None\n}}"),
                ));
            }
            return Ok(self.temp("found", &shown, &text));
        }
        let get = if shown.starts_with("Option<view ") && !value.is_ref() { "get_view" } else { "get_cloned" };
        Ok(self.temp("found", &shown, &format!("{owner}.{get}({map}, {key})")))
    }

    /// `found` for `&V` instead of `Option<&V>`.
    pub fn found_at(
        &mut self,
        tree: bool,
        map: &str,
        key: &str,
        value: Ty<'tcx>,
        t: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let tcx = self.tr.tcx;
        let option = tcx.get_diagnostic_item(rustc_span::sym::Option).unwrap();
        let maybe = Ty::new_adt(tcx, tcx.adt_def(option), tcx.mk_args(&[t.into()]));
        self.found(tree, map, key, value, maybe, span)
    }

    /// The key and the value that a hash table has for a key.
    pub fn pair_at(&mut self, map: &str, key: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let at = self.temp("at", "Option<u64>", &format!("std.Map.index_of_opt({map}, {key})"));
        let pair = format!("(std.Map.keys_view({map})[i], std.Map.values_view({map})[i])");
        Ok(self.temp("found", &shown, &format!("match {at} {{\n.Some(i) => .Some({pair})\n.None => .None\n}}")))
    }

    /// Calls on collections.
    pub fn collection_call(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if name == "Iterator::next"
            && let Some(range) = self.range_call(self.borrowed_arg(args[0]))
        {
            let of = self.et(range[0]).peel_refs();
            let ty::Adt(_, kinds) = of.kind() else { unreachable!() };
            let item = match self.tr.adt_is(of, "BTreeMap") {
                true => Ty::new_tup(self.tr.tcx, &[kinds.type_at(0), kinds.type_at(1)]),
                false => kinds.type_at(0),
            };
            let call = self.range_text(&range, "_first", span)?;
            return self.first_found(&format!("{call})"), item, t, span).map(Some);
        }
        if let Some(text) = self.raw_lookup(name, args, t, span)? {
            return Ok(Some(text));
        }
        if let Some(text) = self.put_over(name, args, span)? {
            return Ok(Some(text));
        }
        let Some((_, method)) = name.split_once("::") else { return Ok(None) };
        // `HashMap::new` and the like have only their result to tell.
        let made = self.tr.collection(t).is_some();
        if made && matches!(method, "new" | "default" | "with_capacity" | "with_hasher" | "with_capacity_and_hasher") {
            self.tr.ty(t, span)?;
            for &arg in args {
                if self.effects(arg) && self.et(arg).is_usize() {
                    let size = self.val(arg)?;
                    self.push(format!("let _ = {size}"));
                }
            }
            return Ok(Some(self.empty_collection(t).unwrap().into()));
        }
        let Some(&first) = args.first() else { return Ok(None) };
        let of = self.et(first).peel_refs();
        let Some(kind) = self.tr.collection(of) else { return self.array_call(name, args, t, span) };
        let ty::Adt(_, kinds) = of.kind() else { unreachable!() };
        let (key, tree) = (kinds.type_at(0), self.tr.is_tree(of));
        let by_text = kind == "HashSet" && self.tr.text_key(key).is_some();
        let owner = match kind {
            "HashMap" => "std.Map",
            "HashSet" if by_text => "std.Map",
            "HashSet" => "std.Set",
            "BTreeMap" => "std.BTreeMap",
            "BTreeSet" => "std.BTreeSet",
            _ => "std.BinaryHeap",
        };
        // The collection first, then a key to look for or items to keep.
        let read = |cx: &mut Self, look: bool| {
            let mut texts = cx.operands(args, |cx, i, e| {
                if i > 0 {
                    return cx.val(e);
                }
                if is_mut(cx.et(e)) { cx.mut_place(e) } else { cx.place(e) }
            })?;
            for (i, (x, &e)) in texts.iter_mut().zip(args).enumerate().skip(1) {
                let given = cx.et(e);
                *x = if look {
                    cx.sought_key(std::mem::take(x), given, key, tree, span)?
                } else if i == 1 {
                    cx.key_to_keep(tree, x, given, key, span)?
                } else {
                    cx.to_keep(tree, x, given, span)?
                };
            }
            Ok(texts)
        };
        let unit = |cx: &mut Self, line: String| {
            cx.push(line);
            Ok(Some("()".to_owned()))
        };
        if !matches!(
            method,
            "len" | "is_empty" | "clear" | "insert" | "contains_key" | "contains" | "get" | "index" | "remove"
        ) {
            self.no_array_key(of, name, span)?;
        }
        // Blood can't compile `remove` on a table with references as keys.
        let removes = if !tree && self.tr.refers(key) { "shift_remove" } else { "remove" };
        Ok(Some(match (method, kind) {
            ("len" | "is_empty", _) => format!("{owner}.{method}({})", self.place(first)?),
            ("is_disjoint", "HashSet") if !by_text => {
                let a = self.operands(args, |cx, _, e| cx.place(e))?;
                format!("std.Set.is_disjoint({}, {})", a[0], a[1])
            }
            ("get_key_value", "HashMap") => {
                let a = read(self, true)?;
                self.pair_at(&a[0], &a[1], t, span)?
            }
            ("clear", _) => {
                let place = self.mut_place(first)?;
                return unit(self, format!("{owner}.clear(mut {place})"));
            }
            ("insert", "BTreeMap" | "HashMap") => {
                self.old_value(of, span)?;
                let mut a = read(self, false)?;
                for (i, kind) in [(1, key), (2, kinds.type_at(1))] {
                    if !tree && kind.is_ref() {
                        a[i] = self.stored(&a[i], kind, span)?;
                    }
                }
                let call = format!("{owner}.replace(mut {}, {}, {})", a[0], a[1], a[2]);
                self.taken_out(tree, &call, kinds.type_at(1), t, span)?
            }
            ("contains", "HashSet") if by_text && self.et(args[1]).peel_refs().is_str() => {
                let a = self.operands(args, |cx, i, e| if i == 0 { cx.place(e) } else { cx.val(e) })?;
                let text = self.tr.key_text(key, span)?;
                self.calls.insert(text.clone());
                format!("rs.finds_text({}, {}, {text})", a[0], a[1])
            }
            ("insert", "HashSet") if by_text => {
                let a = read(self, false)?;
                format!("{owner}.replace(mut {}, {}, ()).is_none()", a[0], a[1])
            }
            ("remove", "HashMap") if self.tr.refers(kinds.type_at(1)) => {
                return no(span, format!("`{name}` on a table that holds references, which Blood can't compile"));
            }
            ("remove", "HashSet") if by_text => {
                let a = read(self, true)?;
                format!("{owner}.remove(mut {}, {}).is_some()", a[0], a[1])
            }
            ("insert", "BTreeSet" | "HashSet") => {
                let a = read(self, false)?;
                format!("{owner}.insert(mut {}, {})", a[0], a[1])
            }
            ("remove", "BTreeMap" | "HashMap") => {
                let a = read(self, true)?;
                let call = format!("{owner}.{removes}(mut {}, {})", a[0], a[1]);
                self.taken_out(tree, &call, kinds.type_at(1), t, span)?
            }
            ("remove", "BTreeSet" | "HashSet") => {
                let a = read(self, true)?;
                format!("{owner}.{removes}(mut {}, {})", a[0], a[1])
            }
            ("contains_key", _) | ("contains", "BTreeSet" | "HashSet") => {
                let a = read(self, true)?;
                format!("{owner}.contains({}, {})", a[0], unsuffixed(&a[1]))
            }
            ("get", "BTreeMap" | "HashMap") => {
                let a = read(self, true)?;
                self.found(tree, &a[0], &unsuffixed(&a[1]), kinds.type_at(1), t, span)?
            }
            ("index", "BTreeMap" | "HashMap") => {
                let a = read(self, true)?;
                let found = self.found_at(tree, &a[0], &unsuffixed(&a[1]), kinds.type_at(1), t, span)?;
                let shown = self.tr.ty(t, span)?;
                let text = self.fork(
                    &found,
                    ("Some", "v"),
                    |_, v| Ok(v.to_owned()),
                    ("None", ""),
                    |_, _| Ok(format!("rs.panic<{shown}>(\"no entry found for key\")")),
                )?;
                self.temp("entry", &shown, &text)
            }
            ("first_key_value" | "last_key_value", "BTreeMap") => {
                let place = self.steady(first)?;
                let item = Ty::new_tup(self.tr.tcx, &[key, kinds.type_at(1)]);
                self.first_found(&format!("{owner}.{method}_cloned({place})"), item, t, span)?
            }
            ("first" | "last", "BTreeSet") => {
                let place = self.steady(first)?;
                self.first_found(&format!("{owner}.{method}_cloned({place})"), key, t, span)?
            }
            ("pop_first" | "pop_last", _) if tree && !self.tr.holds_view(t) => {
                format!("{owner}.{method}(mut {})", self.mut_place(first)?)
            }
            ("reserve", "HashMap" | "HashSet") => {
                let a = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
                return unit(self, format!("{owner}.reserve(mut {}, {})", a[0], unsuffixed(&a[1])));
            }
            ("retain", "HashMap" | "HashSet") => return self.hash_retain(args, span),
            ("retain", "BTreeSet") => {
                let place = self.mut_place(first)?;
                let place = self.settled_place(&place)?;
                let test = self.closure_of(args[1])?;
                if self.tr.refers(key) {
                    return no(span, format!("`retain` on `{of}`"));
                }
                let (tcx, k) = (self.tr.tcx, self.fresh("key"));
                let (lines, ()) = self.buffer(|cx| {
                    let given = vec![(k.clone(), Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, key))];
                    let kept = cx.apply(&test, given, span)?;
                    cx.push(format!("if !({kept}) {{ let _ = std.BTreeSet.remove(mut {place}, {k}) }}"));
                    Ok(())
                })?;
                return unit(self, format!("for {k} in std.BTreeSet.to_vec_cloned({place}) {}", braces(&lines)));
            }
            ("retain", "BTreeMap") => {
                let place = self.mut_place(first)?;
                let place = self.settled_place(&place)?;
                let test = self.closure_of(args[1])?;
                let value = kinds.type_at(1);
                if self.tr.refers(key) || self.tr.refers(value) {
                    return no(span, format!("`retain` on `{of}`"));
                }
                // Blood lends no value to be changed, so each is taken out and put back.
                let shown = self.tr.ty(value, span)?;
                let (tcx, k, v) = (self.tr.tcx, self.fresh("key"), self.fresh("value"));
                let (mut lines, ()) = self.buffer(|cx| {
                    cx.push(format!("let {v}: {shown} = std.BTreeMap.remove(mut {place}, {k}) else {{ continue }}"));
                    let given = vec![
                        (k.clone(), Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, key)),
                        (v.clone(), Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, value)),
                    ];
                    let kept = cx.apply(&test, given, span)?;
                    let (k, v) = (cx.passed(&k, key), cx.passed(&v, value));
                    cx.push(format!("if {kept} {{ std.BTreeMap.insert(mut {place}, {k}, {v}) }}"));
                    Ok(())
                })?;
                lines[0] = format!(
                    "let {v}: {shown} = match std.BTreeMap.remove(mut {place}, {k}) {{\n.Some(v) => v\n.None => {{ continue }}\n}}"
                );
                return unit(self, format!("for {k} in std.BTreeMap.keys_cloned({place}) {}", braces(&lines)));
            }
            ("push", "BinaryHeap") => {
                let a = read(self, false)?;
                return unit(self, format!("{owner}.push(mut {}, {})", a[0], a[1]));
            }
            ("pop", "BinaryHeap") => format!("{owner}.pop(mut {})", self.mut_place(first)?),
            ("peek", "BinaryHeap") => {
                let shown = self.tr.ty(t, span)?;
                let get = if shown.starts_with("Option<view ") { "peek_view" } else { "peek_cloned" };
                let place = self.place(first)?;
                self.temp("top", &shown, &format!("{owner}.{get}({place})"))
            }
            ("into_vec", "BinaryHeap") => {
                let is = |cx: &Self, value: ExprId| matches!(&cx.thir[value].kind, ExprKind::Call { args, .. } if args.first() == Some(&first));
                if !self.let_hides(key, is) {
                    return no(span, "`BinaryHeap::into_vec` where its order could be seen");
                }
                format!("{owner}.into_vec({})", self.val(first)?)
            }
            ("into_sorted_vec", "BinaryHeap") => format!("{owner}.into_sorted_vec({})", self.val(first)?),
            _ => return Ok(None),
        }))
    }

    /// Whether this is an `insert` into a tree whose old value would be a reference.
    pub fn fills_tree(&self, e: ExprId) -> bool {
        self.lookup_call(e).is_some_and(|(name, args)| {
            name == "BTreeMap::insert"
                && matches!(self.et(args[0]).peel_refs().kind(), ty::Adt(_, of) if self.tr.refers(of.type_at(1)))
        })
    }

    /// `insert` as a statement, which gives nothing back.
    pub fn fill_tree(&mut self, args: &[ExprId], span: Span) -> R<()> {
        let mut texts = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        for (i, (x, &e)) in texts.iter_mut().zip(args).enumerate().skip(1) {
            let given = self.et(e);
            *x = if i == 1 { self.key_to_keep(true, x, given, given, span)? } else { self.own(x, given, span)? };
        }
        self.push(format!("std.BTreeMap.insert(mut {}, {}, {})", texts[0], texts[1], texts[2]));
        Ok(())
    }

    /// The old value that `insert` or `remove` gives back.
    fn taken_out(&mut self, tree: bool, call: &str, value: Ty<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        if !tree || !self.tr.refers(value) {
            return Ok(call.to_owned());
        }
        let kept = self.tr.kept(value, span)?;
        if self.tr.ty(value, span)? != "view str" {
            return no(span, format!("`{t}` out of a tree"));
        }
        let old = self.temp("old", &format!("Option<{kept}>"), call);
        Ok(format!("rs.text_view({old})"))
    }

    /// Slices of arrays, and arrays in slices.
    fn array_call(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let list = |base: &str, from: &str, n: u64| {
            let list: Vec<_> = (0..n).map(|i| format!("{base}[{from}{i}]")).collect();
            format!("[{}]", list.join(", "))
        };
        match name {
            "Vec::retain_mut" => {
                let list = self.mut_place(args[0])?;
                let list = self.settled_place(&list)?;
                let test = self.closure_of(args[1])?;
                let item = generic_first(self.et(args[0]).peel_refs());
                let (tcx, i) = (self.tr.tcx, self.fresh("i"));
                let kept = self.temp("kept", "u64", "0");
                let (lines, ()) = self.buffer(|cx| {
                    let given = (format!("{list}[{i}]"), Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, item));
                    let keep = cx.apply(&test, vec![given], span)?;
                    cx.push(format!("if {keep} {{\n{list}.swap({kept}, {i})\n{kept} += 1\n}}"));
                    Ok(())
                })?;
                self.push(format!("for {i} in 0..{list}.len() {}", braces(&lines)));
                self.push(format!("{list}.truncate({kept})"));
                Ok(Some("()".into()))
            }
            "slice::last_chunk" | "slice::split_last_chunk" | "slice::split_first_chunk" => {
                let shown = self.tr.ty(t, span)?;
                let split = generic_first(t);
                let array = match split.kind() {
                    ty::Tuple(ts) => ts[if name == "slice::split_first_chunk" { 0 } else { 1 }],
                    _ => split,
                };
                let ty::Array(_, n) = array.peel_refs().kind() else { return no(span, format!("`{name}`")) };
                let n = n.try_to_target_usize(self.tr.tcx).filter(|&n| n <= 64);
                let n = n.ok_or((span, format!("`{name}` of more than 64 items")))?;
                let base = self.steady(args[0])?;
                let value = match name {
                    "slice::split_first_chunk" => {
                        format!("({}, {base}[{n}..{base}.len()])", list(&base, "", n))
                    }
                    "slice::split_last_chunk" => {
                        let last = list(&base, &format!("{base}.len() - {n} + "), n);
                        format!("({base}[0..{base}.len() - {n}], {last})")
                    }
                    _ => list(&base, &format!("{base}.len() - {n} + "), n),
                };
                let text = format!("if {base}.len() >= {n} {{ .Some({value}) }} else {{ .None }}");
                Ok(Some(self.temp("chunk", &shown, &text)))
            }
            "slice::as_flattened" => {
                let rows = self.et(args[0]).peel_refs();
                let of = rows.builtin_index().and_then(|t| t.builtin_index());
                let Some(item) = of.filter(|t| self.tr.is_copy(*t)) else { return no(span, "`as_flattened`") };
                let shown = self.tr.ty(item, span)?;
                let base = self.steady(args[0])?;
                let flat = self.temp("flat", &format!("Vec<{shown}>"), "[]");
                self.push(format!("for row in {base} {{\nfor x in row {{ {flat}.push(x) }}\n}}"));
                Ok(Some(flat))
            }
            _ => Ok(None),
        }
    }

    // Iterators in variables

    /// Give an iterator that is bound to a variable its own position.
    pub fn keep_pipe(&mut self, pipe: &mut Pipe<'tcx>, mutable: bool) -> R<()> {
        // What only gives itself away whole needs a position only in its source.
        self.pin(pipe, None, rustc_span::DUMMY_SP)?;
        match &mut pipe.src {
            Src::Flat(outer, _) if !mutable && !pipe.live => self.keep_pipe(outer, mutable),
            Src::Chain(a, b) if !mutable && !pipe.live && (holds_flat(a) || holds_flat(b)) => {
                self.keep_pipe(a, mutable)?;
                self.keep_pipe(b, mutable)
            }
            _ => self.settle(pipe),
        }
    }

    /// The variables that hold the position of a kept iterator, with their types.
    fn positions<'p>(&mut self, pipe: &'p mut Pipe<'tcx>, span: Span) -> R<Vec<(&'p mut String, String)>> {
        let copied = |clo: &Clo<'tcx>, cx: &Self| match clo {
            // What is captured by value must be nothing that can change within.
            Clo::Inline { def, .. } => cx.tr.tcx.closure_captures(*def).iter().all(|c| {
                let t = c.place.ty();
                let plain = t.is_ref() || t.is_integral() || t.is_bool() || t.is_char();
                c.is_by_ref() || c.mutability.is_not() && plain
            }),
            Clo::Item { .. } => true,
            Clo::Param { .. } | Clo::Runs { .. } => false,
        };
        let mut found = Vec::new();
        for stage in &mut pipe.stages {
            match stage {
                Stage::Map(clo, _)
                | Stage::Filter(clo)
                | Stage::FilterMap(clo, _)
                | Stage::MapWhile(clo, _)
                | Stage::Inspect(clo)
                    if copied(clo, self) => {}
                Stage::Together(left) if left.is_empty() => {}
                Stage::Enumerate(at, _)
                | Stage::Skip(at)
                | Stage::Take(at)
                | Stage::Together(at)
                | Stage::StepBy(at, _) => found.push((at, "u64".to_owned())),
                Stage::TakeWhile(clo, is) | Stage::SkipWhile(clo, is) if copied(clo, self) => {
                    found.push((is, "bool".to_owned()))
                }
                Stage::Array(..) | Stage::Wide | Stage::Cloned | Stage::Lent | Stage::Present(_) => {}
                _ => return no(span, "copying an iterator with a closure that keeps a state"),
            }
        }
        match &mut pipe.src {
            Src::Slice { lo, hi, .. } | Src::Chars { lo, hi, .. } => {
                found.extend([(lo, "u64".to_owned()), (hi, "u64".to_owned())]);
            }
            Src::Range { lo, hi, t, inclusive, open, .. } => {
                found.extend([(lo, t.clone()), (hi, t.clone())]);
                if *inclusive {
                    found.push((open, "bool".to_owned()));
                }
            }
            Src::From { lo, t } => found.push((lo, t.clone())),
            Src::Pieces { at, .. } if !at.is_empty() => found.push((at, "u64".to_owned())),
            Src::Repeat { left: Some(left), .. } => found.push((left, "u64".to_owned())),
            Src::Repeat { left: None, .. } => {}
            Src::Zip(a, b) | Src::Chain(a, b) => {
                found.extend(self.positions(a, span)?);
                found.extend(self.positions(b, span)?);
            }
            Src::Within(outer, _) => found.extend(self.positions(outer, span)?),
            Src::Peek { inner, slot } if self.tr.is_copy(pipe.item) => {
                let shown = self.tr.ty(pipe.item, span)?;
                found.push((slot, format!("Option<Option<{shown}>>")));
                found.extend(self.positions(inner, span)?);
            }
            Src::Maybe { value } if self.tr.is_copy(pipe.item) => {
                let shown = self.tr.ty(pipe.item, span)?;
                found.push((value, format!("Option<{shown}>")));
            }
            _ => return no(span, "copying this iterator"),
        }
        Ok(found)
    }

    /// `Clone::clone` of an iterator: a position of its own over the same items.
    fn clone_pipe(&mut self, mut pipe: Pipe<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        self.settle(&mut pipe)?;
        self.copy_within(&mut pipe, span)?;
        let mut copies = Vec::new();
        for (name, t) in self.positions(&mut pipe, span)? {
            copies.push((name, t));
        }
        let mut lines = Vec::new();
        for (name, t) in copies {
            let hint = name.trim_end_matches(|c: char| c.is_ascii_digit() || c == '_').to_owned();
            let copy = self.fresh(if hint.is_empty() { "at" } else { &hint });
            lines.push(format!("let {copy}: {t} = {name}"));
            *name = copy;
        }
        for line in lines {
            self.push(line);
        }
        Ok(pipe)
    }

    /// `words = ahead`, where both go over the same items.
    pub fn assign_pipe(&mut self, to: &Pipe<'tcx>, from: ExprId, span: Span) -> R<()> {
        let mut from = self.pipeline(from)?;
        let mut to = to.clone();
        if !from.live || !same_items(&from, &to) {
            return no(span, "assigning another kind of iterator to a variable");
        }
        let news: Vec<_> = self.positions(&mut from, span)?.into_iter().map(|(name, _)| name.clone()).collect();
        let olds: Vec<_> = self.positions(&mut to, span)?.into_iter().map(|(name, _)| name.clone()).collect();
        if news.iter().any(|new| olds.contains(new)) {
            return no(span, "assigning an iterator to itself");
        }
        for (old, new) in olds.iter().zip(news) {
            self.push(format!("{old} = {new}"));
        }
        Ok(())
    }

    /// A half of what `as_chunks` gives.
    pub fn chunk_part(&mut self, call: ExprId, half: usize, span: Span) -> R<String> {
        let (slice, size) = self.chunk_call(call).unwrap();
        if is_mut(self.et(slice)) {
            return no(span, "the parts of `as_chunks_mut`");
        }
        if half == 0 {
            let pipe = self.chunks(slice, size, span)?;
            return self.gather_chunks(pipe, span);
        }
        let base = self.steady(slice)?;
        Ok(format!("{base}[{base}.len() - {base}.len() % {size}..{base}.len()]"))
    }

    /// The groups of `as_chunks` as a slice.
    pub fn gather_chunks(&mut self, pipe: Pipe<'tcx>, span: Span) -> R<String> {
        let (Src::Pieces { .. }, [Stage::Array(..)], false) = (&pipe.src, &pipe.stages[..], pipe.live) else {
            return no(span, "an iterator as a value");
        };
        if !self.written_out() && self.output().is_some_and(|t| t.is_ref() || self.tr.holds_view(t)) {
            // The groups are copies, which no view may leave a function with.
            return no(span, "the groups of `as_chunks` where they could be returned");
        }
        if self.tr.changes(pipe.item) {
            return no(span, "the groups of `as_chunks` with a cell in them");
        }
        let group = self.tr.ty(pipe.item.builtin_deref(true).unwrap_or(pipe.item), span)?;
        let list = self.new_list("groups", &format!("Vec<{group}>"));
        self.each(pipe, Vec::new(), None, "group", span, &mut |cx, x| {
            cx.push(format!("{list}.push({x})"));
            Ok(())
        })?;
        Ok(list)
    }
}

fn holds_flat(pipe: &Pipe<'_>) -> bool {
    match &pipe.src {
        Src::Flat(..) => true,
        Src::Chain(a, b) => holds_flat(a) || holds_flat(b),
        _ => false,
    }
}

/// Whether two iterators differ in nothing but their positions.
fn same_items<'tcx>(a: &Pipe<'tcx>, b: &Pipe<'tcx>) -> bool {
    // Every closure has a type of its own, so the types of the items do not tell enough.
    let stages = a.stages.len() == b.stages.len()
        && a.stages.iter().zip(&b.stages).all(|(a, b)| match (a, b) {
            (Stage::Enumerate(_, a), Stage::Enumerate(_, b)) => a == b,
            (Stage::StepBy(_, a), Stage::StepBy(_, b)) => a == b,
            (Stage::Skip(_), Stage::Skip(_)) | (Stage::Take(_), Stage::Take(_)) => true,
            (Stage::Array(a, _), Stage::Array(b, _)) => a == b,
            (Stage::Wide, Stage::Wide)
            | (Stage::Cloned, Stage::Cloned)
            | (Stage::Lent, Stage::Lent)
            | (Stage::Together(_), Stage::Together(_))
            | (Stage::Present(_), Stage::Present(_)) => true,
            _ => false,
        });
    stages
        && a.live == b.live
        && a.item == b.item
        && match (&a.src, &b.src) {
            (Src::Slice { base: a, back: x, .. }, Src::Slice { base: b, back: y, .. }) => a == b && x == y,
            (Src::Chars { base: a, back: x, indices: i, .. }, Src::Chars { base: b, back: y, indices: j, .. }) => {
                a == b && x == y && i == j
            }
            (
                Src::Pieces { base: a, back: x, size: i, windows: v, exact: e, .. },
                Src::Pieces { base: b, back: y, size: j, windows: w, exact: f, .. },
            ) => (a, x, i, v, e) == (b, y, j, w, f),
            (Src::Range { back: a, inclusive: x, .. }, Src::Range { back: b, inclusive: y, .. }) => a == b && x == y,
            (Src::From { .. }, Src::From { .. }) => true,
            (Src::Zip(a, b), Src::Zip(c, d)) | (Src::Chain(a, b), Src::Chain(c, d)) => {
                same_items(a, c) && same_items(b, d)
            }
            (Src::Peek { inner: a, .. }, Src::Peek { inner: b, .. }) => same_items(a, b),
            _ => false,
        }
}
