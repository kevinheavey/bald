//! Shared pointers, atomics and cells that are filled once.
//!
//! An `Arc` or `Rc` is a box with a number that its clones share. A clone copies the
//! value, so one that can change is refused a second owner. Blood's `Shared` must be released by hand on every
//! path, and so must each type that holds one.
use crate::exprs::{Cx, atom, braces};
use crate::host::Dropped;
use crate::tr::{FnOut, R, Tr, no, unsuffixed};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{self, ExprId, ExprKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use std::collections::{BTreeSet, HashSet};

/// Library types that are plain values if what they hold is.
const PLAIN: &[&str] = &[
    "std::string::String",
    "std::vec::Vec",
    "std::boxed::Box",
    "std::option::Option",
    "std::result::Result",
    "std::collections::VecDeque",
    "std::collections::BTreeMap",
    "std::collections::BTreeSet",
    "std::collections::HashMap",
    "std::collections::HashSet",
    "std::path::PathBuf",
    "std::ffi::OsString",
    "bstr::BString",
    "std::borrow::Cow",
    "std::ops::Range",
    "std::ops::RangeInclusive",
    "std::num::NonZero",
    "std::cmp::Ordering",
    "std::mem::Discriminant",
    "std::marker::PhantomData",
    "std::time::Duration",
    "std::time::Instant",
    "std::sync::Arc",
    "std::rc::Rc",
    "memmap2::Mmap",
    "memchr::memmem::Finder",
    "aho_corasick::packed::Searcher",
    "hashbrown::HashTable",
    "bstr::BString",
];

/// Those that change through a shared reference, and that Blood doesn't copy.
const CELLS: &[&str] =
    &["std::cell::Cell", "std::cell::OnceCell", "std::sync::OnceLock", "std::sync::atomic::Atomic", "std::sync::Mutex"];

impl<'tcx> Tr<'tcx> {
    /// `T` of an `Arc<T>` or `Rc<T>` that has a Blood type of its own. One of a
    /// slice or a text is a `Vec` or a `str`.
    pub fn shared_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        let shared = matches!(self.path(def.did()).as_str(), "std::sync::Arc" | "std::rc::Rc");
        if !shared {
            return None;
        }
        Some(args.type_at(0))
            .filter(|t| !t.is_slice() && !t.is_str() && !self.is_bytes_object(*t) && !self.is_map(*t))
            .filter(|t| !self.is_unsized_name(*t) && !self.is_unknown(*t) && self.ref_cell(*t).is_none())
    }

    /// Whether this is `dyn Send + Sync` or the like, with which nothing can be done.
    fn is_unknown(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Dynamic(list, _) if list.principal().is_none())
    }

    /// Whether this is a `Weak`. `downgrade` is not translated, so each comes from `Weak::new`, holds nothing and is `()`.
    pub fn is_weak(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, _) = t.kind() else { return false };
        matches!(self.path(def.did()).as_str(), "std::sync::Weak" | "std::rc::Weak")
    }

    /// Whether this is an `Arc` or `Box` of a `dyn Send`, which only keeps something alive. It is `()`.
    pub fn is_keeper(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(_, args) = t.kind() else { return false };
        ["Arc", "Rc", "Box"].iter().any(|n| self.adt_is(t, n)) && self.is_unknown(args.type_at(0))
    }

    /// `T` of an `Arc<T>` or `Rc<T>` of what must be dropped. No clone of one is translated, so it
    /// has one owner, and Blood's type for it is the one of `T`: it ends when `T` does.
    pub fn sole_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.shared_of(t).filter(|inner| self.dropped(*inner) != Dropped::Never)
    }

    /// Whether this is an `Arc<[T]>`, which is a `Vec<T>`.
    pub fn is_shared_list(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(_, args) = t.kind() else { return false };
        ["Arc", "Rc"].iter().any(|n| self.adt_is(t, n)) && args.type_at(0).is_slice()
    }

    /// Whether this is an `Arc<dyn AsRef<[u8]>>`, which is a `Vec<u8>` as an `Arc<[u8]>` is.
    pub fn is_shared_bytes(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(_, args) = t.kind() else { return false };
        ["Arc", "Rc"].iter().any(|n| self.adt_is(t, n)) && self.is_bytes_object(args.type_at(0))
    }

    /// `T` of a `OnceCell<T>` or `OnceLock<T>`.
    pub fn once_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        matches!(self.path(def.did()).as_str(), "std::cell::OnceCell" | "std::sync::OnceLock")
            .then(|| args.type_at(0))
            .or_else(|| self.seeded_of(t))
    }

    /// Whether a value is only data: its end has no effect, and what can change in it
    /// through a shared reference is a cell or atomic, with which `cloneable` refuses a copy.
    fn is_plain(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if !seen.insert(t) || self.is_weak(t) {
            return true;
        }
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Str => true,
            // The copy refers to the same place.
            ty::Ref(_, _, ty::Mutability::Not) => true,
            ty::Slice(t) | ty::Array(t, _) => self.is_plain(*t, seen),
            ty::Tuple(ts) => ts.iter().all(|t| self.is_plain(t, seen)),
            ty::Adt(def, args) if def.did().is_local() => {
                (def.destructor(self.tcx).is_none() || self.ends_unseen(*def))
                    && self.kept_fields(*def).all(|f| {
                        let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        self.is_plain(field, seen)
                    })
            }
            ty::Adt(def, args) => {
                let helper = |t: Ty<'tcx>| {
                    ["Global", "FxBuildHasher", "RandomState", "BuildHasherDefault"].iter().any(|n| self.adt_is(t, n))
                };
                let path = self.path(def.did());
                (PLAIN.contains(&path.as_str()) || CELLS.contains(&path.as_str()))
                    && args.types().filter(|t| !helper(*t)).all(|t| self.is_plain(t, seen))
            }
            _ => self.is_bytes_object(t) || self.is_any(t) || self.is_unknown(t),
        }
    }

    /// The innermost type for which a value isn't plain.
    fn unplain_part(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> Option<Ty<'tcx>> {
        if !seen.insert(t) || self.is_plain(t, &mut HashSet::new()) {
            return None;
        }
        let parts: Vec<_> = match t.kind() {
            ty::Slice(t) | ty::Array(t, _) => vec![*t],
            ty::Tuple(ts) => ts.to_vec(),
            ty::Adt(def, args) if def.did().is_local() => self
                .kept_fields(*def)
                .map(|f| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)))
                .collect(),
            ty::Adt(_, args) => args.types().collect(),
            _ => Vec::new(),
        };
        parts.into_iter().find_map(|part| self.unplain_part(part, seen)).or(Some(t))
    }

    /// Whether this is `dyn AsRef<[u8]>`.
    fn is_bytes_object(&self, t: Ty<'tcx>) -> bool {
        let ty::Dynamic(list, _) = t.kind() else { return false };
        list.principal().is_some_and(|of| {
            let of = self.tcx.instantiate_bound_regions_with_erased(of);
            self.path(of.def_id) == "std::convert::AsRef"
                && of.args.type_at(0).builtin_index() == Some(self.tcx.types.u8)
        })
    }

    /// Whether Blood can copy a value, which it can't if a cell is in it.
    pub fn holds_cell(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if self.seeded_of(t).is_some() {
            return true;
        }
        if !seen.insert(t) || self.is_weak(t) {
            return false;
        }
        match t.kind() {
            ty::Slice(t) | ty::Array(t, _) => self.holds_cell(*t, seen),
            ty::Tuple(ts) => ts.iter().any(|t| self.holds_cell(t, seen)),
            ty::Adt(def, args) if def.did().is_local() => self.kept_fields(*def).any(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                self.holds_cell(field, seen)
            }),
            ty::Adt(_, args) => {
                ["Cell", "OnceCell", "OnceLock", "Atomic", "Mutex"].iter().any(|n| self.adt_is(t, n))
                    || self.ref_cell(t).is_some()
                    || args.types().any(|t| self.holds_cell(t, seen))
            }
            // Rust copies none, and what is in it is not known.
            _ => self.is_any(t),
        }
    }

    /// The types of this module.
    pub fn shared_type(
        &mut self,
        t: Ty<'tcx>,
        path: &str,
        args: GenericArgsRef<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        if let Some(name) = self.map_type(t, path) {
            return Ok(Some(name.into()));
        }
        if let Some(inner) = self.shared_cell(t) {
            return self.ref_cell_type(t, inner, span).map(Some);
        }
        if let Some(inner) = self.sole_of(t) {
            return self.ty(inner, span).map(Some);
        }
        if let Some(inner) = self.shared_of(t) {
            if !self.is_plain(inner, &mut HashSet::new()) {
                let part = self.unplain_part(inner, &mut HashSet::new()).filter(|part| *part != inner);
                let part = part.map_or(String::new(), |part| format!(", for its `{part}`"));
                return no(
                    span,
                    format!("sharing a value that must be closed, or whose changes Blood can't share: `{t}`{part}"),
                );
            }
            return Ok(Some(format!("rs.Arc<{}>", self.ty(inner, span)?)));
        }
        if let Some(inner) = self.once_of(t) {
            if self.boxed_once(t).is_some() {
                return self.once_type(t, inner, span).map(Some);
            }
            return Ok(Some(format!("std.cell.Cell<Option<{}>>", self.ty(inner, span)?)));
        }
        Ok(match path {
            "std::sync::atomic::Atomic" => match args.type_at(0).kind() {
                ty::Bool | ty::Int(_) | ty::Uint(_) => {
                    Some(format!("std.sync.Atomic<{}>", self.ty(args.type_at(0), span)?))
                }
                _ => return no(span, format!("type `{t}`")),
            },
            "std::sync::Mutex" if self.is_receiver_lock(t) => Some(self.receiver_type()),
            "std::sync::Mutex" => Some(self.lock_type(args.type_at(0), span)?),
            // Only `in_blocking_section` looks at it, and that is refused.
            "rayon::BlockingSection" | "rayon_core::BlockingSection" | "rayon_core::registry::BlockingSection" => {
                Some("()".into())
            }
            _ => None,
        })
    }
}

fn shared_function(name: &str) -> bool {
    matches!(name, "Atomic::new" | "Atomic::into_inner" | "Cell::into_inner" | "Arc::new" | "Rc::new")
}

/// The first name in the text of a place.
fn root(place: &str) -> &str {
    let place = place.trim_start_matches("mut ").trim_start_matches("move ");
    &place[..place.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(place.len())]
}

/// `load`, `store` and so on, for a place that Blood sees through a view, and what Blood lacks.
fn atomic_body(method: &str) -> Option<(&'static str, String)> {
    let native = |given: &'static str| {
        let names = if given.is_empty() { "order" } else { "x, order" };
        Some((given, format!("a.{method}({names})")))
    };
    let looped = |new: &str| {
        let body = format!(
            "let old = a.load(.Relaxed)\nloop {{\nlet (seen, done) = a.compare_exchange(old, {new}, order, .Relaxed)\nif done {{ break old }}\nold = seen\n}}"
        );
        Some(("x", body))
    };
    match method {
        "load" => native(""),
        "store" | "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" => native("x"),
        "fetch_max" => looped("if x > old { x } else { old }"),
        "fetch_min" => looped("if x < old { x } else { old }"),
        "fetch_xor" => looped("old ^ x"),
        "fetch_nand" => looped("~(old & x)"),
        "compare_exchange" => Some((
            "x new",
            "let (seen, done) = a.compare_exchange(x, new, order, otherwise)\nif done { .Ok(seen) } else { .Err(seen) }"
                .into(),
        )),
        _ => None,
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// What an `Arc` or `Rc` in a place holds.
    pub fn shared_view(&self, x: &str) -> String {
        format!("{}.value.view()", atom(x))
    }

    /// The same for an expression.
    pub fn shared_place(&mut self, e: ExprId, span: Span) -> R<String> {
        let x = self.steady(e)?;
        if self.tr.sole_of(self.et(e).peel_refs()).is_some() {
            return Ok(x);
        }
        let text = self.shared_view(&x);
        let inner = self.tr.shared_of(self.et(e).peel_refs()).unwrap();
        if !self.tr.adt_is(inner, "Vec") && !self.tr.holds_cell(inner, &mut HashSet::new()) {
            return Ok(text);
        }
        // Where Blood wants a slice, it would take the box for one of a slice. It
        // lends no cell from the result of a call.
        let shown = self.tr.ty(inner, span)?;
        Ok(self.temp("shared", &format!("view {shown}"), &text))
    }

    fn atomic_order(&self, e: ExprId) -> R<String> {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Adt(adt) => Ok(format!(".{}", adt.adt_def.variant(adt.variant_index).name)),
            _ => no(self.span(e), "a memory order that is computed"),
        }
    }

    /// Whether Blood takes the place as an atomic itself, and not as a view of one.
    fn is_own_atomic(&self, e: ExprId, text: &str) -> bool {
        let mut e = self.peel(e);
        if !self.is_path(text) || !self.expanding.is_empty() || self.is_in_closure() || self.is_view(root(text)) {
            return false;
        }
        loop {
            e = self.peel(e);
            e = match &self.thir[e].kind {
                ExprKind::Borrow { arg, .. } => *arg,
                ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => *lhs,
                ExprKind::Deref { arg } => *arg,
                ExprKind::VarRef { id } => {
                    let own = |p: &thir::Param<'tcx>| {
                        p.pat
                            .as_ref()
                            .is_some_and(|p| matches!(&p.kind, thir::PatKind::Binding { var, .. } if var.0 == id.0))
                    };
                    return !self.et(e).is_ref() || self.thir.params.iter().any(own);
                }
                _ => return false,
            };
            // A reference kept in a value is a view.
            if self.et(e).is_ref() && matches!(self.thir[self.peel(e)].kind, ExprKind::Field { .. }) {
                return false;
            }
        }
    }

    fn atomic_call(&mut self, method: &str, args: &[ExprId], of: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let method = if method == "compare_exchange_weak" { "compare_exchange" } else { method };
        let ty::Adt(_, generic) = of.kind() else { return Ok(None) };
        let t = generic.type_at(0);
        let Some((given, body)) = atomic_body(method) else { return Ok(None) };
        if t.is_bool() && matches!(method, "fetch_xor" | "fetch_nand") {
            return Ok(None);
        }
        let shown = self.tr.ty(t, span)?;
        let count = 1 + given.split_whitespace().count();
        let mut texts = self.operands(&args[..count], |cx, i, e| if i == 0 { cx.place(e) } else { cx.val(e) })?;
        for text in &mut texts[1..] {
            *text = unsuffixed(text);
        }
        let own = self.is_own_atomic(args[0], &texts[0]);
        for &order in &args[count..] {
            texts.push(self.atomic_order(order)?);
        }
        if own && body.starts_with("a.") {
            return Ok(Some(format!("{}.{method}({})", texts[0], texts[1..].join(", "))));
        }
        let name = self.atomic_function(method, &shown)?;
        Ok(Some(format!("{name}({})", texts.join(", "))))
    }

    /// The function that has the operation in it.
    pub fn atomic_function(&mut self, method: &str, shown: &str) -> R<String> {
        let (given, body) = atomic_body(method).unwrap();
        let result = match method {
            "store" => String::new(),
            "compare_exchange" => format!(" -> Result<{shown}, {shown}>"),
            _ => format!(" -> {shown}"),
        };
        let mut params = vec![format!("a: std.sync.Atomic<{shown}>")];
        params.extend(given.split_whitespace().map(|p| format!("{p}: {shown}")));
        params.push("order: std.sync.Ordering".into());
        if method == "compare_exchange" {
            params.push("otherwise: std.sync.Ordering".into());
        }
        let name =
            self.tr.helper(format!("atomic {method} {shown}"), format!("atomic_{method}_{shown}"), |_, name| {
                Ok(FnOut {
                    name: name.to_owned(),
                    head: format!("@inline\nfn {name}({})", params.join(", ")),
                    result,
                    body: braces(&[body]),
                    calls: BTreeSet::new(),
                    needs: BTreeSet::new(),
                })
            })?;
        self.calls.insert(name.clone());
        Ok(name)
    }

    fn once_call(
        &mut self,
        method: &str,
        args: &[ExprId],
        of: Ty<'tcx>,
        inner: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        // Refuses what has no Blood type.
        self.tr.ty(of, span)?;
        if self.tr.boxed_once(of).is_some() {
            return self.boxed_once_call(method, args, inner, span);
        }
        let shown = self.tr.ty(inner, span)?;
        Ok(Some(match method {
            "new" => format!("std.cell.Cell.new(Option<{shown}>.None)"),
            "get" => format!("{}.get()", atom(&self.place(args[0])?)),
            "set" => {
                let texts = self.operands(args, |cx, i, e| if i == 0 { cx.place(e) } else { cx.val(e) })?;
                format!("rs.once_set({}, {})", texts[0], texts[1])
            }
            "wait" => format!("rs.once_ready({}.get())", atom(&self.place(args[0])?)),
            "take" => format!("{}.replace(.None)", atom(&self.mut_place(args[0])?)),
            "into_inner" => format!("std.cell.Cell.into_inner({})", self.val(args[0])?),
            "get_or_init" => {
                let cell = self.steady(args[0])?;
                let clo = self.closure_of(args[1])?;
                let kept = self.temp("kept", &format!("Option<{shown}>"), &format!("{cell}.get()"));
                let (mut lines, value) = self.buffer(|cx| cx.apply(&clo, Vec::new(), span))?;
                lines.push(format!("{kept} = .Some(rs.once_fill({cell}, {value}))"));
                self.push(format!("if {kept} is .None {}", braces(&lines)));
                format!("rs.taken({kept})")
            }
            _ => return Ok(None),
        }))
    }

    /// Refuse a library function that clones, by its bounds, what Blood can't clone the same way.
    pub fn clones(&self, def: DefId, generic: GenericArgsRef<'tcx>, span: Span) -> R<()> {
        let tcx = self.tr.tcx;
        let clone = tcx.lang_items().clone_trait();
        // `clone` itself is looked at where it is written.
        // `Option::cloned` is too, by `clone_text`.
        if def.is_local()
            || tcx.is_constructor(def)
            || tcx.opt_parent(def) == clone
            || self.std_name(def) == "Option::cloned"
        {
            return Ok(());
        }
        for (clause, _) in tcx.clauses_of(def).instantiate(tcx, generic) {
            let Some(bound) = clause.skip_normalization().as_trait_clause() else { continue };
            let bound = bound.skip_binder();
            // `concat` and `join` clone by the last two.
            if Some(bound.def_id()) != clone
                && !["ToOwned", "Concat", "Join"].contains(&tcx.item_name(bound.def_id()).as_str())
            {
                continue;
            }
            let of = match bound.self_ty().kind() {
                ty::Slice(item) => *item,
                _ => bound.self_ty(),
            };
            if matches!(of.kind(), ty::Adt(..) | ty::Tuple(_) | ty::Array(..)) && !self.tr.is_copy(of) {
                self.cloneable(of, span)?;
            }
        }
        Ok(())
    }

    /// A function of one value, which may also be passed by its name.
    pub fn shared_item(&mut self, name: &str, x: &str, output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if !shared_function(name) {
            return Ok(None);
        }
        // Refuses what has no Blood type.
        self.tr.ty(output, span)?;
        Ok(Some(match name {
            "Atomic::new" => format!("std.sync.Atomic.new({x})"),
            "Atomic::into_inner" => format!("std.sync.Atomic.into_inner({x})"),
            "Cell::into_inner" => format!("std.cell.Cell.into_inner({x})"),
            _ if self.tr.sole_of(output).is_some() => x.to_owned(),
            _ => format!("rs.Arc.new({x})"),
        }))
    }

    pub fn shared_call(&mut self, def: DefId, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let name = self.std_name(def);
        let (owner, method) = name.split_once("::").unwrap_or(("", &name));
        let of = args.first().map(|&a| self.et(a).peel_refs()).unwrap_or(output);
        if let Some(text) = self.ref_cell_call(&name, args, output, span)? {
            return Ok(Some(text));
        }
        Ok(Some(match owner {
            "Atomic" | "Cell" | "Arc" | "Rc" if shared_function(&name) => {
                let x = self.val(args[0])?;
                return self.shared_item(&name, &x, output, span);
            }
            "Atomic" => return self.atomic_call(method, args, of, span),
            "BlockingSection" if method == "enter" => "()".into(),
            "Weak" if method == "new" => "()".into(),
            "Weak" if method == "upgrade" && self.tr.is_weak(of) => {
                let given = self.val(args[0])?;
                if !self.is_path(&given) {
                    self.push(given);
                }
                format!("{}.None", self.tr.ty(output, span)?)
            }
            "Clone" if self.tr.is_weak(of) => "()".into(),
            "OnceCell" | "OnceLock" => {
                let cell = if method == "new" { output } else { of };
                let Some(inner) = self.tr.once_of(cell) else { return Ok(None) };
                return self.once_call(method, args, cell, inner, span);
            }
            "Arc" | "Rc" if self.tr.sole_of(of).is_some() => match method {
                // Blood has no option of a lock.
                "try_unwrap" | "into_inner" if self.tr.dropped(output) != Dropped::Inside => {
                    let shown = self.tr.ty(output, span)?;
                    let good = if method == "into_inner" { "Some" } else { "Ok" };
                    format!("{shown}.{good}({})", self.val(args[0])?)
                }
                _ => return no(span, format!("`{name}` of what must be dropped")),
            },
            "Arc" | "Rc" if self.tr.shared_of(of).is_some() => match method {
                "ptr_eq" => {
                    let texts = self.operands(args, |cx, _, e| cx.place(e))?;
                    format!("{}.id == {}.id", atom(&texts[0]), atom(&texts[1]))
                }
                "unwrap_or_clone" => {
                    self.cloneable(self.tr.shared_of(of).unwrap(), span)?;
                    format!("rs.Arc.into_value({})", self.val(args[0])?)
                }
                "try_unwrap" | "into_inner" | "strong_count" | "weak_count" | "get_mut" | "make_mut" => {
                    return no(span, format!("`{name}`, which depends on how many owners there are"));
                }
                _ => return Ok(None),
            },
            "Deref" | "AsRef" | "Borrow"
                if matches!(method, "deref" | "as_ref" | "borrow")
                    && self.tr.shared_of(of).is_some_and(|inner| inner == output.peel_refs()) =>
            {
                self.shared_place(args[0], span)?
            }
            "AsRef" if self.tr.is_bytes_object(of) => format!("{}[..]", atom(&self.place(args[0])?)),
            "Clone" if self.tr.once_of(of).is_some() && self.tr.boxed_once(of).is_none() => {
                self.tr.ty(of, span)?;
                format!("std.cell.Cell.new({}.get())", atom(&self.place(args[0])?))
            }
            _ => return Ok(None),
        }))
    }

    /// An `Arc<T>` as an `Arc<dyn Send + Sync>`, or a `Box` as one.
    pub fn keeper(&mut self, source: ExprId, span: Span) -> R<String> {
        let from = self.et(source);
        self.tr.ty(from, span)?;
        if self.tr.dropped(from) != Dropped::Never {
            return no(span, format!("`{from}`, which must be dropped, as something that is kept alive"));
        }
        self.discard(source)?;
        Ok("()".into())
    }

    /// An `Arc<T>` as an `Arc<dyn AsRef<[u8]>>`.
    pub fn bytes_object(&mut self, source: ExprId, span: Span) -> R<String> {
        let from = self.et(source);
        self.tr.ty(from, span)?;
        if self.tr.is_shared_bytes(from) {
            return self.val(source);
        }
        let of = self.tr.shared_of(from);
        if of.is_some_and(|t| t.to_string() == "std::vec::Vec<u8>") {
            return Ok(format!("rs.Arc.into_value({})", self.val(source)?));
        }
        if self.tr.is_shared_map(from) {
            return Ok(format!("rs.SharedMap.to_vec({})", self.val(source)?));
        }
        no(span, format!("`{from}` as bytes that are shared"))
    }

    /// `Default::default` and `From::from` for the types of this module.
    pub fn shared_made(&mut self, t: Ty<'tcx>, value: Option<&str>, span: Span) -> R<Option<String>> {
        if let Some(inner) = self.tr.shared_of(t) {
            self.tr.ty(t, span)?;
            let value = match value {
                Some(value) => value.to_owned(),
                None => self.default_of(inner, span)?,
            };
            return Ok(Some(if self.tr.sole_of(t).is_some() { value } else { format!("rs.Arc.new({value})") }));
        }
        if let Some(inner) = self.tr.once_of(t) {
            self.tr.ty(t, span)?;
            if self.tr.boxed_once(t).is_some() {
                let shown = self.tr.boxed_kind(inner, span)?;
                let kept = value.map(|v| self.keep_value(v, inner, span)).transpose()?;
                return Ok(Some(match kept {
                    Some(v) => format!("rs.Once.full<{shown}>({v})"),
                    None => format!("rs.Once.new<{shown}>()"),
                }));
            }
            let shown = self.tr.ty(inner, span)?;
            let value = value.map_or(".None".to_owned(), |v| format!(".Some({v})"));
            return Ok(Some(format!("std.cell.Cell.new(Option<{shown}>{value})")));
        }
        if let Some(inner) = self.tr.lock_of(t) {
            let value = value.map_or_else(|| self.default_of(inner, span), |v| Ok(v.to_owned()))?;
            return self.lock_made(inner, &value, span).map(Some);
        }
        if self.tr.adt_is(t, "Atomic") {
            let ty::Adt(_, args) = t.kind() else { unreachable!() };
            self.tr.ty(t, span)?;
            let value = match value {
                Some(value) => value.to_owned(),
                None => self.default_of(args.type_at(0), span)?,
            };
            return Ok(Some(format!("std.sync.Atomic.new({value})")));
        }
        Ok(None)
    }

    /// What `==`, `{:?}` and `{}` of a shared pointer or a cell filled once look at.
    pub fn shared_content(&self, x: &str, t: Ty<'tcx>) -> Option<(String, Ty<'tcx>)> {
        let inner = self.tr.shared_of(t)?;
        Some((if self.tr.sole_of(t).is_some() { x.to_owned() } else { self.shared_view(x) }, inner))
    }

    // Views that outlive a change of what they came from

    /// Note that a new variable may be a view out of a reader, as in `let rest = self.cursor.remaining()`.
    pub fn note_lent(&mut self, pat: &thir::Pat<'tcx>, init: ExprId) {
        let thir::PatKind::Binding { var, .. } = &pat.kind else {
            // Blood ties the parts of a returned tuple to the reader only when that is moved.
            let mut parts = Vec::new();
            pat.walk_always(|p| {
                if let thir::PatKind::Binding { var, ty, .. } = &p.kind
                    && let ty = self.mono(*ty)
                    && ty.is_ref()
                    && !self.tr.by_value(ty.peel_refs())
                {
                    parts.push(var.0);
                }
            });
            for var in parts {
                self.note(var, init, true);
            }
            return;
        };
        let t = self.et(init);
        if !(t.is_ref() && t.ref_mutability() == Some(ty::Mutability::Not) && !self.tr.by_value(t.peel_refs())
            || self.tr.holds_view(t))
        {
            return;
        }
        self.note(var.0, init, false);
    }

    fn note(&mut self, var: rustc_hir::HirId, init: ExprId, part: bool) {
        let within = self.thir[init].span;
        let thir = self.thir.clone();
        for (id, e) in thir.exprs.iter_enumerated() {
            if let ExprKind::VarRef { id: of } | ExprKind::UpvarRef { var_hir_id: of, .. } = &e.kind
                && within.contains(e.span)
                && self.tr.holds_view(self.et(id).peel_refs())
                && let Some(text) = self.var_text(of.0)
            {
                self.lent.push((var, root(&text).to_owned(), part));
            }
            // A part of such a view.
            if let ExprKind::VarRef { id: of } = &e.kind
                && of.0 != var
                && within.contains(e.span)
            {
                let more: Vec<_> = (self.lent.iter().filter(|(from, _, _)| *from == of.0))
                    .map(|(_, reader, whole)| (var, reader.clone(), *whole || part))
                    .collect();
                self.lent.extend(more);
            }
        }
    }

    /// Whether a call changes a reader while a view out of it is still needed. In
    /// Rust the view has the lifetime of what is read. Blood takes it for a view of
    /// the reader, and only sees that they are apart if the change is written here.
    pub fn cuts_view(&mut self, args: &[ExprId], inputs: &[Ty<'tcx>], span: Span) -> bool {
        for (&arg, t) in args.iter().zip(inputs) {
            if t.ref_mutability() != Some(ty::Mutability::Mut) || !self.tr.holds_view(t.peel_refs()) {
                continue;
            }
            let Some(text) = self.root_text(arg) else { continue };
            let of = root(&text);
            if self.cutting.iter().any(|c| c == of) {
                return true;
            }
            let given = |var: rustc_hir::HirId| {
                args.iter().any(|&a| a != arg && crate::order::root(&self.thir, a) == Some(var) && !self.et(a).is_ref())
            };
            if self
                .lent
                .iter()
                .any(|(var, from, part)| !part && from == of && (self.is_used_after(*var, span) || given(*var)))
            {
                return true;
            }
        }
        false
    }

    pub fn is_used_after(&self, var: rustc_hir::HirId, span: Span) -> bool {
        self.thir.exprs.iter().any(|e| {
            matches!(&e.kind, ExprKind::VarRef { id } if id.0 == var)
                && e.span.lo() > span.hi()
                && !self.apart(span, e.span)
        })
    }

    /// A reader that is moved while a view out of it is still needed, made from its
    /// fields again: Blood moves nothing that it takes for viewed.
    pub fn made_again(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let viewed = self.lent.iter().any(|(var, from, _)| from == text && self.is_used_after(*var, span));
        if viewed && self.tr.holds_view(t) { self.remade(text, t, span) } else { Ok(None) }
    }

    pub fn remade(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if self.tr.is_copy(t) || t.is_ref() {
            return Ok(Some(text.to_owned()));
        }
        let ty::Adt(def, args) = t.kind() else { return Ok(None) };
        if !def.is_struct() || !def.did().is_local() || def.destructor(self.tr.tcx).is_some() {
            return Ok(None);
        }
        let mut fields = Vec::new();
        for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
            let of = self.tr.tcx.normalize_erasing_regions(self.tr.env(), f.ty(self.tr.tcx, args));
            let (name, _) = self.field(t, i, span)?;
            let Some(value) = self.remade(&format!("{text}.{name}"), of, span)? else { return Ok(None) };
            fields.push(format!("{name}: {value}"));
        }
        Ok(Some(format!("{} {{ {} }}", self.tr.ty(t, span)?, fields.join(", "))))
    }

    /// The slice that a call returns goes into a variable before an item of it is
    /// lent, if Blood can't copy the item.
    pub fn row(&mut self, base: String, container: Ty<'tcx>, span: Span) -> R<String> {
        match container.kind() {
            ty::Slice(item)
                if base.ends_with(')') && !self.tr.is_copy(*item) && self.tr.holds_cell(*item, &mut HashSet::new()) =>
            {
                let shown = self.tr.ty(container, span)?;
                Ok(self.temp("row", &shown, &base))
            }
            _ => Ok(base),
        }
    }

    /// The type of the variable that a place is in.
    pub fn root_type(&self, mut e: ExprId) -> Option<Ty<'tcx>> {
        loop {
            e = self.peel(e);
            e = match &self.thir[e].kind {
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::PointerCoercion { source, .. } => *source,
                ExprKind::Field { lhs, .. } => *lhs,
                ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => return Some(self.et(e)),
                _ => return None,
            }
        }
    }

    /// The text of the variable that a `&mut` argument goes into.
    pub fn root_text(&self, mut e: ExprId) -> Option<String> {
        loop {
            e = self.peel(e);
            e = match &self.thir[e].kind {
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::Field { lhs, .. } => *lhs,
                ExprKind::VarRef { id } => return self.var_text(id.0),
                ExprKind::UpvarRef { var_hir_id, .. } => return self.var_text(var_hir_id.0),
                _ => return None,
            };
        }
    }
}
