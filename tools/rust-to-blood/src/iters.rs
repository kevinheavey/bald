//! Iterators.
//!
//! An iterator expression is a `Pipe`: a source and stages, held by the
//! translator and not by the program. A consumer expands it into a loop. One
//! that is kept in a variable is `live`: its position is in Blood locals, and
//! `next` advances them.
use crate::exprs::{Clo, Cx, Target, Var, atom, braces, is_literal, split_slice, split_tuple};
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::{self, ExprId, ExprKind, PatKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

#[derive(Clone)]
pub struct Pipe<'tcx> {
    pub src: Src<'tcx>,
    pub stages: Vec<Stage<'tcx>>,
    pub item: Ty<'tcx>,
    /// The type of an item before any stage.
    pub from: Ty<'tcx>,
    pub live: bool,
}

impl Pipe<'_> {
    /// Whether it gives nothing more after its first `None`.
    pub fn is_fused(&self) -> bool {
        let source = match &self.src {
            Src::Local { .. } | Src::Fields { .. } => false,
            Src::Zip(a, b) | Src::Chain(a, b) => a.is_fused() && b.is_fused(),
            Src::Peek { inner, .. } => inner.is_fused(),
            _ => true,
        };
        source && !self.stages.iter().any(|s| matches!(s, Stage::MapWhile(..) | Stage::Scan(..)))
    }
}

#[derive(Clone)]
pub enum Src<'tcx> {
    /// `base[lo..hi]`. The items are references, or places if they are changed.
    Slice {
        base: String,
        lo: String,
        hi: String,
        back: bool,
    },
    Range {
        lo: String,
        hi: String,
        inclusive: bool,
        t: String,
        back: bool,
        open: String,
    },
    From {
        lo: String,
        t: String,
    },
    /// Pieces of `size` items. `step` is `size` for chunks and 1 for windows.
    Pieces {
        base: String,
        size: String,
        windows: bool,
        exact: bool,
        back: bool,
        at: String,
    },
    /// A vector that gives its items away.
    Owned {
        vec: String,
    },
    Chars {
        base: String,
        indices: bool,
        back: bool,
        lo: String,
        hi: String,
    },
    Maybe {
        value: String,
    },
    Repeat {
        value: String,
        left: Option<String>,
    },
    Successors {
        state: String,
        step: Clo<'tcx>,
        of: Ty<'tcx>,
    },
    Calls {
        step: Clo<'tcx>,
        /// The iterator, for a `next` that is written out.
        given: Vec<(String, Ty<'tcx>)>,
    },
    Chain(Box<Pipe<'tcx>>, Box<Pipe<'tcx>>),
    Zip(Box<Pipe<'tcx>>, Box<Pipe<'tcx>>),
    Flat(Box<Pipe<'tcx>>, Option<Clo<'tcx>>),
    Peek {
        inner: Box<Pipe<'tcx>>,
        slot: String,
    },
    /// A call that gives the next item, if there is one.
    Local {
        call: String,
    },
    /// A call that gives the ends of the next part of `base`: Blood ties a slice from a call to all that
    /// the call was given.
    Part {
        call: String,
        base: String,
    },
    /// A kept `flat_map`: the outer iterator, and the place in the inner one.
    Within(Box<Pipe<'tcx>>, Box<crate::kept_iters::Within<'tcx>>),
    /// A struct of the crate with an iterator in it, and its `next`.
    Fields {
        fields: std::rc::Rc<Vec<crate::kept_iters::Kept<'tcx>>>,
        def: rustc_hir::def_id::DefId,
        args: ty::GenericArgsRef<'tcx>,
    },
    /// The items of a hash table, whose order must not be seen.
    Table(Box<Src<'tcx>>),
}

#[derive(Clone)]
pub enum Stage<'tcx> {
    Map(Clo<'tcx>, Ty<'tcx>),
    /// A slice of this many items as an array.
    Array(u64, Ty<'tcx>),
    /// A `u64` as the `u128` it stands for.
    Wide,
    Filter(Clo<'tcx>),
    FilterMap(Clo<'tcx>, Ty<'tcx>),
    /// Counts from the variable, or down to it.
    Enumerate(String, bool),
    Skip(String),
    Take(String),
    /// The first part of a `zip`, which ends before an item that the second one lacks. No name if
    /// that is so without a count of what is left: a parallel iterator goes by the numbers of both.
    Together(String),
    /// Ends the parts of a `chain` or `flat_map` where this holds, before an item is evaluated.
    Until(String),
    TakeWhile(Clo<'tcx>, String),
    SkipWhile(Clo<'tcx>, String),
    MapWhile(Clo<'tcx>, Ty<'tcx>),
    StepBy(String, String),
    Inspect(Clo<'tcx>),
    Scan(Clo<'tcx>, String, Ty<'tcx>, Ty<'tcx>),
    Cloned,
    /// What a tree holds, as the references that Rust has.
    Lent,
    /// What the `Option`s hold that are not `None`.
    Present(Ty<'tcx>),
}

type Body<'b, 'a, 'tcx> = &'b mut dyn FnMut(&mut Cx<'a, 'tcx>, String) -> R<()>;

/// The type for a list with these items: a copy needs an owner.
fn list_of(item: &str, list: &str) -> String {
    if list.ends_with(".clone()") { format!("Vec<{item}>") } else { format!("[{item}]") }
}

/// Whether a text has these words, and not only as the start of longer ones.
pub fn has_words(text: &str, words: &str) -> bool {
    let inside = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(words)
        .any(|(at, _)| !text[..at].ends_with(inside) && !text[at + words.len()..].starts_with(inside))
}

fn is_mut(t: Ty<'_>) -> bool {
    t.ref_mutability() == Some(ty::Mutability::Mut)
}

/// The call for the piece at the other end of a `split`.
fn other_end(call: &str) -> String {
    match call.strip_prefix("rs.slice_piece_back(") {
        Some(rest) => format!("rs.slice_piece({rest}"),
        None => call.replacen("rs.slice_piece(", "rs.slice_piece_back(", 1),
    }
}

fn zero_or_empty(text: &str) -> bool {
    text.is_empty() || text == "0"
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// The iterator that an expression makes, or that a place holds.
    pub fn pipeline(&mut self, e: ExprId) -> R<Pipe<'tcx>> {
        let span = self.span(e);
        let t = self.et(e);
        let inner = self.peel(e);
        let thir = self.thir.clone();
        match &thir[inner].kind {
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => {
                if let Some(pipe) = self.pipe_place(inner) {
                    return Ok(pipe);
                }
            }
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } if self.tr.is_iterator(t.peel_refs()) => {
                // Whether it is lent to be changed can only be seen here.
                if let Some(pipe) = self.kept_slice_iter(e, t)? {
                    return Ok(pipe);
                }
                return self.pipeline(*arg);
            }
            ExprKind::Call { .. } if let Some(pipe) = self.perhaps_pipe(inner) => return Ok(pipe),
            ExprKind::Adt(_) if self.tr.keeps_iterator(t) => return self.struct_pipe(inner),
            ExprKind::Match { .. } | ExprKind::Call { .. } if let Some(part) = self.unwrapped(inner)? => {
                let crate::carried::Part::Pipe(pipe) = part else { return no(span, "an iterator") };
                return Ok(pipe);
            }
            ExprKind::Match { .. } if self.tr.two_ways(t).is_some() => return self.two_ways_pipe(e, span),
            // To a `dyn Iterator`.
            ExprKind::PointerCoercion { source, .. } if self.tr.dyn_item(t.peel_refs()).is_some() => {
                return self.pipeline(*source);
            }
            ExprKind::Adt(adt) if self.tr.is_runs(t) => {
                let [runs, offset] = &adt.fields[..] else { return no(span, "an iterator") };
                let item = self.item_of(t);
                return self.runs_pipe(runs.expr, offset.expr, item, span);
            }
            ExprKind::Block { block } => {
                let b = &thir[*block];
                self.statements(&b.stmts, b.span)?;
                let Some(tail) = b.expr else { return no(span, "an iterator") };
                return self.pipeline(tail);
            }
            ExprKind::Call { fun, args, .. } => {
                if self.tr.is_iterator(t)
                    && let Some((clo, given)) = self.called(*fun, args, span)?
                {
                    return self.apply_with(&clo, given, span, |cx, body| cx.pipeline(body));
                }
                if let Some(pipe) = self.pipe_call(*fun, args, t, span)? {
                    return Ok(pipe);
                }
                if self.tr.stored_iterator(t) && !t.is_ref() {
                    let value = self.val(inner)?;
                    let item = self.item_of(t);
                    let shown = self.tr.ty(item, span)?;
                    let vec = self.temp("items", &format!("Vec<{shown}>"), &format!("rs.IntoIter.rest({value})"));
                    return Ok(Pipe { src: Src::Owned { vec }, stages: Vec::new(), item, from: item, live: false });
                }
                if self.tr.is_iterator(t) {
                    let name = match self.et(*fun).kind() {
                        ty::FnDef(def, _) => self.std_name(*def),
                        _ => "a function value".into(),
                    };
                    return no(span, format!("the iterator `{name}`"));
                }
            }
            _ => {}
        }
        self.into_pipe(e)
    }

    /// The call and `N` of `x.as_chunks::<N>().0`.
    pub fn chunk_groups(&self, e: ExprId) -> Option<(ExprId, u64)> {
        let mut e = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[e].kind {
            e = self.peel(*arg);
        }
        let ExprKind::Field { lhs, name, .. } = &self.thir[e].kind else { return None };
        if name.as_usize() != 0 { None } else { self.chunk_call(*lhs) }
    }

    /// `x.as_chunks::<N>()`: the slice and `N`.
    pub fn chunk_call(&self, e: ExprId) -> Option<(ExprId, u64)> {
        let ExprKind::Call { fun, args, .. } = &self.thir[self.peel(e)].kind else { return None };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return None };
        let name = self.std_name(def);
        if name != "slice::as_chunks" && name != "slice::as_chunks_mut" {
            return None;
        }
        let n = generic.no_bound_vars()?.iter().find_map(|a| a.as_const())?;
        Some((args[0], n.try_to_target_usize(self.tr.tcx)?))
    }

    /// The groups of `as_chunks`, which are arrays.
    pub fn chunks(&mut self, slice: ExprId, size: u64, span: Span) -> R<Pipe<'tcx>> {
        let tcx = self.tr.tcx;
        let t = self.et(slice);
        let Some(item) = t.peel_refs().builtin_index() else { return no(span, "`as_chunks`") };
        let mutable = is_mut(t);
        let base = if mutable {
            let place = self.mut_place(slice)?;
            self.settled_place(&place)?
        } else {
            self.steady(slice)?
        };
        Ok(self.chunk_pipe(base, item, size, mutable, tcx))
    }

    /// The items of a place, to be changed. Blood changes no item of a slice of a slice.
    /// The items of the list in `option.iter_mut()`, which is taken out for as long as they are changed.
    fn items_inside(&mut self, e: ExprId, span: Span) -> R<Option<Src<'tcx>>> {
        let Some((name, args)) = self.lookup_call(e) else { return Ok(None) };
        let list = crate::models::generic_first(self.et(args[0]).peel_refs());
        if name != "Option::iter_mut" || !self.tr.adt_is(list, "Vec") {
            return Ok(None);
        }
        if self.tr.dropped(list) != crate::host::Dropped::Never {
            return no(span, format!("`iter_mut` on an `Option` of `{list}`"));
        }
        let place = self.mut_place(args[0])?;
        let place = self.settled_place(&place)?;
        if place.contains('[') {
            return no(span, "`iter_mut` on an `Option` in a list");
        }
        let there = self.temp("there", "bool", &format!("{place} is .Some(_)"));
        let shown = self.tr.ty(list, span)?;
        let items = self.temp("items", &shown, &format!("match move {place} {{\n.Some(v) => move v\n.None => []\n}}"));
        let back = format!("{place} = if {there} {{ .Some(move {items}) }} else {{ .None }}");
        self.found_in.insert(back.clone(), vec![place]);
        self.keep_lent(back);
        self.mut_items(&items).map(Some)
    }

    fn mut_items(&mut self, place: &str) -> R<Src<'tcx>> {
        let base = self.settled_place(place)?;
        let (base, lo, hi) = match crate::exprs::split_slice(&base) {
            Some((base, lo, hi)) => {
                let lo = if lo.is_empty() { "0".to_owned() } else { lo };
                let hi = if hi.is_empty() { self.temp("end", "u64", &format!("{base}.len()")) } else { hi };
                self.push(format!("rs.check_range({lo}, {hi}, {base}.len())"));
                (base, lo, hi)
            }
            None => (base, String::new(), String::new()),
        };
        Ok(Src::Slice { base, lo, hi, back: false })
    }

    pub fn chunk_pipe(
        &self,
        base: String,
        item: Ty<'tcx>,
        size: u64,
        mutable: bool,
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
    ) -> Pipe<'tcx> {
        let group = Ty::new_array(tcx, item, size);
        let part = Ty::new_slice(tcx, item);
        let mutability = if mutable { ty::Mutability::Mut } else { ty::Mutability::Not };
        let of = |t| Ty::new_ref(tcx, tcx.lifetimes.re_erased, t, mutability);
        let src =
            Src::Pieces { base, size: size.to_string(), windows: false, exact: true, back: false, at: String::new() };
        // A piece of a slice that is only read becomes an array of its own.
        let stages = if mutable { Vec::new() } else { vec![Stage::Array(size, of(group))] };
        Pipe { src, stages, item: of(group), from: of(part), live: false }
    }

    /// The live iterator in a variable.
    pub fn pipe_place(&mut self, e: ExprId) -> Option<Pipe<'tcx>> {
        let id = match &self.thir[self.peel(e)].kind {
            ExprKind::VarRef { id } => id.0,
            ExprKind::UpvarRef { var_hir_id, .. } => var_hir_id.0,
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => return self.pipe_place(*arg),
            ExprKind::Field { lhs, name, .. } => {
                let (lhs, name) = (*lhs, name.as_usize());
                return match self.kept_field(lhs, name)? {
                    crate::kept_iters::Kept::Pipe(pipe) => Some(pipe),
                    crate::kept_iters::Kept::Place(_) => None,
                };
            }
            _ => return None,
        };
        match self.vars.get(&id) {
            Some(Var::Pipe(pipe)) => Some(pipe.clone()),
            _ => None,
        }
    }

    /// An iterator over a slice that is kept in a value: its position is there.
    fn kept_slice_iter(&mut self, e: ExprId, t: Ty<'tcx>) -> R<Option<Pipe<'tcx>>> {
        let mut inner = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = self.thir[inner].kind {
            inner = self.peel(arg);
        }
        let kept = self.tr.kept_iter(t.peel_refs())
            && matches!(
                self.thir[inner].kind,
                ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } | ExprKind::Field { .. }
            )
            && self.pipe_place(inner).is_none();
        if !kept {
            return Ok(None);
        }
        let mut place = if is_mut(t) { self.mut_place(e)? } else { self.place(inner)? };
        if !is_mut(t) && self.changes_later(inner, &place) {
            let shown = self.tr.ty(t.peel_refs(), self.span(e))?;
            place = self.temp("items", &shown, &place);
        }
        let item = self.item_of(t.peel_refs());
        let (lo, hi) = (format!("{place}.from"), format!("{place}.to"));
        let src = Src::Slice { base: format!("{place}.items"), lo, hi, back: false };
        Ok(Some(Pipe { src, stages: Vec::new(), item, from: item, live: is_mut(t) }))
    }

    /// A `slice::Iter` that a value keeps.
    pub fn slice_iter_value(&mut self, e: ExprId, span: Span) -> R<String> {
        let pipe = self.pipeline(e)?;
        // What is kept gives copies of the items by its type.
        let whole = pipe.stages.iter().all(|s| matches!(s, Stage::Cloned));
        if whole && matches!(pipe.src, Src::Maybe { .. }) && self.tr.adt_is(self.et(e), "Empty") {
            return Ok("rs.SliceIter { items: [], from: 0, to: 0 }".into());
        }
        let (Src::Slice { base, lo, hi, back: false }, true) = (&pipe.src, whole) else {
            return no(span, "this iterator as a value");
        };
        let lo = if zero_or_empty(lo) { "0".to_owned() } else { lo.clone() };
        let hi = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
        Ok(format!("rs.SliceIter {{ items: {base}, from: {lo}, to: {hi} }}"))
    }

    /// `IntoIterator::into_iter`
    pub fn into_pipe(&mut self, e: ExprId) -> R<Pipe<'tcx>> {
        let span = self.span(e);
        let t = self.et(e);
        if let Some(pipe) = self.joined_list(e)? {
            return Ok(pipe);
        }
        if let Some(pipe) = self.lent_list_pipe(e) {
            return Ok(pipe);
        }
        if let Some((call, size)) = self.chunk_groups(e) {
            return self.chunks(call, size, span);
        }
        if let Some(pipe) = self.pipe_place(e) {
            return Ok(pipe);
        }
        if let Some(pipe) = self.kept_slice_iter(e, t)? {
            return Ok(pipe);
        }
        if let Some(crate::carried::Part::Pipe(pipe)) = self.unwrapped(e)? {
            return Ok(pipe);
        }
        let from = self.tr.adt_is(t, "RangeFrom") && matches!(self.thir[self.peel(e)].kind, ExprKind::Adt(_));
        if self.tr.is_iterator(t) && !from {
            let inner = self.peel(e);
            if !matches!(
                self.thir[inner].kind,
                ExprKind::Call { .. }
                    | ExprKind::Adt(_)
                    | ExprKind::Block { .. }
                    | ExprKind::VarRef { .. }
                    | ExprKind::UpvarRef { .. }
                    | ExprKind::Borrow { .. }
                    | ExprKind::Deref { .. }
            ) || matches!(self.thir[inner].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. })
                && self.pipe_place(inner).is_none()
            {
                if self.tr.stored_iterator(t.peel_refs()) {
                    let place = self.place(inner)?;
                    let place = if self.is_path(&place) {
                        place
                    } else {
                        let shown = self.tr.ty(t.peel_refs(), span)?;
                        self.temp("iter", &shown, &place)
                    };
                    let item = self.item_of(t);
                    let src = Src::Local { call: format!("rs.IntoIter.next(mut {place})") };
                    return Ok(Pipe { src, stages: Vec::new(), item, from: item, live: true });
                }
                return no(span, format!("an iterator of type `{t}` here"));
            }
            return self.pipeline(e);
        }
        if let Some(pipe) = self.stored_texts(e, span)? {
            return Ok(pipe);
        }
        let of = t.peel_refs();
        let tcx = self.tr.tcx;
        let slice = |item, base| Pipe {
            src: Src::Slice { base, lo: String::new(), hi: String::new(), back: false },
            stages: Vec::new(),
            item,
            from: item,
            live: false,
        };
        if let ty::Slice(item) | ty::Array(item, _) = of.kind() {
            let item = *item;
            if is_mut(t) {
                let place = self.mut_place(e)?;
                let mut pipe = slice(Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, item), String::new());
                pipe.src = self.mut_items(&place)?;
                return Ok(pipe);
            }
            if t.is_ref() {
                let place = self.steady(e)?;
                return Ok(slice(Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, item), place));
            }
            if self.tr.is_copy(item) {
                let place = self.taken_list(e)?;
                return Ok(slice(item, place));
            }
            let value = self.val(e)?;
            let shown = self.tr.ty(item, span)?;
            let shown = if value.starts_with('[') { format!("Vec<{shown}>") } else { self.tr.ty(of, span)? };
            let vec = self.temp("items", &shown, &value);
            return Ok(Pipe { src: Src::Owned { vec }, stages: Vec::new(), item, from: item, live: false });
        }
        if let Some(pipe) = self.collection_items(e, t, span)? {
            return Ok(pipe);
        }
        let ty::Adt(def, args) = of.kind() else { return no(span, format!("iterating over `{t}`")) };
        let path = self.tr.path(def.did());
        let with = |src, item| Pipe { src, stages: Vec::new(), item, from: item, live: false };
        match path.as_str() {
            "std::vec::Vec" | "std::boxed::Box" => {
                let of = args.type_at(0);
                let item = of.builtin_index().filter(|_| path.ends_with("Box")).unwrap_or(of);
                if is_mut(t) {
                    let place = self.mut_place(e)?;
                    return Ok(slice(Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, item), place));
                }
                if t.is_ref() {
                    let place = self.steady(e)?;
                    return Ok(slice(Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, item), place));
                }
                if self.tr.is_copy(item) {
                    let place = self.taken_list(e)?;
                    return Ok(slice(item, place));
                }
                let value = self.val(e)?;
                let shown = self.tr.ty(t, span)?;
                let vec = self.temp("items", &shown, &value);
                Ok(with(Src::Owned { vec }, item))
            }
            "std::ops::Range" | "std::ops::RangeInclusive" => {
                let item = args.type_at(0);
                if let Some(pipe) = self.wide_range(e, item) {
                    return Ok(pipe);
                }
                let shown = self.int_name(item).ok_or((span, format!("a range of `{item}`")))?;
                let inclusive = path.ends_with("Inclusive");
                let inner = self.peel(e);
                let gap = "a range of `char` that may include the surrogates, which Rust leaves out";
                if is_mut(t) || self.is_place(inner) {
                    if item.is_char() {
                        return no(span, gap);
                    }
                    // A range in a variable is its own state.
                    let place = if is_mut(t) { self.mut_place(e)? } else { self.place(inner)? };
                    let open = format!("{place}.open");
                    let src = Src::Range {
                        lo: format!("{place}.start"),
                        hi: format!("{place}.end"),
                        inclusive,
                        t: shown,
                        back: false,
                        open,
                    };
                    return Ok(Pipe { src, stages: Vec::new(), item, from: item, live: true });
                }
                let (mut lo, mut hi) = self.range_ends(e, span)?;
                for end in [&mut lo, &mut hi] {
                    // It is used for the length too.
                    if end.contains("move ") {
                        *end = self.temp("end", &shown, end);
                    }
                }
                if item.is_char() && !crate::gaps::same_side(&lo, &hi) {
                    return no(span, gap);
                }
                Ok(with(Src::Range { lo, hi, inclusive, t: shown, back: false, open: String::new() }, item))
            }
            "std::ops::RangeFrom" => {
                let item = args.type_at(0);
                let shown = self.int_name(item).ok_or((span, format!("a range of `{item}`")))?;
                let ExprKind::Adt(adt) = &self.thir.clone()[self.peel(e)].kind else {
                    return no(span, "a range in a variable");
                };
                let lo = unsuffixed(&self.val(adt.fields[0].expr)?);
                Ok(with(Src::From { lo, t: shown }, item))
            }
            "std::option::Option" => {
                let item = args.type_at(0);
                let value = if t.is_ref() { self.place(e)? } else { self.val(e)? };
                let item = if t.is_ref() {
                    Ty::new_ref(tcx, tcx.lifetimes.re_erased, item, t.ref_mutability().unwrap())
                } else {
                    item
                };
                if is_mut(item) {
                    return no(span, "iterating over `&mut Option`");
                }
                Ok(with(Src::Maybe { value }, item))
            }
            "std::result::Result" if !t.is_ref() => {
                let value = self.val(e)?;
                Ok(with(Src::Maybe { value: format!("std.Result.ok({value})") }, args.type_at(0)))
            }
            _ if def.did().is_local() => self.local_iterator(e, span),
            _ => no(span, format!("iterating over `{t}`")),
        }
    }

    /// `0..n` of `u128`, if both ends are written out and fit a `u64`.
    fn wide_range(&self, e: ExprId, item: Ty<'tcx>) -> Option<Pipe<'tcx>> {
        if item != self.tr.tcx.types.u128 {
            return None;
        }
        let ExprKind::Adt(adt) = &self.thir[self.peel(e)].kind else { return None };
        let mut ends = adt.fields.iter().map(|f| match &self.thir[self.peel(f.expr)].kind {
            ExprKind::Literal { lit, neg: false } => match lit.node {
                rustc_ast::LitKind::Int(n, _) => u64::try_from(n.get()).ok(),
                _ => None,
            },
            _ => None,
        });
        let (Some(Some(lo)), Some(Some(hi)), None) = (ends.next(), ends.next(), ends.next()) else { return None };
        let (lo, hi) = (lo.to_string(), hi.to_string());
        let src = Src::Range { lo, hi, inclusive: false, t: "u64".into(), back: false, open: String::new() };
        Some(Pipe { src, stages: vec![Stage::Wide], item, from: item, live: false })
    }

    /// A place for an expression that is read more than once.
    pub fn steady(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let text = self.place(e)?;
        if self.is_path(&text) || text.ends_with("..]") {
            return Ok(text);
        }
        let mut t = self.et(e);
        while let ty::Ref(_, inner, _) = t.kind() {
            if matches!(inner.kind(), ty::Slice(_) | ty::Str | ty::Ref(..)) || self.is_overloaded_place(e) {
                break;
            }
            // A borrowed temporary is kept as itself.
            t = *inner;
        }
        if t.is_ref() && t.peel_refs().is_str() {
            let mut of = self.peel(e);
            while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = self.thir[of].kind {
                of = self.peel(arg);
            }
            if let ExprKind::Call { fun, args, .. } = &self.thir[of].kind
                && let ty::FnDef(def, _) = self.et(*fun).kind()
                && self.tr.path(*def) == "std::ops::Deref::deref"
                && let owner = self.borrowed_arg(args[0])
                && self.tr.adt_is(self.et(owner), "String")
                && !self.is_place(owner)
            {
                t = self.et(owner);
            }
        }
        let shown = self.tr.ty(t, span)?;
        // `x?.as_deref()`, where `x` has a reference.
        let mut of = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = self.thir[of].kind {
            of = self.peel(arg);
        }
        let asked = self.et(of).is_ref() && text.starts_with("match ");
        let shown = match shown.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            Some(item) if t.is_ref() => {
                // What a box holds is a `Vec`.
                if text.strip_suffix(".view()").is_some_and(|x| self.is_path(x)) {
                    return Ok(self.temp("items", &shown, &format!("{text}[..]")));
                }
                list_of(item, &text)
            }
            // A part of what a box holds, or a match whose arms are views.
            _ if !t.is_ref()
                && !self.tr.is_copy(t)
                && (asked || text.contains(".view().") || text.contains("rs.panic<view ")) =>
            {
                format!("view {shown}")
            }
            _ => shown,
        };
        Ok(self.temp("items", &shown, &text))
    }

    fn local_iterator(&mut self, e: ExprId, span: Span) -> R<Pipe<'tcx>> {
        let t = self.et(e);
        let of = t.peel_refs();
        let tcx = self.tr.tcx;
        let next = tcx.lang_items().next_fn().unwrap();
        let (def, args) = match self.resolve(next, tcx.mk_args(&[of.into()]), span) {
            Ok(found) if found.0.is_local() => found,
            _ => {
                // `into_iter` of its own, with an iterator that is translated in place.
                let into = tcx.lang_items().into_iter_fn().unwrap();
                let (def, args) = self.resolve(into, tcx.mk_args(&[t.into()]), span)?;
                if !def.is_local() {
                    return no(span, format!("iterating over `{t}`"));
                }
                return self.expand_call(def, args, &[e], span, |cx, body| cx.pipeline(body));
            }
        };
        let sig = self.tr.signature(def, args);
        let ty::Adt(_, out) = sig.output().kind() else { return no(span, "`next`") };
        let item = out.type_at(0);
        let place = if self.is_place(self.peel(e)) || is_mut(t) {
            self.mut_place_or_place(e)?
        } else {
            let value = self.val(e)?;
            let shown = self.tr.ty(of, span)?;
            self.temp("iter", &shown, &value)
        };
        if self.in_lazy || (self.tr.moves_lent(def) || self.tr.copies_text(def)) && !self.tr.recurs(def) {
            let given = vec![(place, sig.inputs()[0])];
            let src = Src::Calls { step: Clo::Item { def, args }, given };
            return Ok(Pipe { src, stages: Vec::new(), item, from: item, live: true });
        }
        let next = self.tr.lone_instance(def, args, span)?;
        self.calls.insert(next.clone());
        Ok(Pipe {
            src: Src::Local { call: format!("{next}(mut {place})") },
            stages: Vec::new(),
            item,
            from: item,
            live: true,
        })
    }

    /// The pieces between what a closure finds.
    fn pieces(&mut self, next: &str, base: &str, limit: &str, clo: &str, item: Ty<'tcx>) -> Pipe<'tcx> {
        let state = self.temp("pieces", "rs.Pieces", &format!("rs.Pieces {{ from: 0, left: {limit} }}"));
        let call = format!("rs.{next}(mut {state}, {base}, {clo})");
        let src = if next == "text_piece" { Src::Local { call } } else { Src::Part { call, base: base.to_owned() } };
        Pipe { src, stages: Vec::new(), item, from: item, live: true }
    }

    fn mut_place_or_place(&mut self, e: ExprId) -> R<String> {
        if self.et(e).is_ref() { self.mut_place(e) } else { self.place(e) }
    }

    /// The ends of a range expression as they are written.
    fn range_ends(&mut self, e: ExprId, span: Span) -> R<(String, String)> {
        let inner = self.peel(e);
        let ids: Vec<_> = match &self.thir.clone()[inner].kind {
            ExprKind::Adt(adt) => adt.fields.iter().map(|f| f.expr).collect(),
            ExprKind::Call { args, fun, .. } if matches!(self.et(*fun).kind(), ty::FnDef(def, _) if self.std_name(*def) == "RangeInclusive::new") => {
                args.to_vec()
            }
            _ => {
                let t = self.et(e);
                let shown = self.tr.ty(t, span)?;
                let value = self.val(e)?;
                let name = self.temp("range", &shown, &value);
                return Ok((format!("{name}.start"), format!("{name}.end")));
            }
        };
        let texts = self.operands(&ids, |cx, _, e| cx.val(e))?;
        Ok((unsuffixed(&texts[0]), unsuffixed(&texts[1])))
    }

    fn pipe_call(&mut self, fun: ExprId, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<Pipe<'tcx>>> {
        let ty::FnDef(def, generic) = *self.et(fun).kind() else { return Ok(None) };
        let generic = generic.no_bound_vars().unwrap();
        let (found, found_args) = self.resolve(def, generic, span)?;
        if found.is_local() {
            if !self.tr.is_iterator(t) || self.tr.stored_iterator(t) {
                return Ok(None);
            }
            return self.expand_call(found, found_args, args, span, |cx, body| cx.pipeline(body)).map(Some);
        }
        let name = self.std_name(def);
        let tcx = self.tr.tcx;
        let item = self.item_of(t);
        if let Some(pipe) = self.rayon_pipe(&name, args, item, span)? {
            return Ok(Some(pipe));
        }
        let name = crate::parallel::serial_name(&name);
        if let Some(pipe) = self.gap_pipe(&name, args, item)? {
            return Ok(Some(pipe));
        }
        if let Some(pipe) = self.collection_pipe(&name, args, item, span)? {
            return Ok(Some(pipe));
        }
        let with = |src| Pipe { src, stages: Vec::new(), item, from: item, live: false };
        let slice = |base| with(Src::Slice { base, lo: String::new(), hi: String::new(), back: false });
        Ok(Some(match name.as_str() {
            "Error::chain" => self.error_chain(args[0], item)?,
            "Path::components" | "Path::ancestors" => self.path_parts(&name, args, item)?.unwrap(),
            "Iterator::by_ref" if self.lent_last(args[0], span) => {
                // What it leaves can't be seen, so it can give everything at once.
                let kept = self.mut_place(args[0])?;
                let shown = self.tr.ty(item, span)?;
                with(Src::Owned {
                    vec: self.temp("items", &format!("Vec<{shown}>"), &format!("rs.IntoIter.rest(move {kept})")),
                })
            }
            "IntoIterator::into_iter" | "Iterator::by_ref" => self.into_pipe(args[0])?,
            "slice::iter" | "slice::iter_mut" if self.chunk_groups(args[0]).is_some() => {
                let (call, size) = self.chunk_groups(args[0]).unwrap();
                self.chunks(call, size, span)?
            }
            "slice::iter" | "Vec::iter" if self.pipe_place(args[0]).is_none_or(|pipe| pipe.live) => {
                let base = self.steady(args[0])?;
                let of = self.et(self.uncoerced(args[0])).peel_refs();
                match of.builtin_index() {
                    // A view of an array has no `len()`.
                    Some(one) if of.is_array() && self.is_view(&base) => {
                        let shown = self.tr.ty(one, span)?;
                        slice(self.temp("items", &format!("[{shown}]"), &format!("{base}[..]")))
                    }
                    _ => slice(base),
                }
            }
            "slice::iter" | "slice::iter_mut" if self.pipe_place(args[0]).is_some_and(|pipe| !pipe.live) => {
                self.pipe_place(args[0]).unwrap()
            }
            "slice::iter_mut" => {
                let place = self.mut_place(args[0])?;
                with(self.mut_items(&place)?)
            }
            "str::bytes" | "slice::escape_ascii" if name == "str::bytes" => {
                let text = self.steady(args[0])?;
                slice(format!("rs.bytes({text})"))
            }
            "str::encode_utf16" => {
                let text = self.steady(args[0])?;
                slice(self.temp("units", "Vec<u16>", &format!("std.utf16.utf8_to_utf16({text})")))
            }
            "str::match_indices" => {
                let ty::Tuple(_) = item.kind() else { return no(span, "`match_indices`") };
                let text = self.steady(args[0])?;
                let needle = self.et(args[1]).peel_refs();
                if !needle.is_str() && !needle.is_char() && !self.tr.adt_is(needle, "String") {
                    return no(span, format!("`match_indices` of `{needle}`"));
                }
                let is_char = needle.is_char();
                let needle = self.view(args[1])?;
                let needle = if is_char { format!("std.text.from_scalar({needle})") } else { needle };
                let vec = self.temp("found", "Vec<(u64, view str)>", &format!("rs.match_indices({text}, {needle})"));
                with(Src::Owned { vec })
            }
            // Blood has it as two lists, of which one is reversed.
            "VecDeque::iter" => return no(span, "iterating over a `VecDeque`"),
            "slice::chunks" | "slice::chunks_exact" | "slice::windows" | "slice::rchunks" | "slice::rchunks_exact" => {
                if name == "slice::rchunks" {
                    return no(span, "`rchunks`");
                }
                let base = self.steady(args[0])?;
                let size = self.val(args[1])?;
                let size = if is_literal(&size) { unsuffixed(&size) } else { self.temp("size", "u64", &size) };
                if !is_literal(&size) {
                    let what = if name == "slice::windows" {
                        "window size must be non-zero"
                    } else {
                        "chunk size must be non-zero"
                    };
                    self.push(format!("if {size} == 0 {{ rs.panic<()>(\"{what}\") }}"));
                }
                let back = name == "slice::rchunks_exact";
                // What is left over is at the start.
                let base = if back { format!("{base}[{base}.len() % {size}..]") } else { base };
                with(Src::Pieces {
                    base,
                    size,
                    windows: name == "slice::windows",
                    exact: name.ends_with("chunks_exact"),
                    back,
                    at: String::new(),
                })
            }
            "Option::iter" => {
                let value = self.place(args[0])?;
                with(Src::Maybe { value })
            }
            "Vec::drain" => {
                let vec = self.mut_place(args[0])?;
                let range = self.et(args[1]);
                if !self.tr.adt_is(range, "RangeFull") {
                    let (lo, hi) = self.bounds(args[1], span)?;
                    let lo = if lo.is_empty() { "0".to_owned() } else { lo };
                    let hi = if hi.is_empty() { format!("{vec}.len()") } else { hi };
                    let shown = self.tr.ty(item, span)?;
                    let vec =
                        self.temp("drained", &format!("Vec<{shown}>"), &format!("rs.drain(mut {vec}, {lo}, {hi})"));
                    return Ok(Some(with(Src::Owned { vec })));
                }
                let shown = self.tr.ty(item, span)?;
                let vec = self.temp("drained", &format!("Vec<{shown}>"), &format!("std.mem.replace(mut {vec}, [])"));
                with(Src::Owned { vec })
            }
            "str::chars" | "str::char_indices" => {
                let base = self.steady(args[0])?;
                with(Src::Chars {
                    base,
                    indices: name.ends_with("indices"),
                    back: false,
                    lo: String::new(),
                    hi: String::new(),
                })
            }
            "str::lines" | "str::split_whitespace" | "str::split_ascii_whitespace" => {
                let base = self.steady(args[0])?;
                let make = text_parts(&name).unwrap();
                slice(self.temp("parts", "Vec<view str>", &format!("{make}({base})")))
            }
            "str::split"
            | "str::splitn"
            | "str::rsplit"
            | "str::rsplitn"
            | "str::split_terminator"
            | "str::split_inclusive" => {
                let base = self.steady(args[0])?;
                let kind = name.strip_prefix("str::").unwrap();
                let limited = kind.ends_with('n');
                let limit = if limited { Some(self.val(args[1])?) } else { None };
                let pattern = args[if limited { 2 } else { 1 }];
                let limit = limit.map(|n| if crate::effects::calls(&n) { self.temp("count", "u64", &n) } else { n });
                if self.is_function(pattern) {
                    // The closure runs only as far as the pieces are asked for.
                    if !matches!(kind, "split" | "splitn") {
                        return no(span, format!("`{kind}` by a closure"));
                    }
                    let limit = limit.map_or("std.u64.MAX".into(), |l| unsuffixed(&l));
                    let clo = self.closure_arg_text(pattern)?;
                    return Ok(Some(self.pieces("text_piece", &base, &limit, &clo, item)));
                }
                let text = self.split_text(kind, &base, limit, pattern, span)?;
                slice(self.temp("parts", "Vec<view str>", &text))
            }
            "slice::chunk_by" => {
                let base = self.steady(args[0])?;
                let clo = self.closure_arg_text(args[1])?;
                return Ok(Some(self.pieces("slice_group", &base, "0", &clo, item)));
            }
            "slice::split" | "slice::rsplit" => {
                let base = self.steady(args[0])?;
                let clo = self.closure_arg_text(args[1])?;
                let next = if name == "slice::rsplit" { "slice_piece_back" } else { "slice_piece" };
                return Ok(Some(self.pieces(next, &base, &format!("{base}.len()"), &clo, item)));
            }
            "iter::once" => {
                let value = self.val(args[0])?;
                with(Src::Maybe { value: format!(".Some({value})") })
            }
            "iter::empty" => with(Src::Maybe { value: ".None".into() }),
            "iter::repeat_n" | "iter::repeat" => {
                if !self.tr.is_copy(item) {
                    return no(span, "repeating a value that is not `Copy`");
                }
                let value = self.val(args[0])?;
                let shown = self.tr.ty(item, span)?;
                let value = if is_literal(&value) { value } else { self.temp("value", &shown, &value) };
                let left = match args.get(1) {
                    Some(n) => {
                        let left = self.val(*n)?;
                        Some(if crate::effects::calls(&left) { self.temp("count", "u64", &left) } else { left })
                    }
                    None => None,
                };
                with(Src::Repeat { value, left })
            }
            "iter::successors" => {
                let first = self.val(args[0])?;
                let shown = self.tr.ty(item, span)?;
                let state = self.temp("next", &format!("Option<{shown}>"), &first);
                if !self.tr.is_copy(item) {
                    return no(span, "`successors` of values that are not `Copy`");
                }
                let step = self.closure_of(args[1])?;
                Pipe { live: true, ..with(Src::Successors { state, step, of: item }) }
            }
            "iter::from_fn" => {
                let step = self.closure_of(args[0])?;
                with(Src::Calls { step, given: Vec::new() })
            }
            "iter::zip" => self.zip(args[0], args[1], item)?,
            "Iterator::rev" if self.lookup_call(args[0]).is_some_and(|(name, _)| name == "slice::chunk_by") => {
                // Its groups are found from the front, which only shows if the closure acts.
                let (_, of) = self.lookup_call(args[0]).unwrap();
                let clo = self.closure_of(of[1])?;
                if self.closure_acts(&clo) {
                    return no(span, "reversing a `chunk_by` whose closure may do more than give a value");
                }
                let pipe = self.pipeline(args[0])?;
                let shown = self.tr.ty(item, span)?;
                let runs = self.temp("runs", &format!("Vec<{shown}>"), "[]");
                self.each(pipe, Vec::new(), None, "run", span, &mut |cx, x| {
                    cx.push(format!("{runs}.push({x})"));
                    Ok(())
                })?;
                with(Src::Slice { base: runs, lo: String::new(), hi: String::new(), back: true })
            }
            "Iterator::rev" => {
                let pipe = self.pipeline(args[0])?;
                self.reversed(pipe, span)?
            }
            "env::args_os" | "env::vars_os" | "env::split_paths" => self.host_items(&name, args, item, span)?,
            "env::args" => {
                self.needs.insert("std.sys.Env");
                let vec = self.temp("args", "Vec<str>", "rs.args()");
                with(Src::Owned { vec })
            }
            _ => match name.strip_prefix("Iterator::") {
                Some(method) => match self.adapter(method, args, item, span)? {
                    Some(pipe) => pipe,
                    None => return Ok(None),
                },
                None => {
                    if self.tr.is_iterator(t) && !self.tr.stored_iterator(t) {
                        return no(span, format!("the iterator `{name}`"));
                    }
                    let _ = tcx;
                    return Ok(None);
                }
            },
        }))
    }

    pub fn item_of(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        let tcx = self.tr.tcx;
        let of = if is_mut(t) { t.peel_refs() } else { t };
        if let Some(item) = self.tr.parallel_item(of) {
            return item;
        }
        let Some(trait_id) = tcx.get_diagnostic_item(rustc_span::sym::Iterator) else { return t };
        let item = tcx.associated_items(trait_id).in_definition_order().find(|i| !i.is_fn()).unwrap().def_id;
        let projected = Ty::new_projection(tcx, ty::IsRigid::No, item, [of]);
        tcx.try_normalize_erasing_regions(self.tr.env(), ty::Unnormalized::new_wip(projected)).unwrap_or(t)
    }

    /// Whether a kept iterator of references is lent here for the last time.
    fn lent_last(&mut self, e: ExprId, span: Span) -> bool {
        let ExprKind::Borrow { arg, .. } = &self.thir[self.peel(e)].kind else { return false };
        let arg = self.peel(*arg);
        let ExprKind::VarRef { id: var } = self.thir[arg].kind else { return false };
        let t = self.et(arg);
        !t.is_ref()
            && self.tr.stored_iterator(t)
            && self.item_of(t).is_ref()
            && !is_mut(self.item_of(t))
            && self.pipe_place(arg).is_none()
            && self.loops.is_empty()
            && !self.is_used_after(var.0, span)
    }

    /// Whether it shows that a `zip` evaluates one more of its first part before the second one ends.
    /// In Rust `for` does, and `collect` and `sum` don't if both lengths are known.
    fn zip_acts(&mut self, pipe: &Pipe<'tcx>) -> bool {
        match &pipe.src {
            Src::Zip(a, b) => {
                let first = match a.stages.last() {
                    // Rust reads these by position, whatever uses them.
                    Some(Stage::Together(left)) if !left.is_empty() => false,
                    Some(Stage::Together(_)) => self.items_act(a, false),
                    _ => self.items_act(a, true),
                };
                first || self.zip_acts(b)
            }
            Src::Chain(a, b) => self.zip_acts(a) || self.zip_acts(b),
            Src::Peek { inner, .. } | Src::Flat(inner, _) => self.zip_acts(inner),
            _ => false,
        }
    }

    /// Whether a closure that gives the items of an iterator changes something or, if that is asked, can panic.
    pub fn items_act(&mut self, pipe: &Pipe<'tcx>, panics: bool) -> bool {
        pipe.stages.iter().any(|s| match s {
            Stage::Map(clo, _) | Stage::Inspect(clo) => self.closure_acts(clo) || panics && self.closure_can_panic(clo),
            _ => false,
        }) || match &pipe.src {
            Src::Zip(a, b) | Src::Chain(a, b) => self.items_act(a, panics) || self.items_act(b, panics),
            Src::Peek { inner, .. } | Src::Flat(inner, _) => self.items_act(inner, panics),
            _ => false,
        }
    }

    /// Whether asking for an item changes something or can panic, also where that gives none.
    fn looks(&mut self, pipe: &Pipe<'tcx>) -> bool {
        self.items_act(pipe, true)
            || pipe.stages.iter().any(|s| match s {
                Stage::Filter(clo)
                | Stage::FilterMap(clo, _)
                | Stage::TakeWhile(clo, _)
                | Stage::SkipWhile(clo, _)
                | Stage::MapWhile(clo, _)
                | Stage::Scan(clo, ..) => self.closure_acts(clo) || self.closure_can_panic(clo),
                _ => false,
            })
            || match &pipe.src {
                Src::Zip(a, b) | Src::Chain(a, b) => self.looks(a) || self.looks(b),
                Src::Peek { inner, .. } => self.looks(inner),
                Src::Flat(..) => true,
                _ => false,
            }
    }

    /// Whether `next` can still evaluate items of the first part of a `zip` after the second one ended.
    fn goes_on(&mut self, pipe: &Pipe<'tcx>) -> bool {
        match &pipe.src {
            Src::Zip(a, b) => self.looks(a) || self.goes_on(a) || self.goes_on(b),
            Src::Chain(a, b) => self.goes_on(a) || self.goes_on(b),
            Src::Peek { inner, .. } | Src::Flat(inner, _) => self.goes_on(inner),
            _ => false,
        }
    }

    fn zip(&mut self, a: ExprId, b: ExprId, item: Ty<'tcx>) -> R<Pipe<'tcx>> {
        let mut first = self.pipeline(a)?;
        self.pin_before(&mut first, b, self.span(b))?;
        let mut second = self.into_pipe_any(b)?;
        self.end_together(&mut first, &mut second, [self.et(a), self.et(b)], self.span(b))?;
        Ok(Pipe { src: Src::Zip(Box::new(first), Box::new(second)), stages: Vec::new(), item, from: item, live: false })
    }

    /// The condition and the closure in `c.then(|| iterator).into_iter()`.
    fn chosen_or_none(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        let (name, args) = self.lookup_call(e)?;
        let (then, parts) = self.lookup_call(args[0])?;
        let fits = name.ends_with("::into_iter")
            && then == "bool::then"
            && self.tr.adt_is(self.et(args[0]), "Option")
            && self.tr.is_iterator(crate::models::generic_first(self.et(args[0])));
        fits.then(|| (parts[0], parts[1]))
    }

    /// `c.then(|| iterator).into_iter().flatten()`: without `c`, what the iterator goes through is empty,
    /// and nothing of what makes it is evaluated.
    fn made_if(&mut self, cond: ExprId, make: ExprId, item: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let text = self.val(cond)?;
        let cond = self.temp("chosen", "bool", &text);
        let clo = self.closure_of(make)?;
        let (lines, pipe) =
            self.buffer(|cx| cx.apply_with(&clo, Vec::new(), span, |cx, body| cx.into_pipe_any(body)))?;
        let Src::Slice { base, lo, hi, back: false } = &pipe.src else {
            return no(span, "an iterator that is made on a condition from this");
        };
        let start = format!("let {base}: [");
        if !zero_or_empty(lo) || !hi.is_empty() || !lines.iter().any(|line| line.starts_with(&start)) {
            return no(span, "an iterator that is made on a condition from this part");
        }
        for line in lines {
            let parts = line.strip_prefix("let ").and_then(|l| l.split_once(": ")).and_then(|(name, rest)| {
                let (shown, value) = rest.split_once(" = ")?;
                Some((name.to_owned(), shown.to_owned(), value.to_owned()))
            });
            let Some((name, shown, value)) = parts.filter(|p| self.is_path(&p.0)) else {
                return no(span, "an iterator that is made on a condition, in these steps");
            };
            if self.is_path(&value) && !value.contains('[') {
                // Another name evaluates nothing.
                self.push(line);
                continue;
            }
            let empty = match shown.as_str() {
                "bool" => "false",
                "u64" | "u32" | "u16" | "u8" => "0",
                _ if shown.starts_with('[') && shown.ends_with(']') && !shown.contains(';') => "[]",
                _ => return no(span, format!("an iterator that is made on a condition with a `{shown}`")),
            };
            self.push(format!("let {name}: {shown} = if {cond} {{ {value} }} else {{ {empty} }}"));
        }
        Ok(Pipe { item, ..pipe })
    }

    pub fn into_pipe_any(&mut self, e: ExprId) -> R<Pipe<'tcx>> {
        if self.tr.is_iterator(self.et(e)) { self.pipeline(e) } else { self.into_pipe(e) }
    }

    fn adapter(&mut self, method: &str, args: &[ExprId], item: Ty<'tcx>, span: Span) -> R<Option<Pipe<'tcx>>> {
        if !matches!(
            method,
            "map"
                | "filter"
                | "filter_map"
                | "enumerate"
                | "skip"
                | "take"
                | "take_while"
                | "skip_while"
                | "map_while"
                | "step_by"
                | "inspect"
                | "copied"
                | "cloned"
                | "chain"
                | "zip"
                | "flat_map"
                | "flatten"
                | "peekable"
                | "fuse"
                | "scan"
        ) {
            return Ok(None);
        }
        if method == "zip" {
            return self.zip(args[0], args[1], item).map(Some);
        }
        if method == "flatten"
            && let Some(src) = self.items_inside(args[0], span)?
        {
            return Ok(Some(Pipe { src, stages: Vec::new(), item, from: item, live: false }));
        }
        if method == "flatten"
            && let Some((cond, make)) = self.chosen_or_none(args[0])
        {
            return self.made_if(cond, make, item, span).map(Some);
        }
        let mut pipe = self.pipeline(args[0])?;
        if matches!(method, "skip" | "take" | "step_by" | "chain") {
            self.pin_before(&mut pipe, args[1], span)?;
        }
        // What the closure captures, and the counts, are fixed before the first item.
        let stage = match method {
            "map" => Stage::Map(self.closure_of(args[1])?, item),
            "filter" => Stage::Filter(self.closure_of(args[1])?),
            "filter_map" => Stage::FilterMap(self.closure_of(args[1])?, item),
            "take_while" => Stage::TakeWhile(self.closure_of(args[1])?, String::new()),
            "skip_while" => Stage::SkipWhile(self.closure_of(args[1])?, String::new()),
            "map_while" => Stage::MapWhile(self.closure_of(args[1])?, item),
            "inspect" => Stage::Inspect(self.closure_of(args[1])?),
            "enumerate" => Stage::Enumerate(String::new(), false),
            "copied" => return Ok(Some(Pipe { item, ..pipe })),
            "cloned" if self.tr.is_copy(item) => return Ok(Some(Pipe { item, ..pipe })),
            "cloned" => Stage::Cloned,
            "fuse" if !pipe.is_fused() || self.goes_on(&pipe) => {
                return no(span, "`fuse` of an iterator that can go on after its end");
            }
            "fuse" => return Ok(Some(pipe)),
            "skip" if matches!(pipe.src, Src::Flat(..)) && self.goes_on(&pipe) => {
                // `nth(0)` of a `flat_map` goes to the end twice.
                return no(span, "`skip` of a `flat_map` that can go on after its end");
            }
            "skip" | "take" => {
                let count = self.val(args[1])?;
                if let (true, false, Src::Slice { base, lo, hi, back }) = (pipe.stages.is_empty(), pipe.live, &pipe.src)
                {
                    let count = if is_literal(&count) { count } else { self.temp("count", "u64", &count) };
                    let low = if zero_or_empty(lo) { "0".to_owned() } else { lo.clone() };
                    let high = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                    let (mut low, mut high) = (low, high);
                    match (method == "skip", back) {
                        (true, false) => {
                            low = self.temp(
                                "from",
                                "u64",
                                &if low == "0" {
                                    format!("rs.min_u64({}, {high})", unsuffixed(&count))
                                } else {
                                    format!("rs.min_u64({low} + {}, {high})", unsuffixed(&count))
                                },
                            )
                        }
                        (true, true) => {
                            high = self.temp(
                                "to",
                                "u64",
                                &format!("rs.max_u64({high} - rs.min_u64({}, {high}), {low})", unsuffixed(&count)),
                            )
                        }
                        (false, false) => {
                            high = self.temp(
                                "to",
                                "u64",
                                &if low == "0" {
                                    format!("rs.min_u64({}, {high})", unsuffixed(&count))
                                } else {
                                    format!("{low} + rs.min_u64({}, {high} - {low})", unsuffixed(&count))
                                },
                            )
                        }
                        (false, true) => {
                            low = self.temp(
                                "from",
                                "u64",
                                &format!("rs.max_u64({high} - rs.min_u64({}, {high}), {low})", unsuffixed(&count)),
                            )
                        }
                    }
                    pipe.src = Src::Slice { base: base.clone(), lo: low, hi: high, back: *back };
                    return Ok(Some(pipe));
                }
                if let (true, false, [Stage::Enumerate(var, false)], Src::Slice { base, lo, hi, back: false }) =
                    (method == "skip", pipe.live, &pipe.stages[..], &pipe.src)
                    && var.is_empty()
                {
                    // Both start further on, as in Rust.
                    let end = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                    let count = if is_literal(&count) { count } else { self.temp("count", "u64", &count) };
                    let start = if zero_or_empty(lo) { String::new() } else { format!("{lo} + ") };
                    let low = format!("rs.min_u64({start}{}, {end})", unsuffixed(&count));
                    let low = self.temp("from", "u64", &low);
                    let first = if start.is_empty() { low.clone() } else { format!("{low} - {}", atom(lo)) };
                    let index = self.temp("index", "u64", &first);
                    let src = Src::Slice { base: base.clone(), lo: low, hi: end, back: false };
                    return Ok(Some(Pipe { src, stages: vec![Stage::Enumerate(index, false)], ..pipe }));
                }
                let left = self.temp("left", "u64", &count);
                if method == "skip" { Stage::Skip(left) } else { Stage::Take(left) }
            }
            "step_by" => {
                let step = self.val(args[1])?;
                let step = if is_literal(&step) { step } else { self.temp("step", "u64", &step) };
                if !is_literal(&step) {
                    self.push(format!("if {step} == 0 {{ rs.panic<()>(\"assertion failed: step != 0\") }}"));
                }
                let wait = self.temp("wait", "u64", "0");
                Stage::StepBy(wait, unsuffixed(&step))
            }
            "chain" => {
                let mut second = self.into_pipe_any(args[1])?;
                self.found_now(&mut second, span)?;
                return Ok(Some(Pipe {
                    src: Src::Chain(Box::new(pipe), Box::new(second)),
                    stages: Vec::new(),
                    item,
                    from: item,
                    live: false,
                }));
            }
            "flatten" if self.tr.adt_is(pipe.item, "Option") => Stage::Present(item),
            "flat_map" | "flatten" => {
                let clo = if method == "flat_map" { Some(self.closure_of(args[1])?) } else { None };
                return Ok(Some(Pipe {
                    src: Src::Flat(Box::new(pipe), clo),
                    stages: Vec::new(),
                    item,
                    from: item,
                    live: false,
                }));
            }
            "scan" if self.et(args[1]).ref_mutability() == Some(ty::Mutability::Mut) => {
                let t = self.et(args[1]);
                if !t.peel_refs().is_slice() || is_mut(t.builtin_deref(true).unwrap()) {
                    return no(span, format!("`scan` over `{t}`"));
                }
                let place = self.mut_place(args[1])?;
                let state = self.moving_window(&place)?;
                Stage::Scan(self.closure_of(args[2])?, state, t, item)
            }
            "scan" => {
                let state = self.val(args[1])?;
                let t = self.et(args[1]);
                let shown = self.tr.ty(t, span)?;
                let state = self.temp("state", &shown, &state);
                Stage::Scan(self.closure_of(args[2])?, state, t, item)
            }
            "peekable" => {
                self.pin(&mut pipe, None, span)?;
                self.settle(&mut pipe)?;
                if matches!(&pipe.src, Src::Local { call } if call.starts_with("rs.IntoIter.next("))
                    && (item.is_ref() || self.tr.holds_view(item))
                {
                    // Blood ties what `next` gave to the iterator, which the turn after changes.
                    return no(span, "a look ahead into a kept iterator of references");
                }
                let shown = self.tr.ty(item, span)?;
                let slot = self.temp("peeked", &format!("Option<Option<{shown}>>"), ".None");
                return Ok(Some(Pipe {
                    src: Src::Peek { inner: Box::new(pipe), slot },
                    stages: Vec::new(),
                    item,
                    from: item,
                    live: true,
                }));
            }
            _ => return Ok(None),
        };
        pipe.stages.push(stage);
        pipe.item = item;
        Ok(Some(pipe))
    }

    pub fn reversed(&mut self, mut pipe: Pipe<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        if let Some(at) = pipe.stages.iter().position(|s| matches!(s, Stage::Enumerate(..))) {
            // Counting down needs the length.
            let Stage::Enumerate(var, down) = &pipe.stages[at] else { unreachable!() };
            if *down || !var.is_empty() {
                return no(span, "reversing a running `enumerate`");
            }
            if !pipe.stages[..at]
                .iter()
                .all(|s| matches!(s, Stage::Map(..) | Stage::Array(..) | Stage::Wide | Stage::Cloned | Stage::Lent))
            {
                return no(span, "reversing an `enumerate` without a length");
            }
            let bare = Pipe { stages: Vec::new(), ..pipe.clone() };
            let Some(len) = self.length(&bare)? else { return no(span, "reversing an `enumerate` without a length") };
            let count = self.temp("count", "u64", &len);
            pipe.stages[at] = Stage::Enumerate(count, true);
        }
        if let (Src::Range { lo, hi, inclusive: false, t, back: false, open }, Some(Stage::Skip(count)), false) =
            (&mut pipe.src, pipe.stages.first(), pipe.live)
            && t == "u64"
            && open.is_empty()
        {
            // The same numbers without the first ones; an end before the start gives none.
            let from = format!("{lo} + rs.min_u64({count}, rs.max_u64({hi}, {lo}) - {lo})");
            *lo = self.temp("from", "u64", &from);
            pipe.stages.remove(0);
        }
        let plain = |s: &Stage<'_>| {
            matches!(
                s,
                Stage::Map(..)
                    | Stage::Array(..)
                    | Stage::Wide
                    | Stage::Filter(_)
                    | Stage::FilterMap(..)
                    | Stage::Cloned
                    | Stage::Lent
                    | Stage::Present(_)
                    | Stage::Inspect(_)
                    | Stage::Enumerate(_, true)
            )
        };
        if !pipe.stages.iter().all(plain) {
            return no(span, "reversing this iterator");
        }
        match &mut pipe.src {
            Src::Slice { back, .. } | Src::Range { back, .. } | Src::Chars { back, .. } => *back = !*back,
            Src::Pieces { back, exact, .. } if !*exact => *back = !*back,
            Src::Maybe { .. } | Src::Repeat { left: Some(_), .. } => {}
            Src::Chain(a, b) => {
                let first = self.reversed((**b).clone(), span)?;
                let second = self.reversed((**a).clone(), span)?;
                (**a, **b) = (first, second);
            }
            Src::Owned { vec } => {
                self.listed(vec, pipe.from, span)?;
                let vec = vec.clone();
                self.push(format!("{vec}.reverse()"));
            }
            Src::Zip(a, b) => {
                a.stages.retain(|s| !matches!(s, Stage::Together(_)));
                let (x, y) = (self.length(a)?, self.length(b)?);
                let (Some(x), Some(y)) = (x, y) else { return no(span, "reversing this `zip`") };
                if x != y {
                    self.same_length([(a, x), (b, y)]);
                }
                let first = self.reversed((**a).clone(), span)?;
                let second = self.reversed((**b).clone(), span)?;
                (**a, **b) = (first, second);
            }
            _ => return no(span, "reversing this iterator"),
        }
        Ok(pipe)
    }

    /// Drop the surplus of the longer part of a `zip` from its end, as Rust does before it goes back.
    fn same_length(&mut self, parts: [(&mut Pipe<'tcx>, String); 2]) {
        let least = self.temp("least", "u64", &format!("rs.min_u64({}, {})", parts[0].1, parts[1].1));
        for (part, length) in parts {
            let acts = self.items_act(part, true);
            match &mut part.src {
                Src::Slice { lo, hi, back, .. } if !acts => {
                    // No text for an end of the whole list.
                    let low = if lo.is_empty() { String::new() } else { format!("{lo} + ") };
                    if *back {
                        *lo = self.temp("from", "u64", &format!("{low}({length} - {least})"));
                    } else {
                        *hi = self.temp("until", "u64", &format!("{low}{least}"));
                    }
                }
                // Its last items would have to be evaluated, or it has no end to move.
                _ => self
                    .push(format!("if {length} > {least} {{ rs.panic<()>(\"unequal lengths in a reversed zip\") }}")),
            }
        }
    }

    /// The number of items, if it is known without running anything.
    pub fn length(&mut self, pipe: &Pipe<'tcx>) -> R<Option<String>> {
        if !pipe.stages.iter().all(|s| {
            matches!(
                s,
                Stage::Map(..)
                    | Stage::Array(..)
                    | Stage::Wide
                    | Stage::Cloned
                    | Stage::Lent
                    | Stage::Enumerate(..)
                    | Stage::Together(_)
                    | Stage::Inspect(_)
            )
        }) {
            return Ok(None);
        }
        Ok(match &pipe.src {
            Src::Slice { base, lo, hi, .. } => {
                let hi = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                Some(if zero_or_empty(lo) { hi } else { format!("({hi} - {lo})") })
            }
            Src::Range { lo, hi, inclusive: false, t, .. } => {
                Some(if lo == "0" && t == "u64" { atom(hi) } else { format!("rs.span_{t}({lo}, {hi})") })
            }
            Src::Pieces { base, size, windows, exact, at, .. } if at.is_empty() => Some(match (windows, exact) {
                (true, _) => format!("rs.window_count({base}.len(), {size})"),
                (_, true) => format!("({base}.len() / {size})"),
                _ => format!("rs.chunk_count({base}.len(), {size})"),
            }),
            Src::Pieces { base, size, exact: true, at, back, windows: false } => Some(match back {
                false => format!("(({base}.len() - {at}) / {size})"),
                true => format!("({at} / {size})"),
            }),
            Src::Owned { vec } => Some(match self.copied_from.get(vec) {
                Some(at) => format!("({vec}.len() - {at})"),
                None => format!("{vec}.len()"),
            }),
            Src::Zip(a, b) => match (self.length(a)?, self.length(b)?) {
                (Some(a), Some(b)) => Some(format!("rs.min_u64({a}, {b})")),
                _ => None,
            },
            Src::Repeat { left: Some(n), .. } => Some(atom(n)),
            _ => None,
        })
    }

    /// The text of item `i`, if the source has positions.
    fn indexed(&mut self, pipe: &Pipe<'tcx>) -> Option<(String, String)> {
        if pipe.live || !pipe.stages.is_empty() {
            return None;
        }
        // `\u{1}` stands for the index.
        match &pipe.src {
            Src::Slice { base, lo, hi, back: false } => {
                let hi = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                let text = pipe.from.is_ref() && self.tr.adt_is(pipe.from.builtin_deref(true).unwrap(), "String");
                Some(if zero_or_empty(lo) {
                    (hi, if text { format!("rs.text_at({base}, \u{1})") } else { format!("{base}[\u{1}]") })
                } else if text {
                    (format!("{hi} - {lo}"), format!("rs.text_at({base}, {lo} + \u{1})"))
                } else {
                    (format!("{hi} - {lo}"), format!("{base}[{lo} + \u{1}]"))
                })
            }
            Src::Zip(a, b) => {
                let (n, x) = self.indexed(a)?;
                let (m, y) = self.indexed(b)?;
                Some((if n == m { n } else { format!("rs.min_u64({n}, {m})") }, format!("({x}, {y})")))
            }
            _ => None,
        }
    }

    fn prepare(&mut self, pipe: &mut Pipe<'tcx>) {
        for stage in &mut pipe.stages {
            match stage {
                Stage::Enumerate(var, false) if var.is_empty() => *var = self.temp("index", "u64", "0"),
                Stage::TakeWhile(_, var) if var.is_empty() && pipe.live => *var = self.temp("ended", "bool", "false"),
                Stage::SkipWhile(_, var) if var.is_empty() => *var = self.temp("skipping", "bool", "true"),
                _ => {}
            }
        }
    }

    /// Give an iterator over an array a list: Blood takes nothing out of an array.
    fn listed(&mut self, vec: &mut String, item: Ty<'tcx>, span: Span) -> R<()> {
        let start = format!("let {vec}: [");
        if !self.out.iter().any(|l| l.starts_with(&start) && l.split(" = ").next().unwrap().ends_with(']')) {
            return Ok(());
        }
        if self.tr.holds_view(item) {
            return no(span, format!("taking values out of an array of `{item}`"));
        }
        let shown = self.tr.ty(item, span)?;
        let list = self.temp("items", &format!("Vec<{shown}>"), "[]");
        let x = self.fresh("x");
        self.push(format!("for {x} in move {vec} {{ {list}.push(move {x}) }}"));
        *vec = list;
        Ok(())
    }

    /// Give an iterator that is kept its own position.
    pub fn settle(&mut self, pipe: &mut Pipe<'tcx>) -> R<()> {
        if !pipe.live {
            if let Src::Pieces { .. } = pipe.src {
                self.found_now(pipe, rustc_span::DUMMY_SP)?;
            }
            match &mut pipe.src {
                Src::Slice { base, lo, hi, .. }
                    if lo.is_empty()
                        && hi.is_empty()
                        && let Some((list, start, _)) = split_slice(base).filter(|(list, ..)| self.is_path(list)) =>
                {
                    // Blood takes an item of a part for one of a value that ends with the step.
                    *lo = self.temp("at", "u64", if start.is_empty() { "0" } else { &start });
                    *hi = self.temp("end", "u64", &format!("{lo} + {base}.len()"));
                    *base = list;
                }
                Src::Slice { base, lo, hi, .. } => {
                    if !self.is_path(base) && !base.ends_with(']') || base.starts_with("rs.") {
                        let item = pipe_element(pipe.from);
                        let shown = self.tr.ty(item, rustc_span::DUMMY_SP)?;
                        *base = self.temp("items", &list_of(&shown, base), base);
                    }
                    *lo = self.temp("at", "u64", if lo.is_empty() { "0" } else { lo });
                    let end = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                    *hi = self.temp("end", "u64", &end);
                }
                Src::Range { lo, hi, t, inclusive, open, .. } => {
                    *lo = self.temp("at", t, lo);
                    *hi = self.temp("end", t, hi);
                    if *inclusive {
                        *open = self.temp("open", "bool", "true");
                    }
                }
                Src::From { lo, t } => *lo = self.temp("at", t, lo),
                Src::Pieces { back: false, at, .. } => *at = self.temp("at", "u64", "0"),
                // The end of what is left.
                Src::Pieces { base, back: true, at, windows: false, exact: true, .. } => {
                    *at = self.temp("end", "u64", &format!("{base}.len()"));
                }
                // Nothing is given away, so a position is enough.
                Src::Owned { vec } if self.tr.is_copy(pipe.from) => {
                    let base = vec.clone();
                    let lo = self.temp("at", "u64", "0");
                    let hi = self.temp("end", "u64", &format!("{base}.len()"));
                    pipe.src = Src::Slice { base, lo, hi, back: false };
                }
                Src::Owned { vec } => {
                    self.listed(vec, pipe.from, rustc_span::DUMMY_SP)?;
                    let vec = vec.clone();
                    if self.has_listed_views(pipe.from) {
                        let at = self.temp("at", "u64", "0");
                        self.copied_from.insert(vec, at);
                    } else {
                        self.push(format!("{vec}.reverse()"));
                    }
                }
                Src::Chars { base, lo, hi, .. } => {
                    *lo = self.temp("at", "u64", "0");
                    *hi = self.temp("end", "u64", &format!("{base}.len()"));
                }
                Src::Maybe { value } => {
                    let shown = self.tr.ty(pipe.item, rustc_span::DUMMY_SP)?;
                    *value = self.temp("once", &format!("Option<{shown}>"), value);
                }
                Src::Repeat { left, .. } => {
                    if let Some(n) = left {
                        *n = self.temp("left", "u64", n);
                    }
                }
                Src::Zip(a, b) => {
                    self.settle(a)?;
                    self.settle(b)?;
                }
                Src::Chain(a, b) => {
                    self.settle(a)?;
                    self.settle(b)?;
                }
                Src::Flat(outer, _) => {
                    self.settle(outer)?;
                    self.settle_flat(pipe)?;
                }
                Src::Calls { .. }
                | Src::Successors { .. }
                | Src::Peek { .. }
                | Src::Local { .. }
                | Src::Part { .. } => {}
                Src::Table(_) => {
                    return no(rustc_span::DUMMY_SP, "iterating over a hash table where its order could be seen");
                }
                _ => return no(rustc_span::DUMMY_SP, "keeping this iterator in a variable"),
            }
            pipe.live = true;
        }
        self.prepare(pipe);
        Ok(())
    }

    /// Make an item text that can be used more than once.
    pub fn hold(&mut self, text: &str, t: Ty<'tcx>, hint: &str, span: Span) -> R<String> {
        if is_mut(t) {
            return self.settled_place(text);
        }
        if let (Some(parts), ty::Tuple(ts)) = (split_tuple(text), t.kind())
            && parts.len() == ts.len()
        {
            let parts = parts.iter().zip(ts.iter()).map(|(p, t)| self.hold(p, t, hint, span)).collect::<R<Vec<_>>>()?;
            return Ok(format!("({})", parts.join(", ")));
        }
        if is_literal(text) || self.is_path(text) && !text.contains('[') || t.is_unit() {
            return Ok(text.to_owned());
        }
        let shown = self.tr.ty(t, span)?;
        let whole = |t: Ty<'tcx>| {
            let of = t.peel_refs();
            t.is_ref() && (of.is_adt() && !self.tr.adt_is(of, "String") || matches!(of.kind(), ty::Tuple(..)))
        };
        let text = match t.kind() {
            // The pairs of a list may own what the names here are views of.
            ty::Tuple(ts) if text.ends_with(']') && self.is_path(text) && ts.iter().any(whole) => {
                let parts: Vec<_> = (0..ts.len()).map(|i| format!("{text}.{i}")).collect();
                &format!("({})", parts.join(", "))
            }
            _ => text,
        };
        let name = self.temp(hint, &shown, text);
        self.items.insert(name.clone());
        Ok(name)
    }

    /// One item through the stages. Returns its text and type.
    pub fn through(
        &mut self,
        pipe: &Pipe<'tcx>,
        mut item: String,
        mut t: Ty<'tcx>,
        skip: Target,
        done: Target,
        hint: &str,
        span: Span,
    ) -> R<(String, Ty<'tcx>)> {
        let count = pipe.stages.len();
        for (i, stage) in pipe.stages.iter().enumerate() {
            let hint = if i + 1 == count { hint } else { "x" };
            match stage {
                Stage::Map(clo, to) => {
                    let text = self.apply(clo, vec![(item.clone(), t)], span)?;
                    let whole = text == item && self.is_path(&text) && self.tr.adt_is(t.peel_refs(), "String");
                    t = *to;
                    item = if whole && t.is_ref() && t.peel_refs().is_str() {
                        // It is the text itself, of which a list can keep only a view.
                        self.temp("text", "view str", &text)
                    } else {
                        self.hold(&text, t, hint, span)?
                    };
                }
                Stage::Array(n, to) => {
                    let piece = self.hold(&item, t, "piece", span)?;
                    let list: Vec<_> = (0..*n).map(|i| format!("{piece}[{i}]")).collect();
                    t = *to;
                    item = format!("[{}]", list.join(", "));
                }
                Stage::Wide => item = format!("rs.U128 {{ hi: 0, lo: {item} }}"),
                Stage::Filter(clo) => {
                    item = self.hold(&item, t, hint, span)?;
                    if !self.tr.is_copy(t) && self.names_whole(clo) {
                        item = self.whole_item(&item, t, span)?;
                    }
                    let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t);
                    let keep = self.apply(clo, vec![(item.clone(), by_ref)], span)?;
                    self.leave_if(&negated(&keep), skip, true, span)?;
                }
                Stage::FilterMap(clo, to) | Stage::MapWhile(clo, to) => {
                    let text = self.apply(clo, vec![(item, t)], span)?;
                    let again = matches!(stage, Stage::FilterMap(..));
                    t = *to;
                    let (lines, ()) = self.buffer(|cx| cx.leave(if again { skip } else { done }, again, None, span))?;
                    let arms = text.starts_with("match ") && text.contains("=> .") || crate::models::bare_choice(&text);
                    let text = if arms && !is_mut(t) {
                        // Only a variable says which enum the arms are of.
                        let shown = self.tr.ty(t, span)?;
                        let found = self.temp("found", &format!("Option<{shown}>"), &text);
                        if self.tr.is_copy(t) { found } else { format!("move {found}") }
                    } else {
                        text
                    };
                    let name = self.fresh(hint);
                    let text = if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text };
                    self.push(format!("let .Some({name}) = {text} else {}", braces(&lines)));
                    self.items.insert(name.clone());
                    item = name;
                }
                Stage::Enumerate(var, down) => {
                    if *down {
                        self.push(format!("{var} -= 1"));
                    }
                    let index = self.temp("i", "u64", var);
                    self.items.insert(index.clone());
                    if !down {
                        self.push(format!("{var} += 1"));
                    }
                    t = Ty::new_tup(self.tr.tcx, &[self.tr.tcx.types.usize, t]);
                    item = format!("({index}, {item})");
                }
                Stage::Skip(left) => {
                    let (mut lines, ()) = self.buffer(|cx| cx.leave(skip, true, None, span))?;
                    lines.insert(0, format!("{left} -= 1"));
                    item = self.hold(&item, t, hint, span)?;
                    self.push(format!("if {left} > 0 {}", braces(&lines)));
                }
                Stage::Until(_) => {}
                Stage::Together(left) if left.is_empty() => {}
                Stage::Take(left) | Stage::Together(left) => self.push(format!("{left} -= 1")),
                Stage::TakeWhile(clo, ended) => {
                    item = self.hold(&item, t, hint, span)?;
                    if !self.tr.is_copy(t) && self.names_whole(clo) {
                        item = self.whole_item(&item, t, span)?;
                    }
                    let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t);
                    let keep = self.apply(clo, vec![(item.clone(), by_ref)], span)?;
                    let (mut lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                    if !ended.is_empty() {
                        lines.insert(0, format!("{ended} = true"));
                    }
                    self.push(format!("if {} {}", negated(&keep), braces(&lines)));
                }
                Stage::SkipWhile(clo, skipping) => {
                    item = self.hold(&item, t, hint, span)?;
                    let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t);
                    let (mut lines, ()) = self.buffer(|cx| {
                        let keep = cx.apply(clo, vec![(item.clone(), by_ref)], span)?;
                        cx.leave_if(&keep, skip, true, span)
                    })?;
                    lines.push(format!("{skipping} = false"));
                    self.push(format!("if {skipping} {}", braces(&lines)));
                }
                Stage::StepBy(wait, step) => {
                    let (mut lines, ()) = self.buffer(|cx| cx.leave(skip, true, None, span))?;
                    lines.insert(0, format!("{wait} -= 1"));
                    item = self.hold(&item, t, hint, span)?;
                    self.push(format!("if {wait} > 0 {}", braces(&lines)));
                    self.push(format!("{wait} = {step} - 1"));
                }
                Stage::Inspect(clo) => {
                    item = self.hold(&item, t, hint, span)?;
                    let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t);
                    let text = self.apply(clo, vec![(item.clone(), by_ref)], span)?;
                    if text != "()" {
                        self.push(text);
                    }
                }
                Stage::Scan(clo, state, st, to) => {
                    let by_mut = Ty::new_mut_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, *st);
                    if is_mut(*to) {
                        item = self.apply_place(clo, vec![(state.clone(), by_mut), (item, t)], span)?;
                        t = *to;
                        continue;
                    }
                    let text = self.apply(clo, vec![(state.clone(), by_mut), (item, t)], span)?;
                    t = *to;
                    let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                    let name = self.fresh(hint);
                    self.push(format!("let .Some({name}) = {text} else {}", braces(&lines)));
                    self.items.insert(name.clone());
                    item = name;
                }
                Stage::Lent => item = self.lend_item(&item, t, span)?,
                Stage::Present(to) => {
                    let (lines, ()) = self.buffer(|cx| cx.leave(skip, true, None, span))?;
                    let name = self.fresh(hint);
                    let text = self.passed(&item, t);
                    let text = if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text };
                    self.push(format!("let .Some({name}) = {text} else {}", braces(&lines)));
                    self.items.insert(name.clone());
                    t = *to;
                    item = name;
                }
                Stage::Cloned => {
                    t = t.builtin_deref(true).unwrap_or(t);
                    let text = self.clone_text(&item, t, span)?;
                    item = self.hold(&text, t, hint, span)?;
                }
            }
        }
        Ok((item, t))
    }

    fn leave_if(&mut self, cond: &str, target: Target, again: bool, span: Span) -> R<()> {
        let (lines, ()) = self.buffer(|cx| cx.leave(target, again, None, span))?;
        self.push(format!("if {cond} {}", braces(&lines)));
        Ok(())
    }

    /// Where these stages have ended, so has each part of their source.
    fn untils(pipe: &Pipe<'tcx>) -> impl Iterator<Item = Stage<'tcx>> {
        pipe.stages
            .iter()
            .filter_map(|stage| match stage {
                Stage::Take(left) | Stage::Together(left) if !left.is_empty() => Some(format!("{left} == 0")),
                Stage::TakeWhile(_, ended) | Stage::Until(ended) if !ended.is_empty() => Some(ended.clone()),
                _ => None,
            })
            .map(Stage::Until)
    }

    /// Checks at the start of every turn, before the next item is asked for.
    fn heads(&mut self, pipe: &Pipe<'tcx>, done: Target, span: Span) -> R<()> {
        for stage in Self::untils(pipe) {
            if let Stage::Until(ended) = stage {
                self.leave_if(&ended, done, false, span)?;
            }
        }
        Ok(())
    }

    /// The next item of a live source. Leaves for `done` at the end.
    fn step(&mut self, pipe: &Pipe<'tcx>, done: Target, from_back: bool, span: Span) -> R<String> {
        let t = self.source_item(pipe);
        match &pipe.src {
            Src::Slice { base, lo, hi, back } => {
                self.leave_if(&format!("{lo} >= {hi}"), done, false, span)?;
                let base = base.clone();
                if *back != from_back {
                    self.push(format!("{hi} -= 1"));
                    let at = if is_mut(t) { self.temp("place", "u64", hi) } else { hi.clone() };
                    self.hold(&format!("{base}[{at}]"), t, "x", span)
                } else {
                    let item = if is_mut(t) {
                        let at = self.temp("place", "u64", lo);
                        format!("{base}[{at}]")
                    } else if t.is_ref() && self.tr.adt_is(t.builtin_deref(true).unwrap(), "String") {
                        // Blood ties a view of `words[at]` to this turn of a loop.
                        self.hold(&format!("rs.text_at({base}, {lo})"), t, "x", span)?
                    } else {
                        self.hold(&format!("{base}[{lo}]"), t, "x", span)?
                    };
                    self.push(format!("{lo} += 1"));
                    Ok(item)
                }
            }
            Src::Range { lo, hi, inclusive, t: shown, back, open } => {
                if *inclusive {
                    self.leave_if(&format!("!{open} || {lo} > {hi}"), done, false, span)?;
                    let down = *back != from_back;
                    let name = self.temp("i", shown, if down { hi } else { lo });
                    let step = if down { format!("{hi} -= 1") } else { format!("{lo} += 1") };
                    self.push(format!("if {lo} == {hi} {{ {open} = false }} else {{ {step} }}"));
                    return Ok(name);
                }
                self.leave_if(&format!("{lo} >= {hi}"), done, false, span)?;
                if *back != from_back {
                    self.push(format!("{hi} -= 1"));
                    Ok(self.temp("i", shown, hi))
                } else {
                    let name = self.temp("i", shown, lo);
                    self.push(format!("{lo} += 1"));
                    Ok(name)
                }
            }
            Src::From { lo, t } if !from_back => {
                let name = self.temp("i", t, lo);
                self.push(format!("{lo} += 1"));
                Ok(name)
            }
            Src::Pieces { base, size, windows, exact, at, back: false } if !from_back => {
                let end = if *windows || *exact {
                    format!("{base}.len() - {at} < {size}")
                } else {
                    format!("{at} >= {base}.len()")
                };
                let end = if *windows || *exact { format!("{at} > {base}.len() || {end}") } else { end };
                self.leave_if(&end, done, false, span)?;
                let to = if *windows || *exact {
                    format!("{at} + {size}")
                } else {
                    format!("{at} + rs.min_u64({size}, {base}.len() - {at})")
                };
                let item = self.hold(&format!("{base}[{at}..{to}]"), t, "chunk", span)?;
                self.push(format!("{at} += {}", if *windows { "1" } else { size }));
                Ok(item)
            }
            Src::Pieces { base, size, exact: true, at, back: true, .. } if !from_back => {
                self.leave_if(&format!("{at} == 0"), done, false, span)?;
                self.push(format!("{at} -= {size}"));
                self.hold(&format!("{base}[{at}..{at} + {size}]"), t, "chunk", span)
            }
            Src::Owned { vec } => {
                if from_back {
                    return no(span, "taking owned items from the back");
                }
                if let Some(at) = self.copied_from.get(vec).cloned() {
                    self.leave_if(&format!("{at} >= {vec}.len()"), done, false, span)?;
                    let shown = self.tr.ty(t, span)?;
                    let name = self.temp("x", &shown, &format!("{vec}[{at}].clone()"));
                    self.push(format!("{at} += 1"));
                    self.items.insert(name.clone());
                    return Ok(name);
                }
                // Reversed when it was settled.
                let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                let name = self.fresh("x");
                self.push(format!("let .Some({name}) = {vec}.try_pop() else {}", braces(&lines)));
                self.items.insert(name.clone());
                Ok(name)
            }
            Src::Chars { base, indices, back, lo, hi } => {
                self.leave_if(&format!("{lo} >= {hi}"), done, false, span)?;
                let (c, at);
                if *back != from_back {
                    self.push(format!("{hi} = std.text.char_start_before({base}, {hi})"));
                    c = self.temp("c", "u32", &format!("std.text.scalar_at({base}, {hi})"));
                    at = hi.clone();
                } else {
                    c = self.temp("c", "u32", &format!("std.text.scalar_at({base}, {lo})"));
                    at = if *indices { self.temp("start", "u64", lo) } else { String::new() };
                    self.push(format!("{lo} += rs.char_len({c})"));
                }
                self.items.insert(c.clone());
                Ok(if *indices { format!("({at}, {c})") } else { c })
            }
            Src::Maybe { value } => {
                let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                let taken = if self.tr.holds_view(t) || t.is_ref() {
                    // A generic function takes no views.
                    let shown = self.tr.ty(t, span)?;
                    let kept = self.temp("kept", &format!("Option<{shown}>"), value);
                    self.push(format!("{value} = .None"));
                    kept
                } else {
                    format!("std.mem.replace(mut {value}, .None)")
                };
                let name = self.fresh("x");
                self.push(format!("let .Some({name}) = {taken} else {}", braces(&lines)));
                self.items.insert(name.clone());
                Ok(name)
            }
            Src::Repeat { value, left } => {
                if let Some(left) = left {
                    self.leave_if(&format!("{left} == 0"), done, false, span)?;
                    self.push(format!("{left} -= 1"));
                }
                Ok(value.clone())
            }
            Src::Successors { state, step, of } if !from_back => {
                let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                let name = self.fresh("x");
                self.push(format!("let .Some({name}) = {state} else {}", braces(&lines)));
                self.items.insert(name.clone());
                let by_ref = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, *of);
                let next = self.apply(step, vec![(name.clone(), by_ref)], span)?;
                self.push(format!("{state} = {next}"));
                Ok(name)
            }
            Src::Within(outer, within) if !from_back => {
                let found = self.next_within(outer, within, t, span)?;
                self.taken(&found, done, span)
            }
            Src::Fields { .. } if !from_back => {
                let mut next = self.next_of_fields(pipe, span)?;
                if next.starts_with("if ") {
                    // Blood knows the type of such branches only from a variable.
                    let shown = self.tr.ty(t, span)?;
                    next = self.temp("next", &format!("Option<{shown}>"), &next);
                }
                self.taken(&next, done, span)
            }
            Src::Calls { step, given } if !from_back => {
                let text = self.apply(step, given.clone(), span)?;
                if let Some(next) =
                    text.strip_prefix("move ").filter(|n| crate::exprs::is_name(n) && self.tr.holds_view(t))
                {
                    // `let .Some(x) = move next` ties the references in it to `next`.
                    let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
                    self.push(format!("if {next} is .None {}", braces(&lines)));
                    let shown = self.tr.ty(t, span)?;
                    return Ok(self.temp("x", &shown, &format!("rs.taken(move {next})")));
                }
                self.taken(&text, done, span)
            }
            Src::Part { call, base } if !from_back || call.starts_with("rs.slice_piece") => {
                let call = if from_back { other_end(call) } else { call.clone() };
                let (at, shown) = (self.taken(&call, done, span)?, self.tr.ty(t, span)?);
                Ok(self.temp("part", &shown, &format!("{base}[{at}.0..{at}.1]")))
            }
            Src::Local { call } if !from_back => {
                let call = call.clone();
                self.taken(&call, done, span)
            }
            Src::Peek { inner, slot } if !from_back => {
                let shown = self.tr.ty(t, span)?;
                let (mut lines, text) = self.buffer(|cx| cx.pull(inner, false, span))?;
                let found = self.fresh("found");
                self.push(format!("let {found}: Option<{shown}> = .None"));
                lines.push(format!("{found} = {text}"));
                if self.tr.is_copy(t) {
                    // A generic function takes no views.
                    let kept = self.temp("kept", &format!("Option<Option<{shown}>>"), slot);
                    self.push(format!("{slot} = .None"));
                    self.push(format!(
                        "match {kept} {{\n.Some(x) => {{ {found} = x }}\n.None => {}\n}}",
                        braces(&lines)
                    ));
                    return self.taken(&found, done, span);
                }
                self.push(format!(
                    "match std.mem.replace(mut {slot}, .None) {{\n.Some(kept) => {{ {found} = {} }}\n.None => {}\n}}",
                    self.passed("kept", self.option_of(t)),
                    braces(&lines)
                ));
                self.taken(&self.passed(&found, self.option_of(t)), done, span)
            }
            Src::Zip(a, b) if !from_back => {
                let x = self.live_item(a, done, span)?;
                let y = self.live_item(b, done, span)?;
                Ok(format!("({x}, {y})"))
            }
            Src::Chain(a, b) => {
                let shown = self.tr.ty(t, span)?;
                let (first, second) = if from_back { (b, a) } else { (a, b) };
                if !first.is_fused() || self.goes_on(first) {
                    // Rust never asks it again after its first `None`.
                    return no(span, "keeping a `chain` whose first part can go on after its end");
                }
                let text = self.pull(first, from_back, span)?;
                let found = self.temp("found", &format!("Option<{shown}>"), &text);
                let (mut lines, text) = self.buffer(|cx| cx.pull(second, from_back, span))?;
                lines.push(format!("{found} = {text}"));
                self.push(format!("if {found} is .None {}", braces(&lines)));
                self.taken(&self.passed(&found, self.option_of(t)), done, span)
            }
            _ => no(span, "advancing this iterator"),
        }
    }

    fn option_of(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        // Only whether it is `Copy` matters.
        t
    }

    fn taken(&mut self, text: &str, done: Target, span: Span) -> R<String> {
        let (lines, ()) = self.buffer(|cx| cx.leave(done, false, None, span))?;
        let name = self.fresh("x");
        let text = if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text.to_owned() };
        self.push(format!("let .Some({name}) = {text} else {}", braces(&lines)));
        self.items.insert(name.clone());
        Ok(name)
    }

    fn live_item(&mut self, pipe: &Pipe<'tcx>, done: Target, span: Span) -> R<String> {
        if pipe.stages.iter().all(|s| {
            // No Blood value holds a `&mut`.
            matches!(s, Stage::Scan(.., to) if is_mut(*to))
                || matches!(
                    s,
                    Stage::Map(..)
                        | Stage::Array(..)
                        | Stage::Wide
                        | Stage::Enumerate(..)
                        | Stage::Cloned
                        | Stage::Lent
                        | Stage::Inspect(_)
                        | Stage::Together(_)
                )
        }) {
            self.heads(pipe, done, span)?;
            let item = self.step(pipe, done, false, span)?;
            let t = self.source_item(pipe);
            return Ok(self.through(pipe, item, t, done, done, "x", span)?.0);
        }
        let text = self.pull(pipe, false, span)?;
        self.taken(&text, done, span)
    }

    fn source_item(&self, pipe: &Pipe<'tcx>) -> Ty<'tcx> {
        pipe.from
    }

    /// `next`, as the text of an `Option`.
    pub fn pull(&mut self, pipe: &Pipe<'tcx>, from_back: bool, span: Span) -> R<String> {
        if !pipe.live {
            let mut pipe = pipe.clone();
            self.settle(&mut pipe)?;
            return self.pull(&pipe, from_back, span);
        }
        let shown = self.tr.ty(pipe.item, span)?;
        if let (Src::Local { call }, true) = (&pipe.src, pipe.stages.is_empty() && !from_back) {
            return Ok(call.clone());
        }
        let (done, skip) = (self.made(), self.made());
        let given = pipe.item;
        let text = self.enclosed("loop", vec![done], Some(skip), Some(&format!("Option<{shown}>")), |cx| {
            cx.empty_breaks(|cx| {
                cx.heads(pipe, done, span)?;
                let item = cx.step(pipe, done, from_back, span)?;
                let counted;
                let pipe = if from_back {
                    counted = cx.counted_back(pipe, span)?;
                    &counted
                } else {
                    pipe
                };
                let t = cx.source_item(pipe);
                let (item, _) = cx.through(pipe, item, t, skip, done, "x", span)?;
                let item = cx.passed(&item, given);
                cx.push(format!("break .Some({item})"));
                Ok(())
            })
        })?;
        let name = self.fresh("next");
        self.push(format!("let {name}: Option<{shown}> = {text}"));
        Ok(if self.tr.is_copy(pipe.item) || pipe.item.is_ref() { name } else { format!("move {name}") })
    }

    /// The stages for an item that was just taken from the back.
    fn counted_back(&mut self, pipe: &Pipe<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let mut pipe = pipe.clone();
        for at in 0..pipe.stages.len() {
            match &pipe.stages[at] {
                Stage::Enumerate(var, false) => {
                    // Its number is that of all items before it.
                    let before = Pipe { stages: pipe.stages[..at].to_vec(), ..pipe.clone() };
                    let Some(left) = self.length(&before)? else {
                        return no(span, "`next_back` of an `enumerate` without a length");
                    };
                    let index = self.temp("index", "u64", &format!("{var} + {left}"));
                    pipe.stages[at] = Stage::Enumerate(index, false);
                }
                Stage::Enumerate(_, true)
                | Stage::Skip(_)
                | Stage::Take(_)
                | Stage::SkipWhile(..)
                | Stage::StepBy(..) => {
                    return no(span, "`next_back` of an iterator that counts its items");
                }
                _ => {}
            }
        }
        Ok(pipe)
    }

    /// Within `f`, a bare `break` that leaves the loop gives `.None`.
    fn empty_breaks(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let (lines, ()) = self.buffer(f)?;
        for line in lines {
            self.push(none_breaks(&line));
        }
        Ok(())
    }

    /// Run `body` for each item. `breaks` and `continues` name the loop.
    pub fn each(
        &mut self,
        pipe: Pipe<'tcx>,
        breaks: Vec<Target>,
        continues: Option<Target>,
        hint: &str,
        span: Span,
        body: Body<'_, 'a, 'tcx>,
    ) -> R<()> {
        let folds = continues.is_none() && breaks.is_empty();
        if folds && self.zip_acts(&pipe) {
            return no(span, "a `zip` whose first part changes something for each item");
        }
        let mut pipe = pipe;
        if continues.is_none() {
            self.pin(&mut pipe, Some(span), span)?;
        }
        self.prepare(&mut pipe);
        let pipe = pipe;
        let done = self.made();
        let skip = match continues {
            Some(target) => target,
            None => self.made(),
        };
        let mut breaks = breaks;
        breaks.push(done);
        let t = self.source_item(&pipe);
        let last = pipe.stages.is_empty();
        let hint_ = if last { hint } else { "x" };
        macro_rules! lines {
            ($head:expr, |$cx:ident| $item:expr) => {{
                let head = $head;
                let text = self.enclosed(&head, breaks, Some(skip), None, |$cx| {
                    $cx.heads(&pipe, done, span)?;
                    let item = $item;
                    let (item, _) = $cx.through(&pipe, item, t, skip, done, hint, span)?;
                    body($cx, item)
                })?;
                self.push(text);
                return Ok(());
            }};
        }
        if pipe.live {
            lines!("loop".to_owned(), |cx| cx.step(&pipe, done, false, span)?);
        }
        if let Some((count, at)) = matches!(pipe.src, Src::Zip(..))
            .then(|| self.indexed(&Pipe { stages: Vec::new(), ..pipe.clone() }))
            .flatten()
        {
            let i = self.fresh("i");
            lines!(format!("for {i} in 0..{}", atom(&count)), |_cx| at.replace('\u{1}', &i));
        }
        match &pipe.src {
            Src::Slice { base, lo, hi, back } => {
                let whole = lo.is_empty() && hi.is_empty();
                let whole_base = if whole {
                    base.clone()
                } else {
                    format!(
                        "{base}[{}..{}]",
                        if lo.is_empty() { "0" } else { lo },
                        if hi.is_empty() { format!("{base}.len()") } else { hi.clone() }
                    )
                };
                if *back {
                    let end = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                    let base = if base.starts_with("rs.") {
                        let shown = self.tr.ty(pipe_element(t), span)?;
                        self.temp("items", &list_of(&shown, base), base)
                    } else {
                        base.clone()
                    };
                    let i = self.temp("i", "u64", &end);
                    lines!(format!("while {i} > {}", if lo.is_empty() { "0" } else { lo }), |cx| {
                        cx.push(format!("{i} -= 1"));
                        if is_mut(t) {
                            let at = cx.temp("at", "u64", &i);
                            format!("{base}[{at}]")
                        } else {
                            cx.hold(&format!("{base}[{i}]"), t, hint_, span)?
                        }
                    });
                }
                // A text that becomes a key.
                let keyed = t.is_ref()
                    && whole
                    && self.tr.adt_is(t.peel_refs(), "String")
                    && matches!(pipe.stages.first(), Some(Stage::Enumerate(_, false)))
                    && matches!(pipe.item.kind(), ty::Tuple(ts) if ts.first().is_some_and(|t| t.is_ref() && t.peel_refs().is_str()));
                let counted = matches!(pipe.stages.first(), Some(Stage::Enumerate(_, false)))
                    && whole
                    && !base.starts_with("rs.")
                    // Blood ties the views of texts in `base[i]` to the turn of the loop.
                    && !matches!(t.peel_refs().kind(), ty::Tuple(ts) if !is_mut(t)
 && (self.tr.owns_text(t.peel_refs()) || ts.iter().any(|t| self.tr.adt_is(t, "String"))))
                    && !keyed;
                if is_mut(t) || counted {
                    let i = self.fresh("i");
                    let end = if hi.is_empty() { format!("{base}.len()") } else { hi.clone() };
                    let start = if lo.is_empty() { "0" } else { lo };
                    if counted && let Some(Stage::Enumerate(var, _)) = pipe.stages.first() {
                        // The loop counts by itself.
                        let unused = format!("let {var}: u64 = 0");
                        self.out.retain(|l| *l != unused);
                        let mut rest = pipe.clone();
                        rest.stages.remove(0);
                        let pair = Ty::new_tup(self.tr.tcx, &[self.tr.tcx.types.usize, t]);
                        self.items.insert(i.clone());
                        let base = base.clone();
                        let text =
                            self.enclosed(&format!("for {i} in {start}..{end}"), breaks, Some(skip), None, |cx| {
                                cx.heads(&rest, done, span)?;
                                // A name for an array would be a copy, which no view of it outlives.
                                let item = if is_mut(t) || t.is_ref() && t.peel_refs().is_array() {
                                    format!("{base}[{i}]")
                                } else {
                                    cx.hold(&format!("{base}[{i}]"), t, "x", span)?
                                };
                                let (item, _) =
                                    cx.through(&rest, format!("({i}, {item})"), pair, skip, done, hint, span)?;
                                body(cx, item)
                            })?;
                        self.push(text);
                        return Ok(());
                    }
                    lines!(format!("for {i} in {start}..{end}"), |_cx| format!("{base}[{i}]"));
                }
                let name = self.fresh(hint_);
                let of = t.builtin_deref(true).unwrap_or(t);
                if keyed && self.is_path(&whole_base) {
                    let text = self.fresh("text");
                    lines!(format!("for {text} in {whole_base}"), |cx| {
                        cx.push(format!("let {name}: view str = {text}"));
                        name
                    });
                }
                let of_refs = self.tr.adt_is(of, "Vec") && crate::models::generic_first(of).is_ref();
                let cells = t.is_ref() && self.tr.holds_cell(of, &mut std::collections::HashSet::new());
                let cows = t.is_ref()
                    && (self.tr.cow_of(of).is_some()
                        || self.tr.keeps_cow(of)
                        || matches!(of.kind(), ty::Tuple(ts) if ts.iter().any(|t| self.tr.holds_cow(t))))
                    && self.tr.refers(pipe.item);
                let beside = whole && t.is_ref() && self.changes_beside(&whole_base);
                if whole && (of_refs || cells || cows || beside) && self.is_path(&whole_base) {
                    // Blood takes the lists for what the views in them are of, and would copy a cell. It
                    // ties what a function finds in an enum to the variable of the loop, and holds all of a
                    // struct with views while it reads a list in it.
                    let i = self.fresh("i");
                    let shown = self.tr.ty(of, span)?;
                    // It would copy an item of a slice of a slice, too.
                    let whole_base = if cells && whole_base.contains("..") || cows && whole_base.ends_with("..]") {
                        self.temp("part", &format!("[{shown}]"), &whole_base)
                    } else {
                        whole_base
                    };
                    let mode = if self.tr.by_value(of) || shown.starts_with("view ") { "" } else { "view " };
                    lines!(format!("for {i} in 0..{whole_base}.len()"), |cx| {
                        cx.push(format!("let {name}: {mode}{shown} = {whole_base}[{i}]"));
                        cx.items.insert(name.clone());
                        name
                    });
                }
                let texts = matches!(of.kind(), ty::Array(item, _) if self.tr.adt_is(*item, "String")) && t.is_ref();
                // A view of a path that leaves the function is one of the list only if the place says so.
                let leaves = self.tr.named(of) == Some(crate::paths::Named::PathBuf)
                    && t.is_ref()
                    && self.output.is_some_and(|t| self.tr.refers(t));
                let parts = t.is_ref() && self.keeps_parts(of);
                if (texts || leaves || parts || self.tr.has_boxed_once(of.peel_refs())) && self.is_path(&whole_base) {
                    // Blood passes such an item to a function only by its place.
                    let i = self.fresh("i");
                    lines!(format!("for {i} in 0..{whole_base}.len()"), |_cx| format!("{whole_base}[{i}]"));
                }
                if let Some((list, start, end)) = split_slice(&whole_base).filter(|(list, ..)| self.is_path(list))
                    && of.is_ref()
                    && of.peel_refs().is_str()
                    && self.output.is_some_and(|t| self.tr.refers(t))
                {
                    // Blood takes a view that leaves the function for one of the part, not of the text.
                    let i = self.fresh("i");
                    let start = if start.is_empty() { "0" } else { &start };
                    let end = if end.is_empty() { format!("{list}.len()") } else { end };
                    // Rust checks the bounds first.
                    self.push(format!("let _ = {whole_base}.len()"));
                    lines!(format!("for {i} in {start}..{end}"), |cx| {
                        cx.push(format!("let {name}: view str = {list}[{i}]"));
                        name
                    });
                }
                self.items.insert(name.clone());
                let refs = format!("let {whole_base}: [view ");
                let refs = t.is_ref() && self.out.iter().any(|l| l.starts_with(&refs));
                if (of.is_ref() || refs) && !of.peel_refs().is_str() && !of.peel_refs().is_slice() {
                    self.see_view(&name);
                }
                if t.is_ref() && of.ref_mutability() != Some(ty::Mutability::Mut) {
                    let shown = if self.tr.is_unsized_name(of) { "[u8]".into() } else { self.tr.ty(of, span)? };
                    self.note_turn(&name, t, shown);
                }
                // Blood takes a loop over the list itself for one that could move its items, which
                // are lent if the list is referred to or holds texts.
                let texts =
                    crate::exprs::is_name(&whole_base) && self.tr.adt_is(of, "String") && !self.is_view(&whole_base);
                let part = if texts || whole && self.referred.contains(base) { "[..]" } else { "" };
                lines!(format!("for {name} in {whole_base}{part}"), |_cx| name)
            }
            Src::Range { lo, hi, inclusive, t: shown, back, .. } => {
                let start =
                    if is_literal(lo) && is_literal(hi) && shown != "u64" { format!("{lo}{shown}") } else { atom(lo) };
                if *back {
                    let (from, to) = (self.held_bound(lo, shown), self.held_bound(hi, shown));
                    if *inclusive {
                        // Counting down past the least value would wrap.
                        let least = if is_literal(&from) { format!("{from}{shown}") } else { from.clone() };
                        let more = self.temp("more", "bool", &format!("{least} <= {to}"));
                        let i = self.temp("next", shown, &to);
                        lines!(format!("while {more}"), |cx| {
                            let name = cx.temp(hint_, shown, &i);
                            cx.items.insert(name.clone());
                            cx.push(format!("if {i} == {from} {{ {more} = false }} else {{ {i} -= 1 }}"));
                            name
                        });
                    }
                    let i = self.temp("next", shown, &to);
                    lines!(format!("while {i} > {from}"), |cx| {
                        cx.push(format!("{i} -= 1"));
                        let name = cx.temp(hint_, shown, &i);
                        cx.items.insert(name.clone());
                        name
                    });
                }
                let name = self.fresh(hint_);
                self.items.insert(name.clone());
                lines!(format!("for {name} in {start}{}{}", if *inclusive { "..=" } else { ".." }, atom(hi)), |_cx| {
                    name
                })
            }
            Src::Owned { vec } => {
                let name = self.fresh(hint_);
                self.items.insert(name.clone());
                if self.tr.holds_view(t) && !self.tr.is_copy(t) {
                    // Blood ties the references in an item that a loop takes to the list.
                    let item = name.clone();
                    let text = self.enclosed(&format!("for {name} in move {vec}"), breaks, Some(skip), None, |cx| {
                        cx.heads(&pipe, done, span)?;
                        let (item, _) = cx.through(&pipe, item, t, skip, done, hint, span)?;
                        body(cx, item)
                    })?;
                    let given = self.output.is_some_and(|t| self.tr.refers(t));
                    let kept = !given && !["move", "mut"].iter().any(|how| has_words(&text, &format!("{how} {name}")));
                    self.push(if kept { text.replacen(" in move ", " in ", 1) } else { text });
                    return Ok(());
                }
                lines!(format!("for {name} in move {vec}"), |_cx| name)
            }
            Src::Pieces { base, size, windows, exact, back, .. } => {
                let i = self.fresh("k");
                let count = self.length(&Pipe { stages: Vec::new(), ..pipe.clone() })?.unwrap();
                let at = |i: &str| {
                    let start = if *windows { i.to_owned() } else { format!("{i} * {size}") };
                    if *windows || *exact {
                        format!("{base}[{start}..{start} + {size}]")
                    } else {
                        format!("{base}[{start}..rs.min_u64({start} + {size}, {base}.len())]")
                    }
                };
                if *back {
                    let i = self.temp("k", "u64", &count);
                    lines!(format!("while {i} > 0"), |cx| {
                        cx.push(format!("{i} -= 1"));
                        cx.hold(&at(&i), t, hint_, span)?
                    });
                }
                lines!(format!("for {i} in 0..{count}"), |cx| cx.hold(&at(&i), t, hint_, span)?)
            }
            Src::Maybe { value } => {
                // At most one turn.
                let name = self.fresh(hint_);
                self.items.insert(name.clone());
                let value = value.clone();
                // There is no next turn, so going on is leaving.
                breaks.push(skip);
                let text = self.enclosed("loop", breaks, None, None, |cx| {
                    let value = if value == ".None" {
                        let shown = cx.tr.ty(t, span)?;
                        format!("Option<{shown}>.None")
                    } else if value.contains('{') {
                        format!("({value})")
                    } else {
                        value
                    };
                    match value.strip_prefix(".Some(").and_then(|v| v.strip_suffix(')')).filter(|v| is_literal(v)) {
                        Some(v) => {
                            let shown = cx.tr.ty(t, span)?;
                            cx.push(format!("let {name}: {shown} = {v}"));
                        }
                        None if t.is_ref()
                            && crate::arm_parts::is_local(t.peel_refs())
                            && value.contains('.')
                            && cx.is_path(&value)
                            && (cx.result_keeps() || cx.adds_references()) =>
                        {
                            // What such a pattern finds is a view of the variable alone.
                            let shown = cx.tr.ty(t.peel_refs(), span)?;
                            cx.push(format!("if {value} is .None {{ break }}"));
                            cx.push(format!("let {name}: view {shown} = rs.payload({value})"));
                        }
                        None => cx.push(format!("let .Some({name}) = {value} else {{ break }}")),
                    }
                    cx.heads(&pipe, done, span)?;
                    let (lines, ()) = cx.buffer(|cx| {
                        let (item, _) = cx.through(&pipe, name, t, skip, done, hint, span)?;
                        body(cx, item)
                    })?;
                    for line in lines {
                        cx.push(crate::gaps::single_turn_only(&line));
                    }
                    cx.push("break");
                    Ok(())
                })?;
                self.push(text);
                Ok(())
            }
            Src::Repeat { value, left: Some(n) } => {
                let i = self.fresh("k");
                lines!(format!("for {i} in 0..{}", atom(&unsuffixed(n))), |_cx| value.clone())
            }
            Src::Chain(a, b) => {
                let text = self.enclosed("loop", breaks, None, None, |cx| {
                    for part in [a, b] {
                        let mut part = (**part).clone();
                        part.stages.extend(Self::untils(&pipe));
                        cx.each(part, Vec::new(), Some(skip), hint_, span, &mut |cx, item| {
                            let (item, _) = cx.through(&pipe, item, t, skip, done, hint, span)?;
                            body(cx, item)
                        })?;
                    }
                    cx.push("break");
                    Ok(())
                })?;
                self.push(single_turn(text));
                Ok(())
            }
            Src::Flat(outer, clo) => {
                let mut whole = (**outer).clone();
                whole.stages.extend(Self::untils(&pipe));
                self.each(whole, breaks, None, "x", span, &mut |cx, item| {
                    let mut inner = match clo {
                        Some(clo) => cx.flat_inner(clo, item, outer.item, span)?,
                        None => cx.item_pipe(item, outer.item, span)?,
                    };
                    if folds && cx.zip_acts(&inner) {
                        return no(span, "a `zip` whose first part changes something for each item");
                    }
                    inner.stages.extend(Self::untils(&pipe));
                    cx.each(inner, Vec::new(), Some(skip), hint_, span, &mut |cx, item| {
                        let (item, _) = cx.through(&pipe, item, t, skip, done, hint, span)?;
                        body(cx, item)
                    })
                })
            }
            // Its place is one in loops, which can't be kept: the other side goes along.
            Src::Zip(a, b) if matches!(a.src, Src::Flat(..)) => {
                let mut b = (**b).clone();
                self.settle(&mut b)?;
                let mut a = (**a).clone();
                a.stages.extend(Self::untils(&pipe));
                self.each(a, breaks, Some(skip), "x", span, &mut |cx, item| {
                    let other = cx.live_item(&b, done, span)?;
                    let (item, _) = cx.through(&pipe, format!("({item}, {other})"), t, skip, done, hint, span)?;
                    body(cx, item)
                })
            }
            // Blood ties the views in an item to the list it is popped from, so the loop goes over the list.
            Src::Zip(a, b)
                if matches!((&a.src, &b.src), (Src::Slice { .. }, Src::Owned { .. }))
                    && !b.live
                    && b.stages.is_empty()
                    && a.stages.iter().all(|s| matches!(s, Stage::Cloned))
                    && self.tr.refers(b.item)
                    && self.tr.dropped(b.item) == crate::host::Dropped::Never =>
            {
                let mut a = (**a).clone();
                self.settle(&mut a)?;
                let mut b = (**b).clone();
                b.stages.extend(Self::untils(&pipe));
                self.each(b, breaks, Some(skip), "x", span, &mut |cx, item| {
                    let other = cx.live_item(&a, done, span)?;
                    let (item, _) = cx.through(&pipe, format!("({other}, {item})"), t, skip, done, hint, span)?;
                    body(cx, item)
                })
            }
            _ => {
                let mut pipe = pipe.clone();
                self.settle(&mut pipe)?;
                breaks.pop();
                self.each(pipe, breaks, Some(skip), hint, span, body)
            }
        }
    }

    fn held_bound(&mut self, text: &str, t: &str) -> String {
        if is_literal(text) { text.to_owned() } else { self.temp("bound", t, text) }
    }

    /// The iterator that a `flat_map` closure returns.
    pub fn flat_inner(&mut self, clo: &Clo<'tcx>, item: String, t: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        if let Clo::Runs { run, offset, at } = clo {
            return self.checked_run((run, offset, at), item, t, span);
        }
        let output = self.closure_sig(clo, span)?.1;
        let whole = self.tr.is_iterator(output) && !self.tr.stored_iterator(output);
        if let Clo::Item { def, .. } = clo
            && let Some(make) = text_parts(&self.std_name(*def))
        {
            let given = self.item_of(output);
            let base = self.temp("parts", "Vec<view str>", &format!("{make}({item})"));
            let src = Src::Slice { base, lo: String::new(), hi: String::new(), back: false };
            return Ok(Pipe { src, stages: Vec::new(), item: given, from: given, live: false });
        }
        if matches!(clo, Clo::Item { def, .. } if self.std_name(*def) == "IntoIterator::into_iter") && t.is_adt() {
            return self.item_pipe(item, t, span);
        }
        if matches!(clo, Clo::Inline { .. }) || whole && matches!(clo, Clo::Item { .. }) {
            return self.apply_with(clo, vec![(item, t)], span, |cx, body| cx.into_pipe_any(body));
        }
        let text = self.apply(clo, vec![(item, t)], span)?;
        self.item_pipe(text, output, span)
    }

    /// The items of a value that is itself an item.
    pub fn item_pipe(&mut self, text: String, t: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let tcx = self.tr.tcx;
        let of = t.peel_refs();
        if !t.is_ref() && self.tr.stored_iterator(t) {
            let shown = self.tr.ty(t, span)?;
            let place = self.temp("iter", &shown, &text);
            let item = self.item_of(t);
            let src = Src::Local { call: format!("rs.IntoIter.next(mut {place})") };
            return Ok(Pipe { src, stages: Vec::new(), item, from: item, live: false });
        }
        if let ty::Adt(def, _) = of.kind()
            && def.did().is_local()
        {
            // The crate's own `into_iter` says what its items are.
            let into = tcx.lang_items().into_iter_fn().unwrap();
            let (def, args) = self.resolve(into, tcx.mk_args(&[t.into()]), span)?;
            if !def.is_local() {
                return no(span, format!("flattening `{t}`"));
            }
            let text = self.hold(&text, t, "whole", span)?;
            return self.apply_with(&Clo::Item { def, args }, vec![(text, t)], span, |cx, body| cx.into_pipe_any(body));
        }
        if let ty::Adt(_, args) = of.kind()
            && self.tr.adt_is(of, "Range")
            && !args.type_at(0).is_char()
            && let Some(number) = self.int_name(args.type_at(0))
        {
            let range = self.hold(&text, t, "range", span)?;
            let (lo, hi) = (format!("{range}.start"), format!("{range}.end"));
            let src = Src::Range { lo, hi, inclusive: false, t: number, back: false, open: String::new() };
            return Ok(Pipe { src, stages: Vec::new(), item: args.type_at(0), from: args.type_at(0), live: false });
        }
        let item = match of.kind() {
            ty::Array(item, _) | ty::Slice(item) => *item,
            ty::Adt(_, args) if ["Vec", "Option", "Result"].iter().any(|n| self.tr.adt_is(of, n)) => args.type_at(0),
            _ => return no(span, format!("flattening `{t}`")),
        };
        let shown = if t.is_ref() { Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, item) } else { item };
        let src = if self.tr.adt_is(of, "Option") {
            Src::Maybe { value: self.passed(&text, t) }
        } else if self.tr.adt_is(of, "Result") {
            Src::Maybe { value: format!("std.Result.ok({})", self.passed(&text, t)) }
        } else {
            let base = self.hold(&text, t, "items", span)?;
            if t.is_ref() || self.tr.is_copy(item) {
                Src::Slice { base, lo: String::new(), hi: String::new(), back: false }
            } else {
                Src::Owned { vec: base }
            }
        };
        Ok(Pipe { src, stages: Vec::new(), item: shown, from: shown, live: false })
    }

    /// What a `for` loop goes through, the pattern for an item, the body and the scopes of the loop.
    pub fn loop_parts(&self, e: &thir::Expr<'tcx>) -> Option<(ExprId, thir::Pat<'tcx>, ExprId, Vec<Target>)> {
        let thir = self.thir.clone();
        let ExprKind::Match { scrutinee, arms, .. } = &e.kind else { return None };
        let ExprKind::Call { args, .. } = &thir[self.peel(*scrutinee)].kind else { return None };
        let whole = self.peel(thir[arms[0]].body);
        let ExprKind::Loop { body } = &thir[whole].kind else { return None };
        // loop { match next(&mut iter) { None => break, Some(pat) => body } }
        let mut turn = self.peel(*body);
        while let ExprKind::Block { block } = &thir[turn].kind {
            let b = &thir[*block];
            turn = match (b.stmts.first(), b.expr) {
                (_, Some(e)) => self.peel(e),
                (Some(s), None) => match &thir[*s].kind {
                    thir::StmtKind::Expr { expr, .. } => self.peel(*expr),
                    _ => return None,
                },
                _ => return None,
            };
        }
        let ExprKind::Match { arms: inner, .. } = &thir[turn].kind else { return None };
        let some = inner
            .iter()
            .map(|a| &thir[*a])
            .find(|a| matches!(&a.pattern.kind, PatKind::Variant { subpatterns, .. } if !subpatterns.is_empty()));
        let some = some?;
        let PatKind::Variant { subpatterns, .. } = &some.pattern.kind else { return None };
        Some((args[0], subpatterns[0].pattern.clone(), some.body, self.scopes_of(whole)))
    }

    /// `for pat in e { body }`
    pub fn for_loop(&mut self, e: ExprId) -> R<()> {
        let span = self.span(e);
        let Some((from, pat, body, scopes)) = self.loop_parts(&self.thir[e]) else { return no(span, "a `for` loop") };
        let pat = &pat;
        // What follows the places is a loop of its own.
        let mut from = from;
        if let Some((name, args)) = self.lookup_call(from)
            && name == "Iterator::chain"
            && self.loop_over_places(args[0], pat, body, &scopes, span)?
        {
            from = args[1];
        }
        if self.loop_over_places(from, pat, body, &scopes, span)?
            || self.loop_over_children(from, pat, body, &scopes, span)?
        {
            return Ok(());
        }
        let hint = name_of(pat);
        let turns = |cx: &mut Self, mut pipe: Pipe<'tcx>| {
            cx.pin(&mut pipe, Some(span), span)?;
            let pipe = cx.looped(pipe, from, pat, body, &scopes, span)?;
            let item = pipe.item;
            cx.each(pipe, scopes.clone(), scopes.first().copied(), &hint, span, &mut |cx, text| {
                cx.bind(pat, &text, item)?;
                let lines = cx.body(body, true)?;
                cx.out.extend(lines);
                Ok(())
            })
        };
        if let Some(perhaps) = self.flattened(from) {
            return self.each_carried(perhaps, span, turns);
        }
        let pipe = self.into_pipe_any(from)?;
        let vars = self.vars.clone();
        turns(self, pipe)?;
        self.vars = vars;
        Ok(())
    }

    fn clo_hint(&self, clo: &Clo<'tcx>) -> String {
        if let Clo::Inline { def, .. } = clo
            && let Ok((thir, _)) = self.tr.tcx.thir_body(*def)
            && let Some(Some(pat)) = thir.borrow().params.iter().nth(1).map(|p| p.pat.clone())
        {
            return name_of(&pat);
        }
        "x".into()
    }

    /// Whether the closure takes its item by one name.
    fn names_whole(&self, clo: &Clo<'tcx>) -> bool {
        let Clo::Inline { def, .. } = clo else { return false };
        let Ok((thir, _)) = self.tr.tcx.thir_body(*def) else { return false };
        let thir = thir.borrow();
        let pat = thir.params.iter().nth(1).and_then(|p| p.pat.as_ref());
        pat.is_some_and(|p| matches!(p.kind, PatKind::Binding { subpattern: None, .. }))
    }

    /// A tuple of variables as one variable: a view of it would move its parts.
    fn whole_item(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if split_tuple(x).is_none() {
            return Ok(x.to_owned());
        }
        let shown = self.tr.ty(t, span)?;
        let text = self.passed(x, t);
        Ok(self.temp("item", &shown, &text))
    }

    /// Methods of `Iterator` that finish the iteration.
    pub fn consume(&mut self, method: &str, e: ExprId, args: &[ExprId], span: Span) -> R<Option<String>> {
        let t = self.et(e);
        let known = [
            "next",
            "next_back",
            "peek",
            "next_if",
            "next_if_eq",
            "collect",
            "sum",
            "product",
            "count",
            "for_each",
            "fold",
            "any",
            "all",
            "find",
            "find_map",
            "position",
            "rposition",
            "max",
            "min",
            "max_by_key",
            "min_by_key",
            "max_by",
            "min_by",
            "last",
            "nth",
            "unzip",
            "partition",
            "try_fold",
            "try_for_each",
            "eq",
            "ne",
            "reduce",
            "len",
            "is_sorted",
            "is_sorted_by_key",
            "rfind",
            "cmp",
            "lt",
            "size_hint",
        ];
        if !known.contains(&method) {
            return no(span, format!("`Iterator::{method}`"));
        }
        if method == "collect"
            && let Some(text) = self.decoded(args[0], t, span)?
        {
            return Ok(Some(text));
        }
        if method == "collect"
            && let Some(text) = self.gathered(e, args[0], t, span)?
        {
            return Ok(Some(text));
        }
        let mut pipe =
            if matches!(method, "eq" | "ne" | "cmp") { self.into_pipe_any(args[0])? } else { self.pipeline(args[0])? };
        pipe = self.ended(pipe, method, e, span)?;
        // What stops early would run closures for nothing.
        let stops = matches!(method, "any" | "all" | "find" | "find_map" | "position" | "len");
        if self.tr.is_parallel(self.et(args[0])) && !stops {
            pipe = self.in_tasks(pipe, span)?;
            if method == "collect"
                && self.tr.adt_is(t, "Vec")
                && let Some(list) = self.done_list(&pipe)
            {
                return Ok(Some(list));
            }
        }
        if method == "is_sorted_by_key" {
            let clo = self.closure_of(args[1])?;
            let key = self.closure_sig(&clo, span)?.1;
            pipe.stages.push(Stage::Map(clo, key));
            pipe.item = key;
        }
        let item = pipe.item;
        let copy = self.tr.is_copy(item) || item.is_ref();
        let tcx = self.tr.tcx;
        let by_ref = |t| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
        Ok(Some(match method {
            "next" => self.pull(&pipe, false, span)?,
            "next_back" => self.pull(&pipe, true, span)?,
            "peek" => {
                let Src::Peek { inner, slot } = &pipe.src else { return no(span, "`peek`") };
                let (mut lines, text) = self.buffer(|cx| cx.pull(inner, false, span))?;
                lines.push(format!("{slot} = .Some({text})"));
                self.push(format!("if {slot} is .None {}", braces(&lines)));
                let shown = self.tr.ty(t, span)?;
                if !copy {
                    let of = self.tr.ty(item, span)?;
                    // An arm that makes a new `Option` can't lend what it matched.
                    return Ok(Some(self.temp("peek", &shown, &format!("rs.look_ahead<{of}>({slot})"))));
                }
                let some = "found";
                self.temp("peek", &shown, &format!("match {slot} {{\n.Some({some}) => {some}\n.None => .None\n}}"))
            }
            "next_if" | "next_if_eq" => {
                let Src::Peek { inner, slot } = &pipe.src else { return no(span, "`next_if`") };
                let shown = self.tr.ty(item, span)?;
                let (mut lines, text) = self.buffer(|cx| cx.pull(inner, false, span))?;
                lines.push(format!("{slot} = .Some({text})"));
                self.push(format!("if {slot} is .None {}", braces(&lines)));
                let found = self.temp("found", &format!("Option<{shown}>"), ".None");
                let x = self.fresh("x");
                let (mut lines, keep) = self.buffer(|cx| {
                    if method == "next_if" {
                        let clo = cx.closure_of(args[1])?;
                        cx.apply(&clo, vec![(x.clone(), by_ref(item))], span)
                    } else {
                        let other = cx.view(args[1])?;
                        Ok(format!("{x} == {}", atom(&other)))
                    }
                })?;
                if !copy {
                    let kept = self.temp("kept", "bool", "false");
                    lines.push(format!("{kept} = {keep}"));
                    self.push(format!("if {slot} is .Some(.Some({x})) {}", braces(&lines)));
                    self.push(format!("if {kept} {{ {found} = rs.taken(std.mem.replace(mut {slot}, .None)) }}"));
                    return Ok(Some(format!("move {found}")));
                }
                lines.push(format!("if {keep} {{\n{slot} = .None\n{found} = .Some({x})\n}}"));
                self.push(format!("if {slot} is .Some(.Some({x})) {}", braces(&lines)));
                found
            }
            "collect" => self.collect(pipe, t, span)?,
            "len" => match self.length(&pipe)? {
                Some(text) => text,
                None => match self.own_length(&pipe, self.et(args[0]).peel_refs(), span)? {
                    Some(text) => text,
                    None => return no(span, "the length of this iterator"),
                },
            },
            "size_hint" => match self.length(&pipe)? {
                Some(n) => format!("({n}, Option<u64>.Some({n}))"),
                None => {
                    // `from_fn` promises nothing, and nor does what maps or drops its items.
                    if matches!(&pipe.src, Src::Calls { given, .. } if given.is_empty())
                        && pipe.stages.iter().all(|s| matches!(s, Stage::Map(..) | Stage::Filter(_)))
                    {
                        return Ok(Some("(0, Option<u64>.None)".into()));
                    }
                    // Stages that may drop items leave only the upper bound.
                    let mut most = pipe.clone();
                    let drops = most.stages.len();
                    most.stages.retain(|s| {
                        !matches!(
                            s,
                            Stage::Filter(_) | Stage::FilterMap(..) | Stage::TakeWhile(..) | Stage::SkipWhile(..)
                        )
                    });
                    match self.length(&most)? {
                        Some(n) if most.stages.len() < drops => format!("(0, Option<u64>.Some({n}))"),
                        _ => return no(span, "`size_hint` of this iterator"),
                    }
                }
            },
            "count" => {
                if !pipe.live
                    && let Some(text) = self.length(&pipe)?
                    && pipe.stages.is_empty()
                    && !self.items_act(&pipe, true)
                {
                    return Ok(Some(text));
                }
                let count = self.temp("count", "u64", "0");
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, _| {
                    cx.push(format!("{count} += 1"));
                    Ok(())
                })?;
                count
            }
            "sum" | "product" => {
                let shown = self.tr.ty(t, span)?;
                let zero = match t.kind() {
                    ty::Float(_) if method == "sum" => "-0.0".to_owned(),
                    ty::Float(_) => "1.0".to_owned(),
                    _ => self.tr.scalar(t, u128::from(method == "product")),
                };
                if !matches!(t.kind(), ty::Int(_) | ty::Uint(_) | ty::Float(ty::FloatTy::F32 | ty::FloatTy::F64)) {
                    return no(span, format!("a sum of `{t}`"));
                }
                let total = self.temp(if method == "sum" { "total" } else { "product" }, &shown, &zero);
                let op = if method == "sum" { rustc_middle::mir::BinOp::Add } else { rustc_middle::mir::BinOp::Mul };
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                    let line = if cx.is_wide(t) {
                        let value = cx.binary(op, t, t, &total, &x, span)?;
                        format!("{total} = {value}")
                    } else {
                        format!("{total} {}= {x}", if method == "sum" { "+" } else { "*" })
                    };
                    cx.push(line);
                    Ok(())
                })?;
                total
            }
            "for_each" => {
                let clo = self.closure_of(args[1])?;
                let hint = self.clo_hint(&clo);
                self.each(pipe, Vec::new(), None, &hint, span, &mut |cx, x| {
                    let text = cx.apply(&clo, vec![(x, item)], span)?;
                    if text != "()" {
                        cx.push(text);
                    }
                    Ok(())
                })?;
                "()".into()
            }
            "fold" | "reduce" => {
                let fold = method == "fold";
                let clo_at = if fold { 2 } else { 1 };
                let at = if fold { t } else { item };
                let shown = self.tr.ty(at, span)?;
                let acc = if fold {
                    let init = self.val(args[1])?;
                    self.temp("acc", &shown, &init)
                } else {
                    self.settle(&mut pipe)?;
                    let first = self.pull(&pipe, false, span)?;
                    self.temp("acc", &format!("Option<{shown}>"), &first)
                };
                let clo = self.closure_of(args[clo_at])?;
                if fold {
                    let copy = self.tr.is_copy(at);
                    self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                        let given = if copy { acc.clone() } else { format!("move {acc}") };
                        let given = if copy { given } else { cx.temp("before", &shown, &given) };
                        let text = cx.apply(&clo, vec![(given, at), (x, item)], span)?;
                        cx.push(format!("{acc} = {}", unsuffixed(&text)));
                        Ok(())
                    })?;
                    return Ok(Some(if copy { acc } else { format!("move {acc}") }));
                }
                if !copy {
                    return no(span, "`reduce` of values that are not `Copy`");
                }
                let fused = pipe.is_fused();
                let (lines, ()) = self.buffer(|cx| {
                    cx.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                        let before = cx.fresh("before");
                        cx.push(format!("let .Some({before}) = {acc} else {{ break }}"));
                        let text = cx.apply(&clo, vec![(before, item), (x, item)], span)?;
                        cx.push(format!("{acc} = .Some({text})"));
                        Ok(())
                    })
                })?;
                if fused {
                    self.out.extend(lines);
                } else {
                    // Rust asks for no more after a first `None`.
                    self.push(format!("if {acc} is .Some(_) {}", braces(&lines)));
                }
                acc
            }
            "any" | "all" => {
                let clo = self.closure_of(args[1])?;
                let hint = self.clo_hint(&clo);
                let any = method == "any";
                let found = self.temp(if any { "found" } else { "holds" }, "bool", if any { "false" } else { "true" });
                let end = self.made();
                self.each(pipe, vec![end], None, &hint, span, &mut |cx, x| {
                    let test = cx.apply(&clo, vec![(x, item)], span)?;
                    let (mut lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                    lines.insert(0, format!("{found} = {any}"));
                    cx.push(format!("if {} {}", if any { condition(&test) } else { negated(&test) }, braces(&lines)));
                    Ok(())
                })?;
                found
            }
            "find" | "find_map" | "position" | "rfind" | "rposition" => {
                let clo = self.closure_of(args[1])?;
                let hint = self.clo_hint(&clo);
                if method.starts_with('r') {
                    if method == "rposition" {
                        pipe.stages.push(Stage::Enumerate(String::new(), false));
                    }
                    pipe = self.reversed(pipe, span)?;
                }
                let shown = self.tr.ty(t, span)?;
                let found = self.temp("found", &shown, ".None");
                let index = if method == "position" { self.temp("index", "u64", "0") } else { String::new() };
                let end = self.made();
                self.each(pipe, vec![end], None, &hint, span, &mut |cx, x| {
                    let (mut lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                    if method == "find_map" {
                        let text = cx.apply(&clo, vec![(x, item)], span)?;
                        cx.push(format!("{found} = {text}"));
                        cx.push(format!("if {found} is .Some(_) {}", braces(&lines)));
                        return Ok(());
                    }
                    let (x, given, at) = match method {
                        "rposition" => {
                            let parts = split_tuple(&x).unwrap();
                            (parts[1].clone(), parts[0].clone(), item)
                        }
                        "position" => (x, index.clone(), item),
                        _ => {
                            let x = cx.hold(&x, item, &hint, span)?;
                            (x.clone(), cx.passed(&x, item), by_ref(item))
                        }
                    };
                    let test = cx.apply(&clo, vec![(x, at)], span)?;
                    lines.insert(0, format!("{found} = .Some({given})"));
                    cx.push(format!("if {} {}", condition(&test), braces(&lines)));
                    if method == "position" {
                        cx.push(format!("{index} += 1"));
                    }
                    Ok(())
                })?;
                if method == "find" {
                    self.keep_found_text(&found);
                }
                if copy { found } else { format!("move {found}") }
            }
            "max" | "min" | "max_by_key" | "min_by_key" | "max_by" | "min_by" => {
                if !copy && self.tr.dropped(item) != crate::host::Dropped::Never {
                    return no(span, format!("`{method}` of values that must be dropped"));
                }
                let max = method.starts_with("max");
                let clo = if args.len() > 1 { Some(self.closure_of(args[1])?) } else { None };
                let hint = clo.as_ref().map_or("x".into(), |c| self.clo_hint(c));
                let shown = self.tr.ty(item, span)?;
                let best = self.temp("best", &format!("Option<{shown}>"), ".None");
                let key = if method.ends_with("_key") {
                    let k = self.closure_sig(clo.as_ref().unwrap(), span)?.1;
                    if !self.tr.is_copy(k) {
                        return no(span, "a key that is not `Copy`");
                    }
                    let shown = self.tr.ty(k, span)?;
                    Some((self.temp("best_key", &format!("Option<{shown}>"), ".None"), k))
                } else {
                    None
                };
                self.each(pipe, Vec::new(), None, &hint, span, &mut |cx, x| {
                    let mut x = cx.hold(&x, item, &hint, span)?;
                    if !copy {
                        x = cx.whole_item(&x, item, span)?;
                    }
                    let old = cx.fresh("old");
                    match (&clo, &key) {
                        (Some(clo), Some((best_key, k))) => {
                            let text = cx.apply(clo, vec![(x.clone(), by_ref(item))], span)?;
                            let new = if copy {
                                cx.hold(&text, *k, "key", span)?
                            } else {
                                // The item is gone when its key is kept.
                                let shown = cx.tr.ty(*k, span)?;
                                cx.temp("key", &shown, &text)
                            };
                            // The last greatest and the first least win.
                            let order = cx.less(*k, &new, &old, span)?;
                            let test = if max { negated(&order) } else { order };
                            cx.push(format!("if {best_key} is .None || {best_key} is .Some({old}) && {test} {{\n{best} = .Some({})\n{best_key} = .Some({new})\n}}", cx.passed(&x, item)));
                        }
                        (Some(clo), None) => {
                            // Rust compares the best so far with the new one, in this order.
                            let better = cx.temp("better", "bool", "true");
                            let (mut lines, text) = cx.buffer(|cx| cx.apply(clo, vec![(old.clone(), by_ref(item)), (x.clone(), by_ref(item))], span))?;
                            lines.push(format!("{better} = {} {} .Greater", atom(&text), if max { "!=" } else { "==" }));
                            cx.push(format!("if {best} is .Some({old}) {}", braces(&lines)));
                            cx.push(format!("if {better} {{ {best} = .Some({}) }}", cx.passed(&x, item)));
                        }
                        _ if !copy => {
                            let order = cx.less(item, &x, &old, span)?;
                            let test = if max { negated(&order) } else { order };
                            let better = cx.temp("better", "bool", "true");
                            cx.push(format!("if {best} is .Some({old}) {{ {better} = {test} }}"));
                            cx.push(format!("if {better} {{ {best} = .Some({}) }}", cx.passed(&x, item)));
                        }
                        _ => {
                            let order = cx.less(item, &x, &old, span)?;
                            let test = if max { negated(&order) } else { order };
                            cx.push(format!("if {best} is .None || {best} is .Some({old}) && {test} {{ {best} = .Some({x}) }}"));
                        }
                    }
                    Ok(())
                })?;
                if copy { best } else { format!("move {best}") }
            }
            "last" => {
                let shown = self.tr.ty(t, span)?;
                let last = self.temp("last", &shown, ".None");
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                    let x = cx.passed(&x, item);
                    cx.push(format!("{last} = .Some({x})"));
                    Ok(())
                })?;
                if copy { last } else { format!("move {last}") }
            }
            "nth" => {
                let n = self.val(args[1])?;
                let n = self.temp("skip", "u64", &n);
                self.settle(&mut pipe)?;
                pipe.stages.push(Stage::Skip(n));
                self.pull(&pipe, false, span)?
            }
            "unzip" | "partition" => {
                let shown = self.tr.ty(t, span)?;
                let (ty::Tuple(outs), true) = (t.kind(), true) else { return no(span, "`unzip`") };
                if !outs.iter().all(|t| self.tr.adt_is(t, "Vec")) {
                    return no(span, format!("`{method}` into `{t}`"));
                }
                let (a, b) = (self.tr.ty(outs[0], span)?, self.tr.ty(outs[1], span)?);
                let (a, b) = (self.temp("first", &a, "[]"), self.temp("second", &b, "[]"));
                let clo = if method == "partition" { Some(self.closure_of(args[1])?) } else { None };
                self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                    let x = cx.hold(&x, item, "x", span)?;
                    if let Some(clo) = &clo {
                        let test = cx.apply(clo, vec![(x.clone(), by_ref(item))], span)?;
                        let x = cx.passed(&x, item);
                        cx.push(format!("if {} {{ {a}.push({x}) }} else {{ {b}.push({x}) }}", condition(&test)));
                        return Ok(());
                    }
                    let ty::Tuple(ts) = item.kind() else { return no(span, "`unzip`") };
                    let parts = split_tuple(&x).unwrap_or_else(|| vec![format!("{x}.0"), format!("{x}.1")]);
                    let (p, q) = (cx.passed(&parts[0], ts[0]), cx.passed(&parts[1], ts[1]));
                    cx.push(format!("{a}.push({p})"));
                    cx.push(format!("{b}.push({q})"));
                    Ok(())
                })?;
                let _ = shown;
                format!("(move {a}, move {b})")
            }
            "cmp" => {
                let mut other = self.into_pipe_any(args[1])?;
                let theirs = other.item;
                self.settle(&mut other)?;
                let order = self.temp("order", "Ordering", ".Equal");
                let end = self.made();
                self.each(pipe, vec![end], None, "x", span, &mut |cx, x| {
                    let x = cx.hold(&x, item, "x", span)?;
                    let next = cx.pull(&other, false, span)?;
                    let y = cx.fresh("y");
                    let (leave, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                    let mut lines = vec![format!("{order} = .Greater")];
                    lines.extend(leave.clone());
                    cx.push(format!("let .Some({y}) = {next} else {}", braces(&lines)));
                    let y = cx.hold(&y, theirs, "y", span)?;
                    let text = cx.order(item.peel_refs(), &x, &y, span)?;
                    cx.push(format!("{order} = {text}"));
                    cx.push(format!("if {order} != .Equal {}", braces(&leave)));
                    Ok(())
                })?;
                let (mut lines, next) = self.buffer(|cx| cx.pull(&other, false, span))?;
                lines.push(format!("if {next} is .Some(_) {{ {order} = .Less }}"));
                self.push(format!("if {order} == .Equal {}", braces(&lines)));
                order
            }
            "eq" | "ne" => {
                let mut other = self.into_pipe_any(args[1])?;
                let theirs = other.item;
                let alike = self.lengths_first(&mut pipe, &mut other, args, span)?;
                let (lines, same) = self.buffer(|cx| {
                    cx.settle(&mut other)?;
                    let same = cx.temp("same", "bool", "true");
                    let end = cx.made();
                    cx.each(pipe, vec![end], None, "x", span, &mut |cx, x| {
                        let x = cx.hold(&x, item, "x", span)?;
                        let next = cx.pull(&other, false, span)?;
                        let y = cx.fresh("y");
                        let (mut lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                        lines.insert(0, format!("{same} = false"));
                        cx.push(format!("let .Some({y}) = {next} else {}", braces(&lines)));
                        let equal = cx.equal(item, theirs, &x, &y, span)?;
                        cx.push(format!("if {} {}", negated(&equal), braces(&lines)));
                        Ok(())
                    })?;
                    let (mut lines, next) = cx.buffer(|cx| cx.pull(&other, false, span))?;
                    lines.push(format!("{same} = {next} is .None"));
                    cx.push(format!("if {same} {}", braces(&lines)));
                    Ok(same)
                })?;
                let same = match alike {
                    None => {
                        self.out.extend(lines);
                        same
                    }
                    Some(alike) => {
                        let equal = self.temp("equal", "bool", &alike);
                        self.push(format!("if {equal} {{\n{}\n{equal} = {same}\n}}", lines.join("\n")));
                        equal
                    }
                };
                if method == "eq" { same } else { format!("!{same}") }
            }
            "is_sorted" | "is_sorted_by_key" => {
                if !copy {
                    return no(span, "`is_sorted` of values that are not `Copy`");
                }
                let shown = self.tr.ty(item, span)?;
                let sorted = self.temp("sorted", "bool", "true");
                let before = self.temp("before", &format!("Option<{shown}>"), ".None");
                let end = self.made();
                self.each(pipe, vec![end], None, "x", span, &mut |cx, x| {
                    let x = cx.hold(&x, item, "x", span)?;
                    let old = cx.fresh("old");
                    let less = cx.less(item, &x, &old, span)?;
                    let (mut lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                    lines.insert(0, format!("{sorted} = false"));
                    cx.push(format!("if {before} is .Some({old}) && {less} {}", braces(&lines)));
                    cx.push(format!("{before} = .Some({x})"));
                    Ok(())
                })?;
                sorted
            }
            "try_fold" | "try_for_each" => {
                let folds = method == "try_fold";
                let clo = self.closure_of(args[if folds { 2 } else { 1 }])?;
                let ty::Adt(_, of) = t.kind() else { return no(span, "`try_fold`") };
                let acc_type = of.type_at(0);
                let good = if self.tr.adt_is(t, "Option") {
                    "Some"
                } else if self.tr.adt_is(t, "Result") {
                    "Ok"
                } else {
                    return no(span, format!("`try_fold` into `{t}`"));
                };
                let shown = self.tr.ty(t, span)?;
                let copy = self.tr.is_copy(acc_type);
                let init = if folds { self.val(args[1])? } else { "()".into() };
                let acc_text = self.tr.ty(acc_type, span)?;
                let acc = if acc_type.is_unit() { "()".to_owned() } else { self.temp("acc", &acc_text, &init) };
                let failed = self.temp("failed", &format!("Option<{shown}>"), ".None");
                let end = self.made();
                self.each(pipe, vec![end], None, "x", span, &mut |cx, x| {
                    let mut given = Vec::new();
                    if folds {
                        given.push((
                            if copy { acc.clone() } else { cx.temp("before", &acc_text, &format!("move {acc}")) },
                            acc_type,
                        ));
                    }
                    given.push((x, item));
                    let text = cx.apply(&clo, given, span)?;
                    let (lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                    let v = cx.fresh("v");
                    let keep = if acc_type.is_unit() {
                        "{}".to_owned()
                    } else {
                        format!("{{ {acc} = {} }}", cx.passed(&v, acc_type))
                    };
                    let bad = if good == "Some" { ".None".to_owned() } else { ".Err(e)".to_owned() };
                    let give = if good == "Some" { ".None".to_owned() } else { ".Err(e)".to_owned() };
                    cx.push(format!(
                        "match {} {{\n.{good}({v}) => {keep}\n{bad} => {{\n{failed} = .Some({give})\n{}\n}}\n}}",
                        if text.contains('{') { format!("({text})") } else { text },
                        lines.join("\n")
                    ));
                    Ok(())
                })?;
                let given = if acc_type.is_unit() { "()".into() } else { self.passed(&acc, acc_type) };
                self.temp(
                    "folded",
                    &shown,
                    &format!("match move {failed} {{\n.Some(f) => f\n.None => .{good}({given})\n}}"),
                )
            }
            _ => return no(span, format!("`Iterator::{method}`")),
        }))
    }

    /// The items as a list.
    pub fn collected(&mut self, pipe: Pipe<'tcx>, span: Span) -> R<String> {
        let vec = self.tr.tcx.get_diagnostic_item(rustc_span::sym::Vec).unwrap();
        let list = Ty::new_adt(
            self.tr.tcx,
            self.tr.tcx.adt_def(vec),
            self.tr.tcx.mk_args(&[pipe.item.into(), self.tr.tcx.types.unit.into()]),
        );
        let list = self.collect(pipe, list, span)?;
        Ok(list.trim_start_matches("move ").to_owned())
    }

    pub fn collect(&mut self, pipe: Pipe<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let item = pipe_element(self.source_item(&pipe));
        let referred = match &pipe.src {
            Src::Slice { base, .. } if self.tr.refers(t) && !item.is_str() && !self.tr.is_copy(item) => {
                Some(base.clone()).filter(|base| self.is_path(base))
            }
            _ => None,
        };
        let list = self.collect_all(pipe, t, span)?;
        self.referred.extend(referred);
        Ok(list)
    }

    fn collect_all(&mut self, pipe: Pipe<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let ty::Adt(def, args) = t.kind() else { return no(span, format!("collecting into `{t}`")) };
        let name = self.tr.tcx.item_name(def.did()).to_string();
        let item = pipe.item;
        let shown = self.tr.ty(t, span)?;
        if name == "Result" || name == "Option" {
            let good = args.type_at(0);
            let good_text = self.tr.ty(good, span)?;
            let mut failure = self.temp("failed", &format!("Option<{shown}>"), ".None");
            let result = self.sink(good, span)?;
            let ty::Adt(_, of) = item.kind() else { return no(span, "collecting") };
            let inner = of.type_at(0);
            let end = self.made();
            self.each(pipe, vec![end], None, "x", span, &mut |cx, x| {
                let (lines, ()) = cx.buffer(|cx| cx.leave(end, false, None, span))?;
                let v = cx.fresh("v");
                let (keep, ()) = cx.buffer(|cx| cx.put(good, &result, &v, inner, span))?;
                let x = cx.passed(&x, item);
                let bad = if name == "Option" { ".None" } else { ".Err(e)" };
                let some = if name == "Option" { "Some" } else { "Ok" };
                let x = if x.contains('{') { format!("({x})") } else { x };
                cx.push(format!(
                    "match {x} {{\n.{some}({v}) => {}\n{bad} => {{\n{failure} = .Some({bad})\n{}\n}}\n}}",
                    braces(&keep),
                    lines.join("\n")
                ));
                Ok(())
            })?;
            let some = if name == "Option" { "Some" } else { "Ok" };
            let _ = good_text;
            failure = format!("match move {failure} {{\n.Some(f) => f\n.None => .{some}(move {result})\n}}");
            return Ok(format!("move {}", self.temp("collected", &shown, &failure)));
        }
        if name == "Vec"
            && pipe.stages.is_empty()
            && let Src::Slice { base, lo, hi, back: false } = &pipe.src
            && lo.is_empty()
            && hi.is_empty()
            && let Some(made) = self.out.last().and_then(|l| l.strip_prefix(&format!("let {base}: {shown} = ")))
            && made.starts_with("rs.lines(")
        {
            // The lines are a list already.
            let made = made.to_owned();
            self.out.pop();
            return Ok(made);
        }
        let sized = if name == "Vec" { self.length(&pipe)? } else { None };
        let result = match sized {
            Some(n) if !pipe.live && !is_literal(&n) => self.temp(
                "list",
                &shown,
                &format!("Vec.with_capacity({})", crate::exprs::in_parentheses(&n).unwrap_or(&n)),
            ),
            _ => self.sink(t, span)?,
        };
        let hint = "x";
        self.each(pipe, Vec::new(), None, hint, span, &mut |cx, x| cx.put(t, &result, &x, item, span))?;
        Ok(format!("move {result}"))
    }

    /// An empty collection.
    fn sink(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        if t.is_unit() {
            return Ok("()".into());
        }
        let ty::Adt(def, _) = t.kind() else { return no(span, format!("collecting into `{t}`")) };
        if let Some(empty) = self.empty_collection(t) {
            let list = self.temp("list", &shown, empty);
            self.gathered.insert(list.clone());
            return Ok(list);
        }
        let empty = match self.tr.tcx.item_name(def.did()).as_str() {
            "Vec" | "Box" | "Arc" | "Rc" | "OsString" if shown.starts_with("Vec") => "[]",
            "String" => "\"\"",
            "VecDeque" => "std.VecDeque.new()",
            _ => return no(span, format!("collecting into `{t}`")),
        };
        Ok(self.temp(if shown == "str" { "text" } else { "list" }, &shown, empty))
    }

    /// Add an item to a collection.
    pub fn put(&mut self, t: Ty<'tcx>, place: &str, x: &str, item: Ty<'tcx>, span: Span) -> R<()> {
        if t.is_unit() {
            return Ok(());
        }
        let ty::Adt(def, _) = t.kind() else { return no(span, format!("collecting into `{t}`")) };
        if self.put_collection(t, place, x, item, span)? {
            return Ok(());
        }
        let lent = item.is_ref() && !item.peel_refs().is_str() && self.is_path(x);
        let given = if lent && (item.peel_refs().is_slice() || self.tr.ty(item, span)?.starts_with("view ")) {
            // An item of a loop is only lent, and a variable is not.
            let shown = self.tr.ty(item, span)?;
            self.temp("part", &shown, x)
        } else if item.is_ref()
            && item.peel_refs().is_str()
            && (is_literal(x) || x.contains('.') && self.is_path(x) || self.items.contains(x))
        {
            // A literal is text of its own, not a view, and so can a field or an item of a loop be.
            self.temp("part", "view str", x)
        } else if lent && self.tr.holds_view(item.peel_refs()) {
            // So is a tuple with views in it.
            self.copy_of(x)
        } else {
            self.passed(x, item)
        };
        let line = match self.tr.tcx.item_name(def.did()).as_str() {
            "Vec" | "Box" | "Arc" | "Rc" => {
                // `Vec<T>` can be extended with `&T`.
                format!("{place}.push({})", unsuffixed(&given))
            }
            "String" => match item.peel_refs().kind() {
                ty::Char => format!("std.text.push_scalar(mut {place}, {given})"),
                _ => format!("std.text.push(mut {place}, {x})"),
            },
            "VecDeque" => format!("{place}.push_back({given})"),
            "OsString" if item.is_ref() => format!("{place}.push_bytes({x})"),
            _ => return no(span, format!("collecting into `{t}`")),
        };
        self.push(line);
        Ok(())
    }
}

/// The function that lists the parts of a text.
fn text_parts(name: &str) -> Option<&'static str> {
    Some(match name {
        "str::lines" => "rs.lines",
        "str::split_whitespace" => "rs.words",
        "str::split_ascii_whitespace" => "rs.ascii_words",
        _ => return None,
    })
}

fn pipe_element(item: Ty<'_>) -> Ty<'_> {
    match item.kind() {
        ty::Ref(_, t, _) => *t,
        _ => item,
    }
}

fn name_of(pat: &thir::Pat<'_>) -> String {
    match &pat.kind {
        PatKind::Binding { name, .. } => name.to_string(),
        PatKind::Deref { subpattern, .. } => name_of(subpattern),
        _ => "x".into(),
    }
}

/// `!cond`, without a double negation.
pub fn negated(cond: &str) -> String {
    if let Some(rest) = cond.strip_prefix('!')
        && atom(rest) == rest
    {
        return rest.to_owned();
    }
    for (a, b) in [(" == ", " != "), (" != ", " == ")] {
        if let Some((l, r)) = cond.split_once(a)
            && [l, r].iter().all(|s| !s.contains(['&', '|', '=', '<', '>', '"', '{']))
        {
            return format!("{l}{b}{r}");
        }
    }
    format!("!{}", atom(cond))
}

fn condition(text: &str) -> String {
    if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text.to_owned() }
}

/// `loop { .. break }` around plain statements is only the statements.
pub fn single_turn(text: String) -> String {
    let inner = text.strip_prefix("loop {\n").and_then(|t| t.strip_suffix("\nbreak\n}"));
    match inner {
        Some(inner)
            if !inner.contains("leave") && !inner.lines().any(|l| l.trim() == "break" || l.contains("{ break }")) =>
        {
            inner.to_owned()
        }
        _ => text,
    }
}

/// Give the breaks of the outermost level of a statement the value `.None`.
fn none_breaks(line: &str) -> String {
    // Only the forms that `leave` writes: `break` alone, not inside another loop.
    let mut out = Vec::new();
    let mut inside: Vec<bool> = Vec::new();
    for l in line.lines() {
        let trimmed = l.trim();
        let nested = inside.iter().any(|x| *x);
        out.push(if trimmed == "break" && !nested {
            "break .None".to_owned()
        } else {
            l.replace("{ break }", if nested { "{ break }" } else { "{ break .None }" })
        });
        for c in trimmed.chars() {
            match c {
                '{' => inside.push(["loop ", "while ", "for "].iter().any(|k| trimmed.contains(k))),
                '}' => {
                    inside.pop();
                }
                _ => {}
            }
        }
    }
    out.join("\n")
}
