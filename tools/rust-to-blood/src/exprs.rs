//! Function bodies.
//!
//! `val`, `place` and `cond` return the text of an expression. Statements that
//! must run first are pushed to `out`. `operands` keeps Rust's left to right
//! order when a later operand pushes some.
use crate::iters::Pipe;
use crate::locks::Locked;
use crate::tr::{FnOut, R, Tr, no, safe, unsuffixed};
use rustc_hir::def::DefKind;
use rustc_middle::middle::region::Scope;
use rustc_middle::mir::{AssignOp, BinOp, BorrowKind, UnOp};
use rustc_middle::thir::{self, ExprId, ExprKind, LogicalOp, Thir};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, GenericArgsRef, Ty, TypeFoldable};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub type Env<'tcx> = HashMap<rustc_hir::HirId, Var<'tcx>>;

/// What a Rust local stands for.
#[derive(Clone)]
pub enum Var<'tcx> {
    /// A Blood local, or a place that a reference names.
    Text(String),
    Closure(Clo<'tcx>),
    Pipe(Pipe<'tcx>),
    /// An `Option` of an iterator, as one that gives nothing for `None`.
    Perhaps(Pipe<'tcx>),
    Lazy(crate::lazy::Lazy<'tcx>),
    /// The arena of a storage, which only its own functions use.
    Arena,
}

#[derive(Clone)]
pub enum Clo<'tcx> {
    /// A closure expression, with the variables it can see.
    Inline { def: LocalDefId, args: GenericArgsRef<'tcx>, env: Rc<Env<'tcx>> },
    /// A function used as a value.
    Item { def: DefId, args: GenericArgsRef<'tcx> },
    /// A closure parameter of the Blood function.
    Param { name: String, inputs: Vec<Ty<'tcx>>, output: Ty<'tcx> },
    /// What gives the runs of a list, each checked against its place by `offset`. `at` counts them.
    Runs { run: Rc<Clo<'tcx>>, offset: Rc<Clo<'tcx>>, at: String },
}

/// Where a `break`, `continue` or `return` goes.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Target {
    Scope(Scope),
    /// A loop that has no Rust counterpart.
    Made(u32),
    /// The end of a closure or function that was expanded in place.
    Return(u32),
}

#[derive(Clone)]
pub struct Loop {
    breaks: Vec<Target>,
    pub continues: Option<Target>,
    /// Where `break v` puts its value, if the loop is not left directly.
    slot: Option<String>,
    /// The type of the loop's values.
    valued: Option<String>,
    /// Where the one turn puts its value, if a jump can go through it, and the type of that.
    pub kept: Option<(String, String)>,
    /// Jumps through this loop: flag, target, whether it continues, and what is put back after the loop.
    pub through: Vec<(String, Target, bool, Vec<String>)>,
    /// Whether a view that is made in a round can stay when it ends.
    pub collects: bool,
}

impl Loop {
    /// Whether a `break` or `continue` to `target` means this loop, which has a scope or more.
    fn names(&self, target: Target, again: bool) -> bool {
        if again { self.continues == Some(target) } else { self.breaks.contains(&target) }
    }
}

pub struct Cx<'a, 'tcx> {
    pub tr: &'a mut Tr<'tcx>,
    pub thir: Rc<Thir<'tcx>>,
    pub args: GenericArgsRef<'tcx>,
    at: Span,
    pub vars: Env<'tcx>,
    pub out: Vec<String>,
    used: HashSet<String>,
    /// Constants in variables, and the statements that make those.
    pub tables: HashMap<String, String>,
    pub tops: Vec<String>,
    /// See `payloads`: the variables that wait for their call, and whether this is an argument of one.
    pub payloads: HashMap<rustc_hir::HirId, ExprId>,
    pub takes_payloads: bool,
    /// Whether a jump goes through the loop that was last written.
    pub left_through: bool,
    /// See `ways`: what the variables that wait for their `map_or` are made from.
    pub ways: HashMap<rustc_hir::HirId, ExprId>,
    /// The values that leave each function that is written out: the functions known for them.
    pub ways_out: HashMap<u32, Vec<Option<Vec<(String, Clo<'tcx>)>>>>,
    /// Whether this is in a guard of a `match`.
    pub in_guard: bool,
    /// Whether this makes the value of a `LazyCell`, which outlasts what the closure makes.
    pub in_lazy: bool,
    /// The variables for what `catch_unwind` gave, which have the value itself.
    pub caught: HashSet<rustc_hir::HirId>,
    /// Parameters and variables that never change.
    pub fixed: HashSet<String>,
    pub loops: Vec<Loop>,
    /// Statements that refill a place emptied by `match move`.
    pub refills: Vec<(usize, String)>,
    /// Places that a `borrow_mut` of this statement holds.
    pub held: Vec<String>,
    /// Set while a closure or function is expanded in place.
    pub returns: Option<u32>,
    /// Cells that are an `Option` here.
    pub open_cells: HashSet<String>,
    /// See `later`.
    pub later: HashMap<rustc_hir::HirId, String>,
    /// The variables with cells in them that always refer to the same.
    pub cell_roots: HashSet<String>,
    /// The places that views were made of.
    pub viewed: HashMap<String, String>,
    /// Lists whose items a list made here refers to.
    pub referred: HashSet<String>,
    /// Where the errors go of functions that give an iterator inside a value.
    pub failures: Vec<(u32, crate::carried::Fail<'tcx>)>,
    pub in_closure: bool,
    /// What a closure captures, while its text is made: Blood moves nothing out of it.
    outside: HashSet<String>,
    pub made: u32,
    /// Whether a `&mut` in a pattern is only read here, whatever Rust does with it.
    pub reading: bool,
    /// The places that a refill of `found_value` looks in.
    pub found_in: HashMap<String, Vec<String>>,
    /// Whether this only says how much room a new list has.
    pub sizing: bool,
    pub never: String,
    pub calls: BTreeSet<String>,
    pub needs: BTreeSet<&'static str>,
    pub expanding: Vec<DefId>,
    /// Functions that expanded closures were given as arguments.
    pub output: Option<Ty<'tcx>>,
    /// See `pats::tried_again`.
    pub tried_again: std::collections::HashSet<Span>,
    /// The parameters that are lists of copies.
    pub copied_lists: Vec<String>,
    /// Whether the function can put views into something of its caller's.
    pub keeps_views: bool,
    /// `mut` bindings of a condition; its body starts with copies of them.
    pub pending_copies: Vec<(rustc_hir::HirId, String, Ty<'tcx>)>,
    /// Variables that hold a `&mut [T]`, by their text `base[from..to]`: `from` and `to` are variables.
    pub windows: HashMap<String, (String, String)>,
    /// Names made for the items of a loop, which patterns may take over.
    pub items: HashSet<String>,
    /// The Blood types of such items, if they are structs, and their fields that are arrays.
    pub turns: HashMap<String, (String, Vec<String>)>,
    /// What `Clone::clone` made owned values of.
    pub copied_items: HashSet<String>,
    /// Lists whose items are copied out in turn, with the place of the next one.
    pub copied_from: std::collections::HashMap<String, String>,
    /// Variables that are views of a value.
    pub views: HashSet<String>,
    /// Set while `{:x?}` or `{:X?}` shows a value: whether in capitals.
    pub hex: Option<bool>,
    /// In a function that is written out: how many loops are around it, and variables to declare before it.
    pub ahead: Option<(usize, Vec<String>)>,
    /// The same for lists that views of the function's result may be of: their variable, and their types.
    pub ahead_lists: Option<(String, Vec<String>)>,
    /// Collections that `collect` or `from` is filling.
    pub gathered: HashSet<String>,
    /// Whether something here is dropped by a call, and what is only for one statement.
    pub drops: bool,
    /// Whether this is what fills a cell with a copy: see `seeded`.
    pub seeding: bool,
    pub temporaries: HashSet<String>,
    /// Parameters that the body drops.
    pub given: Vec<(String, Ty<'tcx>)>,
    /// When the uses of variables are reached, and the exits that are under way.
    pub uses: crate::guards::Uses,
    pub exits: Vec<ExprId>,
    /// Whether a pattern is bound to a variable, which keeps what the pattern leaves.
    pub in_place: bool,
    /// Whether this is in a function that is written out for `passes_static_text`.
    pub passes_text: bool,
    /// The arguments of the closure that is entered next.
    pub entering: Vec<(Box<thir::Pat<'tcx>>, String, Ty<'tcx>)>,
    pub splits: Vec<crate::guards::Split>,
    /// The parameters of the function, by their Blood names.
    pub params: Vec<(String, Ty<'tcx>)>,
    /// Variables that may be views out of a reader, with the name of that.
    pub lent: Vec<(rustc_hir::HirId, String, bool)>,
    /// Readers whose changes are written out, as a view out of them stays.
    pub cutting: Vec<String>,
    /// The parts of tuples with a `&mut` that are in a variable.
    pub tuple_parts: HashMap<(rustc_hir::HirId, usize), String>,
    /// The variables that hold an entry of a hash table or tree.
    pub entries: HashMap<rustc_hir::HirId, crate::entries::Entry<'tcx>>,
    /// Chosen `&mut`s that stay in the first of their places.
    pub staying: HashSet<rustc_hir::HirId>,
    /// Chosen `&mut &T`s: the variable with the choice, and the places by their numbers.
    pub turned: HashMap<rustc_hir::HirId, (String, Vec<(usize, String)>)>,
    pub choice: Option<crate::lent::Choice<'tcx>>,
    /// Each `match` or `if` around here whose arms lead to a place.
    pub landings: Vec<crate::landing::Landing<'tcx>>,
    /// Whether the place at hand has an index in it.
    pub indexes: bool,
    /// Items of lists that a `&mut` in a variable refers to, whose index is not checked yet.
    pub unchecked: crate::bounds::Unchecked,
    /// Values out of cells: the variable, the cell, their type, and whether there must be one.
    pub holds: Vec<(String, String, String, bool)>,
    /// The buffers around the statement that took each of them out.
    pub sure_at: HashMap<String, Vec<u32>>,
    pub nest: Vec<u32>,
    /// The refill of the arm that this is in, and how deep the arm's own statements are.
    pub arm_taken: Option<(usize, usize)>,
    /// See `released`: by the refill.
    pub kept: HashMap<String, crate::released::Kept>,
    /// The buffers of operands, which run whenever what is around them does.
    pub straight: HashSet<u32>,
    /// A variable for the value that some way through that arm gives the place, and its type.
    pub arm_next: Option<(String, String)>,
    pub spreads: Vec<crate::spread::Spread<'tcx>>,
    /// What a `match` looks at, once that is in a variable.
    pub subject: Option<(Rc<Thir<'tcx>>, ExprId, String)>,
    pub children: Vec<crate::children::Children<'tcx>>,
    /// Where those variables are made.
    pub holders: Vec<String>,
    /// Those that a reference left a function with, which is written out.
    pub leaving: HashSet<String>,
    /// See `maps`.
    pub unread: HashMap<String, crate::maps::Unread>,
    pub parts: Vec<String>,
    /// The names for what is in a box, by those for views of it.
    pub opened: HashMap<String, String>,
    outlives: bool,
    /// In a function that is written out because of what its result lasts for.
    lasting: bool,
    /// What the `&mut` fields of variables refer to; `None` if that is not known.
    pub beside: HashMap<String, Option<crate::fields::Places>>,
    /// The same for the structs that the expression at hand was made from.
    pub sources: Vec<Option<crate::fields::Places>>,
    /// What stands for a function that a struct or closure was given.
    pub functions: HashMap<String, Clo<'tcx>>,
    /// What stands for an iterator that a closure was given.
    pub iterators: HashMap<String, Pipe<'tcx>>,
    /// The function in the `Option<&dyn Fn>` that a pattern is for.
    pub asked: String,
    /// The name of the value that a pattern is asked about, if it has one, or `move` and it.
    pub within: String,
    pub caller: crate::called_from::Caller<'tcx>,
    /// The ends of locks that have moved, which their old places don't need.
    pub scope: Option<crate::scopes::Scope<'tcx>>,
}

pub fn thir_of<'tcx>(tr: &mut Tr<'tcx>, def: LocalDefId) -> R<(Rc<Thir<'tcx>>, ExprId)> {
    if tr.tcx.hir_maybe_body_owned_by(def).is_none() {
        return no(tr.tcx.def_span(def), "a function without a body");
    }
    tr.translated.insert(def);
    match tr.tcx.thir_body(def) {
        Ok((thir, expr)) => {
            let mut thir = thir.borrow().clone();
            crate::features::without_features(tr.tcx, &mut thir);
            tr.without_images(&mut thir)?;
            crate::lifetimes::without_lifetimes(tr.tcx, &mut thir);
            tr.without_unmade(&mut thir);
            Ok((Rc::new(thir), expr))
        }
        Err(_) => no(tr.tcx.def_span(def), "a body with errors"),
    }
}

/// A Blood constant for a static whose value is written out. The compiler gives
/// the value of a static only as bytes, so this translates its expression.
fn static_name<'tcx>(tr: &mut Tr<'tcx>, def: LocalDefId, t: Ty<'tcx>, span: Span) -> R<String> {
    let id = def.to_def_id();
    if let Some(Some(known)) = tr.constant_names.get(&id) {
        return Ok(known.clone());
    }
    let shown = tr.ty(t, span)?;
    let (thir, body) = thir_of(tr, def)?;
    let mut cx = Cx::new(tr, thir, ty::List::empty());
    let (lines, value) = cx.buffer(|cx| cx.val(body))?;
    if !lines.is_empty() || value.contains('(') || !cx.tops.is_empty() || cx.tr.holds_view(t) || t.is_ref() {
        return tr.static_value(id, t, span);
    }
    let name = tr.unique(tr.tcx.item_name(id).to_string());
    tr.constants.insert(name.clone(), format!("pub const {name}: {shown} = {}\n", unsuffixed(&value)));
    tr.constant_types.insert(name.clone(), shown);
    tr.constant_names.insert(id, Some(name.clone()));
    Ok(name)
}

/// What is inside the borrows and conversions of an expression.
pub fn inner(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    while let ExprKind::Scope { value: of, .. }
    | ExprKind::Borrow { arg: of, .. }
    | ExprKind::Deref { arg: of }
    | ExprKind::PointerCoercion { source: of, .. } = thir[e].kind
    {
        e = of;
    }
    e
}

/// A closure gives back literals, but no parts of ones, in a tuple too.
fn bare_literals(line: &mut String) {
    let Some(parts) = line.strip_prefix('(').and_then(|l| l.strip_suffix(')')) else { return };
    let whole = |part: &str| {
        let text = part.strip_prefix("b\"")?.strip_suffix("\"[..]")?;
        (!text.contains(['"', '\\'])).then(|| format!("b\"{text}\""))
    };
    if let Some(parts) = parts.split(", ").map(whole).collect::<Option<Vec<_>>>() {
        *line = format!("({})", parts.join(", "));
    }
}

pub fn function<'tcx>(tr: &mut Tr<'tcx>, def: LocalDefId, args: GenericArgsRef<'tcx>, name: &str) -> R<FnOut> {
    let (thir, body) = thir_of(tr, def)?;
    let mut cx = Cx::new(tr, thir, args);
    let before = cx.tr.writing.replace((def.to_def_id(), name.to_owned()));
    let made = written(&mut cx, def, args, name, body);
    cx.tr.writing = before;
    // A refusal without a place of its own is in the last expression seen.
    made.map_err(|(span, message)| if span.is_dummy() { (cx.at, message) } else { (span, message) })
}

fn written<'tcx>(
    cx: &mut Cx<'_, 'tcx>,
    def: LocalDefId,
    args: GenericArgsRef<'tcx>,
    name: &str,
    body: ExprId,
) -> R<FnOut> {
    let sig = cx.tr.signature(def.to_def_id(), args);
    let span = cx.tr.tcx.def_span(def);
    cx.at = span;
    cx.output = Some(sig.output());
    cx.keeps_views = cx.tr.stores_views(sig.inputs());
    cx.check_drops(true)?;
    cx.check_guards()?;
    let mut params = Vec::new();
    let mut starts = Vec::new();
    let stores = cx.tr.stores_views(sig.inputs());
    let sources = cx.tr.sources(def.to_def_id(), &sig);
    let mut names = Vec::new();
    for (i, (param, &t)) in cx.thir.clone().params.iter().zip(sig.inputs()).enumerate() {
        let hint = param.pat.as_ref().and_then(|p| p.simple_ident()).map_or("arg".to_owned(), |s| s.to_string());
        if cx.tr.is_callable(t) {
            let shown = cx.fresh(&hint);
            let clo = cx.closure_type(t.peel_refs(), shown.clone(), span)?;
            let Clo::Param { inputs, output, .. } = &clo else { unreachable!() };
            let mut text = cx.tr.callable_param(&shown, inputs, *output, span)?;
            // Else Blood would take the result for a view of the arguments.
            if cx.tr.refers(*output)
                && !text.contains(" from { ")
                && sources.is_some()
                && cx.tr.closure_gives(def.to_def_id(), i).is_some()
            {
                text.push_str(&format!(" from {{ {shown} }}"));
            }
            params.push(text);
            names.push(shown);
            let Some(pat) = &param.pat else { continue };
            let thir::PatKind::Binding { var, .. } = pat.kind else { return no(span, "a closure parameter pattern") };
            cx.vars.insert(var.0, Var::Closure(clo));
            continue;
        }
        if let Some(parts) = cx.tr.apart(t) {
            let (more, lent, rest) = cx.apart_params(param.pat.as_deref(), parts, stores, span)?;
            params.extend(more);
            names.push(lent.join(", "));
            starts.extend(rest);
            continue;
        }
        let shown = cx.fresh(&hint);
        if let Some(of) = cx.tr.owned_option(def.to_def_id(), &sig, i) {
            let (own, lent) = cx.owned_param(&shown, of, t, span)?;
            params.push(format!("move {shown}: {own}"));
            names.push(shown);
            if let Some(pat) = &param.pat {
                match pat.kind {
                    thir::PatKind::Binding { mode: b, var, subpattern: None, .. } if b.1.is_not() => {
                        cx.vars.insert(var.0, Var::Text(lent));
                    }
                    _ => starts.push(((**pat).clone(), lent, t)),
                }
            }
            continue;
        }
        let (mode, mut text) = match cx.tr.perhaps(t) {
            Some(_) => ("", "bool".to_owned()),
            None if cx.tr.lent_within(t).is_some() => cx.tr.param_shape(t, span)?,
            None => cx.param(t, span)?,
        };
        if stores && cx.copies_list(def.to_def_id(), sig.inputs(), i) {
            text = cx.copied_list_type(&shown);
        }
        if stores && text == "view str" && cx.tr.only_looked_at(def.to_def_id(), i) {
            // Blood would take it that a `view` gets into what the function was lent.
            text = "str".into();
            cx.see_view(&format!("{shown} is no view"));
        }
        let given = stores && cx.tr.holds_view(t) || cx.tr.gives_back(t, sig.output());
        let mode = match mode {
            "" if given => "move ",
            "move " if cx.tr.is_lent_whole(def.to_def_id(), &sig, i) => "",
            _ => mode,
        };
        if mode.is_empty() {
            cx.fixed.insert(shown.clone());
        }
        if text == "view str" {
            cx.see_view(&format!("{shown}: str"));
        }
        if text.starts_with("Option<view ") && crate::models::generic_first(t).peel_refs().is_array() {
            // What an arm finds in it is a view.
            cx.see_view(&format!("{shown}?"));
        }
        params.push(format!("{mode}{shown}: {text}"));
        params.extend(cx.beside_params(&shown, t, span)?);
        cx.params.push((shown.clone(), t));
        names.push(shown.clone());
        if let Some(pat) = &param.pat
            && cx.tr.dropped(t) != crate::host::Dropped::Never
            && !matches!(pat.kind, thir::PatKind::Binding { .. })
        {
            cx.given_parts(pat, &shown, t)?;
            continue;
        }
        cx.given.push((shown.clone(), t));
        if let Some(pat) = &param.pat {
            // A read parameter cannot be written, so a `mut` one starts as a copy.
            if let thir::PatKind::Binding { mode: b, var, subpattern: None, .. } = &pat.kind
                && (b.1.is_not() || mode == "move " || cx.tr.perhaps(t).is_some())
            {
                cx.vars.insert(var.0, Var::Text(shown));
            } else {
                starts.push(((**pat).clone(), shown, t));
            }
        }
    }
    for (pat, shown, t) in starts {
        cx.with_sources(|cx| {
            cx.read_lender(&shown, t);
            cx.bind(&pat, &shown, t)?;
            cx.note_places(&pat);
            Ok(())
        })?;
    }
    if cx.tr.asks_caller(def.to_def_id()) {
        let caller = cx.fresh("caller");
        params.push(format!("{caller}: view str"));
        cx.caller = Some((caller, cx.thir.clone()));
    }
    let result = if sig.output().is_unit() || sig.output().is_never() {
        String::new()
    } else {
        let from = match &sources {
            Some(from) => {
                format!(" from {{ {} }}", from.iter().map(|&i| names[i].as_str()).collect::<Vec<_>>().join(", "))
            }
            None if cx.tr.gives_static(def.to_def_id()) => " from {}".to_owned(),
            None => String::new(),
        };
        format!(" -> {}{from}", cx.tr.ty(sig.output(), span)?)
    };
    let mut lines = std::mem::take(&mut cx.out);
    let mut own = match cx.fixed_keys(def, sig.output(), span)? {
        Some(line) => vec![line],
        None => cx.body(body, false)?,
    };
    cx.with_copies(&mut own);
    crate::gaps::given_back(&mut own);
    if cx.tr.refers(sig.output()) && params.iter().any(|p| p.starts_with("mut ")) {
        crate::gaps::return_in_else(&mut own);
    }
    cx.part_params(&mut own, span)?;
    cx.read_lent(&mut own);
    crate::whole_lists::plain_loops(&mut own);
    cx.count_turns(&mut own);
    lines.extend(own);
    let parts = cx.holders.iter().any(|h| h.ends_with("rs.Part.none()"));
    if parts && cx.tr.refers(sig.output()) && cx.tr.map_lent.contains(&def.to_def_id()) {
        return no(span, "a function that returns a reference into a shared map");
    }
    if cx.refills.iter().any(|r| crate::once::is_hold(&r.1)) {
        return no(span, "a function that returns a reference into a cell");
    }
    cx.place_holders(&mut lines);
    // These split statements into lines, so nothing that looks for whole ones may come after them.
    cx.declare_searched(&mut lines);
    cx.open_values_late(&mut lines);
    lines.splice(0..0, std::mem::take(&mut cx.tops));
    let mut hints = tr_inline(cx.tr, def);
    // Blood inlines a function with a closure only if one place calls the closure.
    let several = cx.vars.values().any(|v| {
        matches!(v, Var::Closure(Clo::Param { name, .. }) if lines.iter().map(|l| calls_of(l, name)).sum::<usize>() > 1)
    });
    if several && hints != "@inline(never)\n" {
        hints = "";
    }
    if cx.kept_part(&braces(&lines)) {
        return no(span, "a part of a shared map that is kept while a loop reads the next");
    }
    let head = format!("@overflow(wrap)\n{hints}pub fn {name}({})", params.join(", "));
    let (calls, needs) = (std::mem::take(&mut cx.calls), std::mem::take(&mut cx.needs));
    Ok(FnOut { name: name.to_owned(), head, result, body: braces(&lines), calls, needs })
}

/// Where the bracket opened at `at` closes.
pub fn bracket(text: &str, at: usize) -> usize {
    let mut depth = 0i32;
    for (i, c) in text[at..].char_indices() {
        depth += i32::from(c == '[') - i32::from(c == ']');
        if depth == 0 {
            return at + i;
        }
    }
    text.len()
}

/// `base`, `low` and `high` of `base[low..high]`.
pub fn split_slice(place: &str) -> Option<(String, String, String)> {
    let open =
        (0..place.len()).filter(|&i| place.as_bytes()[i] == b'[').find(|&i| bracket(place, i) + 1 == place.len())?;
    let inside = &place[open + 1..place.len() - 1];
    let mut depth = 0i32;
    let dots = inside.char_indices().find(|&(i, c)| {
        depth += i32::from("([{".contains(c)) - i32::from(")]}".contains(c));
        depth == 0 && inside[i..].starts_with("..")
    })?;
    Some((place[..open].to_owned(), inside[..dots.0].to_owned(), inside[dots.0 + 2..].to_owned()))
}

/// `f(x)` and `at` of `f(x)[at]`, for a function of the crates that are translated.
fn item_of_call(value: &str) -> Option<(&str, &str)> {
    let (call, at) = value.strip_suffix(']')?.rsplit_once('[')?;
    let (name, args) = call.strip_suffix(')')?.split_once('(')?;
    let known = name.starts_with("rs.") || name.starts_with("std.");
    let named = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.');
    (named && !known && !args.contains(['(', ')']) && !at.contains("..")).then_some((call, at))
}

fn calls_of(line: &str, name: &str) -> usize {
    line.match_indices(&format!("{name}("))
        .filter(|(at, _)| !line[..*at].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.'))
        .count()
}

fn tr_inline(tr: &Tr<'_>, def: LocalDefId) -> &'static str {
    match tr.tcx.codegen_fn_attrs(def).inline {
        rustc_attr_ir::InlineAttr::Always | rustc_attr_ir::InlineAttr::Force { .. } => "@inline(always)\n",
        rustc_attr_ir::InlineAttr::Hint => "@inline\n",
        rustc_attr_ir::InlineAttr::Never => "@inline(never)\n",
        rustc_attr_ir::InlineAttr::None => "",
    }
}

pub fn braces(lines: &[String]) -> String {
    if lines.is_empty() { "{}".to_owned() } else { format!("{{\n{}\n}}", lines.join("\n")) }
}

/// Parenthesise unless the text binds tighter than any operator.
pub fn atom(text: &str) -> String {
    let mut depth = 0i32;
    let mut quoted = false;
    let mut chars = text.chars();
    let mut first = true;
    while let Some(c) = chars.next() {
        match c {
            '\\' if quoted => {
                chars.next();
            }
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth -= 1,
            ' ' | '\n' if !quoted && depth == 0 => return format!("({text})"),
            '-' | '!' | '~' if first => return format!("({text})"),
            _ => {}
        }
        first = false;
    }
    text.to_owned()
}

/// What is between two parentheses that belong together: not `(a) + (b)`.
pub fn in_parentheses(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let (mut depth, mut quoted) = (0i32, false);
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' if quoted => {
                chars.next();
            }
            '"' => quoted = !quoted,
            '(' if !quoted => depth += 1,
            ')' if !quoted => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    Some(inner)
}

/// Whether the code of a value can change something, so that it matters when it runs.
pub fn acts(text: &str) -> bool {
    text.strip_prefix("mut ").unwrap_or(text).contains("mut ")
}

pub fn is_name(text: &str) -> bool {
    !text.is_empty()
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !text.starts_with(|c: char| c.is_ascii_digit())
}

/// `-300i32.to_u8()` would be a negative number and a call of it.
pub fn negated(text: &str) -> String {
    let called = text.starts_with(|c: char| c.is_ascii_digit()) && text.contains('(');
    if called { format!("-({text})") } else { format!("-{}", atom(text)) }
}

pub fn is_literal(text: &str) -> bool {
    let t = text.trim_start_matches('-');
    t.starts_with(|c: char| c.is_ascii_digit()) && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        || matches!(text, "true" | "false" | "()" | ".None")
        || text.starts_with('"') && atom(text) == text
}

/// Refuse to assign to `if c { a } else { b }`.
fn not_chosen(place: &str, span: Span) -> R<()> {
    match ["if ", "match "].iter().any(|k| place.trim_start_matches('(').starts_with(k)) {
        true => no(span, "assigning to a place that is chosen by an expression"),
        false => Ok(()),
    }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    pub fn new(tr: &'a mut Tr<'tcx>, thir: Rc<Thir<'tcx>>, args: GenericArgsRef<'tcx>) -> Self {
        Cx {
            tr,
            thir,
            args,
            at: rustc_span::DUMMY_SP,
            vars: HashMap::new(),
            out: Vec::new(),
            used: HashSet::new(),
            tables: HashMap::new(),
            tops: Vec::new(),
            ways_out: HashMap::new(),
            payloads: HashMap::new(),
            ways: HashMap::new(),
            takes_payloads: false,
            left_through: false,
            in_guard: false,
            in_lazy: false,
            fixed: HashSet::new(),
            loops: Vec::new(),
            refills: Vec::new(),
            held: Vec::new(),
            returns: None,
            in_closure: false,
            caught: HashSet::new(),
            outside: HashSet::new(),
            reading: false,
            found_in: HashMap::new(),
            sizing: false,
            made: 0,
            never: "()".into(),
            calls: BTreeSet::new(),
            needs: BTreeSet::new(),
            expanding: Vec::new(),
            output: None,
            keeps_views: false,
            copied_lists: Vec::new(),
            tried_again: Default::default(),
            pending_copies: Vec::new(),
            windows: HashMap::new(),
            items: HashSet::new(),
            turns: HashMap::new(),
            copied_items: HashSet::new(),
            copied_from: Default::default(),
            views: HashSet::new(),
            hex: None,
            ahead: None,
            ahead_lists: None,
            gathered: HashSet::new(),
            drops: false,
            seeding: false,
            temporaries: HashSet::new(),
            given: Vec::new(),
            uses: Default::default(),
            exits: Vec::new(),
            in_place: false,
            passes_text: false,
            entering: Vec::new(),
            splits: Vec::new(),
            params: Vec::new(),
            lent: Vec::new(),
            cutting: Vec::new(),
            staying: HashSet::new(),
            turned: HashMap::new(),
            tuple_parts: HashMap::new(),
            entries: HashMap::new(),
            choice: None,
            landings: Vec::new(),
            indexes: false,
            unchecked: Vec::new(),
            holds: Vec::new(),
            sure_at: HashMap::new(),
            nest: Vec::new(),
            kept: HashMap::new(),
            straight: HashSet::new(),
            arm_taken: None,
            arm_next: None,
            spreads: Vec::new(),
            subject: None,
            children: Vec::new(),
            holders: Vec::new(),
            leaving: HashSet::new(),
            unread: HashMap::new(),
            parts: Vec::new(),
            opened: HashMap::new(),
            outlives: false,
            lasting: false,
            beside: HashMap::new(),
            sources: Vec::new(),
            functions: HashMap::new(),
            iterators: HashMap::new(),
            asked: String::new(),
            within: String::new(),
            caller: None,
            scope: None,
            open_cells: HashSet::new(),
            later: HashMap::new(),
            cell_roots: HashSet::new(),
            viewed: HashMap::new(),
            referred: HashSet::new(),
            failures: Vec::new(),
        }
    }

    /// `x` in `&*x`.
    pub fn referent(&self, e: ExprId) -> ExprId {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::Borrow { arg, .. } => self.referent(*arg),
            ExprKind::Deref { arg } if self.et(*arg).is_ref() => self.referent(*arg),
            _ => e,
        }
    }

    pub fn mono<T: TypeFoldable<rustc_middle::ty::TyCtxt<'tcx>>>(&self, value: T) -> T {
        self.tr.messages(self.tr.tcx.instantiate_and_normalize_erasing_regions(
            self.args,
            self.tr.env(),
            ty::EarlyBinder::bind(self.tr.tcx, value),
        ))
    }

    pub fn et(&self, e: ExprId) -> Ty<'tcx> {
        self.mono(self.thir[e].ty)
    }

    /// The body that is translated.
    fn body_span(&self) -> Span {
        self.thir.exprs.iter().last().map_or(rustc_span::DUMMY_SP, |e| e.span)
    }

    pub fn span(&self, e: ExprId) -> Span {
        // The place in Bald, not in the macro that wrote the expression.
        self.thir[e].span.source_callsite()
    }

    pub fn fresh(&mut self, base: &str) -> String {
        let base = safe(base);
        let mut name = base.clone();
        let mut n = 2;
        // A variable would hide a function of the same name.
        while self.tr.functions.contains(&name) || !self.used.insert(name.clone()) {
            name = format!("{base}_{n}");
            n += 1;
        }
        name
    }

    pub fn see_view(&mut self, name: &str) {
        self.views.insert(name.to_owned());
    }

    pub fn push(&mut self, line: impl Into<String>) {
        let mut line = line.into();
        if line.is_empty() {
            // What it would have put back is there already.
            return;
        }
        if line.starts_with("let ") && line.lines().next().is_some_and(|l| l.contains(": [u8] = ")) {
            // The type is said here, and a part of a literal could not leave the function.
            let mut whole = [line];
            crate::gaps::given_back(&mut whole);
            [line] = whole;
        }
        if let Some((_, rest)) = line.strip_prefix("let ").and_then(|l| l.split_once(": "))
            && let Some((of, items)) = rest.split_once(" = [")
            && of.contains("[u8]")
            && !of.contains('\n')
            && items.contains("\"[..]")
        {
            // A literal is whole where a list says the type of its items, and lasts then.
            line = crate::gaps::whole_literals(&line);
        }
        // A slice of what a name is a view of, and of the list that an `Option` holds a view of.
        if !line.contains('\n')
            && let Some((_, of)) = line.strip_prefix("let ").and_then(|l| l.split_once(": [")?.1.split_once("] = "))
            && (self.views.contains(of) || self.is_mut_slice(of))
        {
            line.push_str("[..]");
        }
        // What an `Option` or `Result` has of a view is one.
        if let Some((name, shown, of)) = line
            .strip_prefix("let ")
            .and_then(|l| l.strip_suffix('?')?.split_once(": "))
            .and_then(|(name, l)| l.split_once(" = ").map(|(shown, of)| (name, shown, of)))
            && shown.starts_with('(')
            && self.views.contains(&format!("{} has a view", of.trim_start_matches("(move ").trim_end_matches(')')))
        {
            line = format!("let {name}: view {shown} = {of}?");
        }
        if let Some((name, shown)) = line.strip_prefix("let ").and_then(|l| l.split_once(": "))
            && ["Option<view (", "Result<view ("].iter().any(|s| shown.starts_with(s))
        {
            self.views.insert(format!("{name} has a view"));
        }
        // So does the list that a call lends, and one that a variable views.
        if let Some((_, of)) = line.strip_prefix("let ").and_then(|l| l.split_once(": [")?.1.split_once("] = "))
            && (self.tr.lends_list(of) || self.views.contains(of))
        {
            line.push_str("[..]");
        }
        // A copy of a record that `?` finds in a list.
        if let Some((name, shown, of)) = line
            .strip_prefix("let ")
            .and_then(|l| l.split_once(": "))
            .and_then(|(name, l)| l.split_once(" = (if ").map(|(shown, of)| (name.to_owned(), shown.to_owned(), of)))
            && of.ends_with(")?")
            && of.contains(&format!("Option<view {shown}>.Some("))
        {
            let seen = self.temp("seen", &format!("view {shown}"), &format!("(if {of}"));
            line = format!("let {name}: {shown} = {seen}.to_owned()");
        }
        // A copy of a record that an arm finds in a list.
        if let Some((shown, of)) = line.strip_prefix("let ").and_then(|l| l.split_once(": ")?.1.split_once(" = match "))
            && of.split_once('\n').is_some_and(|(head, _)| head.contains(&format!("Option<view {shown}>.Some(")))
            && let Some(found) = of.lines().nth(1).and_then(|l| l.trim().strip_prefix(".Some(")?.split_once(") => "))
            && found.0 == found.1
        {
            line = line.replacen(
                &format!(".Some({0}) => {0}", found.0),
                &format!(".Some({0}) => {0}.to_owned()", found.0),
                1,
            );
        }
        if let Some((name, _)) = line.strip_prefix("let ").and_then(|l| l.split_once(": view "))
            && is_name(name)
        {
            self.views.insert(name.to_owned());
        }
        // What an arm finds in such an `Option` is a view too.
        if let Some((name, _)) = line.strip_prefix("let ").and_then(|l| l.split_once(": Option<view "))
            && is_name(name)
        {
            self.views.insert(format!("{name}?"));
        }
        // So is what a `let .Some(x)` finds there.
        if let Some((name, of)) = line.strip_prefix("let .Some(").and_then(|l| l.split_once(") = "))
            && of.split_once(" else").is_some_and(|(of, _)| self.views.contains(&format!("{of}?")))
        {
            self.views.insert(name.to_owned());
        }
        if !self.unchecked.is_empty() {
            self.check_before(&line);
        }
        self.end_block(&line);
        self.out.push(line);
    }

    /// `let name: type = value`, returning the name.
    pub fn temp(&mut self, base: &str, t: &str, value: &str) -> String {
        if let (Some(item), false, Some((call, at))) =
            (t.strip_prefix("view "), self.loops.is_empty(), item_of_call(value))
        {
            // In a loop, Blood takes the item for one of a list that ends with this step.
            let items = self.temp("items", &format!("[{item}]"), call);
            return self.temp(base, t, &format!("{items}[{at}]"));
        }
        let name = self.fresh(base);
        if t.starts_with("view ") && crate::once::is_plain(value) {
            self.viewed.insert(name.clone(), value.to_owned());
        }
        // Blood makes lists of `[1]` only in an array that the variable owns.
        let owned = t.strip_prefix("view ").filter(|t| t.starts_with("[Vec<") && value.starts_with("[["));
        let t = owned.unwrap_or(t);
        let shown = if crate::gaps::lends_payload(t, value) { String::new() } else { format!(": {t}") };
        self.push(format!("let {name}{shown} = {}", unsuffixed(value)));
        name
    }

    /// Run `f` with an empty buffer; return its statements and result.
    pub fn buffer<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<(Vec<String>, T)> {
        self.check_now();
        let saved = std::mem::take(&mut self.out);
        self.made += 1;
        self.nest.push(self.made);
        let result = f(self);
        self.check_now();
        self.nest.pop();
        let lines = std::mem::replace(&mut self.out, saved);
        Ok((lines, result?))
    }

    /// Run `f` on a copy of everything, to learn what it finds and leave no trace of it.
    pub fn trial<T>(&mut self, f: impl FnOnce(&mut Cx<'_, 'tcx>) -> R<T>) -> R<T> {
        let mut tr = self.tr.clone();
        f(&mut Cx {
            caught: self.caught.clone(),
            tr: &mut tr,
            thir: self.thir.clone(),
            args: self.args,
            at: self.at,
            vars: self.vars.clone(),
            out: Vec::new(),
            used: self.used.clone(),
            tables: self.tables.clone(),
            tops: self.tops.clone(),
            ways_out: self.ways_out.clone(),
            payloads: self.payloads.clone(),
            ways: self.ways.clone(),
            takes_payloads: self.takes_payloads,
            left_through: self.left_through,
            in_guard: self.in_guard,
            in_lazy: self.in_lazy,
            fixed: self.fixed.clone(),
            loops: self.loops.clone(),
            refills: self.refills.clone(),
            held: self.held.clone(),
            returns: self.returns,
            in_closure: self.in_closure,
            outside: self.outside.clone(),
            reading: self.reading,
            found_in: self.found_in.clone(),
            sizing: false,
            made: self.made,
            never: self.never.clone(),
            calls: self.calls.clone(),
            needs: self.needs.clone(),
            expanding: self.expanding.clone(),
            output: self.output,
            keeps_views: self.keeps_views,
            copied_lists: self.copied_lists.clone(),
            tried_again: self.tried_again.clone(),
            pending_copies: self.pending_copies.clone(),
            windows: self.windows.clone(),
            items: self.items.clone(),
            turns: self.turns.clone(),
            copied_items: self.copied_items.clone(),
            copied_from: self.copied_from.clone(),
            views: self.views.clone(),
            hex: self.hex,
            ahead: self.ahead.clone(),
            ahead_lists: self.ahead_lists.clone(),
            gathered: self.gathered.clone(),
            drops: self.drops,
            seeding: self.seeding,
            temporaries: self.temporaries.clone(),
            given: self.given.clone(),
            uses: self.uses.clone(),
            exits: self.exits.clone(),
            in_place: self.in_place,
            passes_text: self.passes_text,
            entering: self.entering.clone(),
            splits: self.splits.clone(),
            params: self.params.clone(),
            lent: self.lent.clone(),
            cutting: self.cutting.clone(),
            staying: self.staying.clone(),
            turned: self.turned.clone(),
            tuple_parts: self.tuple_parts.clone(),
            entries: self.entries.clone(),
            choice: self.choice.clone(),
            landings: self.landings.clone(),
            indexes: self.indexes,
            unchecked: self.unchecked.clone(),
            holds: self.holds.clone(),
            sure_at: self.sure_at.clone(),
            nest: self.nest.clone(),
            kept: self.kept.clone(),
            straight: self.straight.clone(),
            arm_taken: None,
            arm_next: None,
            spreads: Vec::new(),
            subject: None,
            children: Vec::new(),
            holders: self.holders.clone(),
            leaving: self.leaving.clone(),
            unread: self.unread.clone(),
            parts: self.parts.clone(),
            opened: self.opened.clone(),
            outlives: self.outlives,
            lasting: self.lasting,
            beside: self.beside.clone(),
            sources: self.sources.clone(),
            functions: self.functions.clone(),
            iterators: self.iterators.clone(),
            asked: self.asked.clone(),
            within: self.within.clone(),
            caller: self.caller.clone(),
            scope: self.scope.clone(),
            open_cells: self.open_cells.clone(),
            later: self.later.clone(),
            cell_roots: self.cell_roots.clone(),
            viewed: self.viewed.clone(),
            referred: self.referred.clone(),
            failures: self.failures.clone(),
        })
    }

    pub fn made_target(&mut self) -> Target {
        self.made += 1;
        Target::Made(self.made)
    }

    /// How a parameter of this type is written: mode and type.
    pub fn param(&mut self, t: Ty<'tcx>, span: Span) -> R<(&'static str, String)> {
        self.tr.param_type(t, span)
    }

    pub fn closure_type(&mut self, t: Ty<'tcx>, name: String, span: Span) -> R<Clo<'tcx>> {
        let t = self.tr.called_type(t);
        let sig = match t.kind() {
            ty::Closure(_, args) => args.as_closure().sig(),
            ty::FnDef(def, args) => {
                let sig = self.tr.signature(*def, args.no_bound_vars().unwrap());
                return Ok(Clo::Param { name, inputs: sig.inputs().to_vec(), output: sig.output() });
            }
            ty::FnPtr(..) => {
                let sig = self.tr.tcx.instantiate_bound_regions_with_erased(t.fn_sig(self.tr.tcx));
                return Ok(Clo::Param { name, inputs: sig.inputs().to_vec(), output: sig.output() });
            }
            _ => match self.tr.dyn_signature(t) {
                Some((inputs, output)) => return Ok(Clo::Param { name, inputs, output }),
                None => return no(span, "a function value"),
            },
        };
        let sig = self.tr.tcx.instantiate_bound_regions_with_erased(sig);
        let sig = self.mono(sig);
        let ty::Tuple(inputs) = sig.inputs()[0].kind() else { return no(span, "closure signature") };
        Ok(Clo::Param { name, inputs: inputs.to_vec(), output: sig.output() })
    }

    pub fn peel(&self, mut e: ExprId) -> ExprId {
        loop {
            e = match &self.thir[e].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::PlaceTypeAscription { source, .. } | ExprKind::ValueTypeAscription { source, .. } => *source,
                ExprKind::ValueExpr { source } => *source,
                ExprKind::ByUse { expr, .. } => *expr,
                ExprKind::Block { block } => {
                    let block = &self.thir[*block];
                    match block.expr {
                        Some(tail) if block.stmts.is_empty() && !block.targeted_by_break => tail,
                        _ => return e,
                    }
                }
                _ => return e,
            };
        }
    }

    /// Whether this is a parameter `&mut [T]`. Blood lets a struct with two views of its name not leave a loop.
    fn is_mut_slice(&self, name: &str) -> bool {
        self.params
            .iter()
            .any(|(of, t)| of == name && t.ref_mutability() == Some(ty::Mutability::Mut) && t.peel_refs().is_slice())
    }

    /// Blood makes no slice of a constant's part in a guard, so that is in a variable of the function.
    fn part_in_guard(&mut self, text: String, t: Ty<'tcx>, span: Span) -> R<String> {
        let part = text.split_once('.').is_some_and(|(of, _)| self.tr.constant_types.contains_key(of));
        if !self.in_guard || !part || !self.is_path(&text) {
            return Ok(text);
        }
        if let Some(name) = self.tables.get(&text) {
            return Ok(name.clone());
        }
        let name = self.fresh(text.rsplit('.').next().unwrap());
        let shown = self.tr.ty(t, span)?;
        self.tops.push(format!("let {name}: {shown} = {text}"));
        self.tables.insert(text, name.clone());
        Ok(name)
    }

    pub fn is_place(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::VarRef { .. }
            | ExprKind::UpvarRef { .. }
            | ExprKind::Deref { .. }
            | ExprKind::StaticRef { .. } => true,
            ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => self.is_place(*lhs),
            _ => false,
        }
    }

    /// Whether this is an item of a constant list, or a part of one, which lasts as long as the program.
    fn in_a_constant(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Index { lhs, .. } => matches!(self.thir[self.peel(*lhs)].kind, ExprKind::NamedConst { .. }),
            ExprKind::Field { lhs, .. } => self.in_a_constant(*lhs),
            _ => false,
        }
    }

    /// A constant whose items are lent: Blood wants it in a variable, which is
    /// made once, at the start of the function.
    fn table(&mut self, text: String, t: Ty<'tcx>, span: Span) -> R<String> {
        let item = t.peel_refs().builtin_index();
        let made = text.ends_with("()");
        if !made && (!self.tr.constant_types.contains_key(&text) || item.is_none_or(|i| self.tr.by_value(i))) {
            return Ok(text);
        }
        if let Some(name) = self.tables.get(&text) {
            return Ok(name.clone());
        }
        let shown = self.tr.constant_types[&text].clone();
        let base = text.trim_end_matches("_const()").to_lowercase();
        let mut value = self.tr.spelled_out.get(&text).unwrap_or(&text).clone();
        if let (true, Some(item)) = (made, item) {
            let whole = self.fresh(&format!("all_{base}"));
            self.tops.push(format!("let {whole}: {shown} = {value}"));
            if self.tr.refers(item) {
                // What a slice of it gives is tied to this function, and what the array gives isn't.
                self.tables.insert(text, whole.clone());
                return Ok(whole);
            }
            value = whole;
        }
        let shown = match item {
            Some(item) => format!("[{}]", self.tr.ty(item, span)?),
            None => shown,
        };
        let name = self.fresh(&base);
        self.tops.push(format!("let {name}: {shown} = {value}"));
        self.tables.insert(text, name.clone());
        Ok(name)
    }

    // Statements

    /// The lines of a block whose last one is its value, unless it has none.
    pub fn body(&mut self, e: ExprId, discard: bool) -> R<Vec<String>> {
        let t = self.et(e);
        let mut inner = self.peel(e);
        while let ExprKind::NeverToAny { source } = &self.thir[inner].kind {
            inner = self.peel(*source);
        }
        let never = self.et(inner).is_never();
        let given = std::mem::take(&mut self.given);
        let first = self.refills.len();
        for (name, t) in given {
            self.drop_later(&name, t, self.span(e))?;
        }
        let dropped = self.refills.split_off(first);
        let before = self.refills.clone();
        let end = self.arm_end(e);
        let taken = self.arm_taken;
        if let (Some(end), Some((at, _))) = (end, taken)
            && end <= at
        {
            self.arm_taken = Some((at, self.nest.len() + 1));
        }
        let filled = self.buffer(|cx| {
            if discard || t.is_unit() || never {
                let shown = if never && !discard { cx.never_type(t, cx.span(e))? } else { "()".into() };
                let (open, held) = (end.unwrap_or(cx.refills.len()), cx.held.len());
                cx.refills.extend(dropped);
                let saved = std::mem::replace(&mut cx.never, shown);
                let done = cx.discard(inner);
                cx.never = saved;
                done?;
                return cx.close(open, held, None).map(|_| ());
            }
            let (open, held) = (end.unwrap_or(cx.refills.len()), cx.held.len());
            cx.refills.extend(dropped);
            let value = cx.val(e)?;
            let value = cx.close(open, held, Some((value, e)))?.unwrap();
            cx.push(value);
            Ok(())
        });
        self.arm_taken = taken;
        let (lines, ()) = filled?;
        if end.is_some() {
            // The other arms have them too.
            self.refills = before;
        }
        Ok(lines)
    }

    pub fn discard(&mut self, e: ExprId) -> R<()> {
        if self.lands(e)? || self.meets_children(e)? {
            return Ok(());
        }
        if self.loose_thread(e)? {
            return Ok(());
        }
        if self.begins_exit(e) {
            return self.in_exit(e, |cx| cx.discard(e));
        }
        if let Some(from) = self.frees_place(e) {
            return self.with_split(e, from, |cx| cx.discard(e));
        }
        let span = self.span(e);
        if self.drops && self.tr.dropped(self.et(e)) != crate::host::Dropped::Never {
            return self.drop_now(e);
        }
        let thir = self.thir.clone();
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.discard(*value),
            ExprKind::NeverToAny { source } | ExprKind::ValueExpr { source } => self.discard(*source),
            ExprKind::Block { block } => {
                let b = &thir[*block];
                if b.targeted_by_break {
                    let region = b.region_scope;
                    return self.labelled(vec![Target::Scope(region)], None, |cx| cx.block(*block, true).map(|_| None));
                }
                self.block(*block, true).map(|_| ())
            }
            ExprKind::If { .. } if self.is_shortcut(e) => Ok(()),
            ExprKind::If { cond, then, else_opt, .. } => self.if_(*cond, *then, *else_opt, true).map(|_| ()),
            ExprKind::Match { .. } => {
                let text = self.match_(e, true)?;
                if !text.is_empty() {
                    self.push(text);
                }
                Ok(())
            }
            ExprKind::Loop { body } => self.loop_(e, *body, true).map(|_| ()),
            ExprKind::Call { .. } if self.fill_entry(e)? => Ok(()),
            // Nobody writes through what it returns.
            ExprKind::Call { fun, args, .. }
                if self.et(e).ref_mutability() == Some(ty::Mutability::Mut)
                    && matches!(self.et(*fun).kind(), ty::FnDef(def, _) if def.is_local()) =>
            {
                let open = self.refills.len();
                let (place, indexed) =
                    self.with_indices(|cx| cx.mut_call(*fun, args, span).map(Option::unwrap_or_default))?;
                if indexed {
                    self.check_indices(&place);
                }
                self.check_end(&place);
                self.put_back(open);
                Ok(())
            }
            // The iterator that it returns is dropped here.
            ExprKind::Call { fun, args, .. } if matches!(self.et(*fun).kind(), ty::FnDef(def, _) if self.std_name(*def) == "Vec::splice") => {
                self.splice(args, span)
            }
            ExprKind::Call { args, .. } if self.fills_tree(e) => self.fill_tree(args, span),
            ExprKind::Call { fun, args, .. }
                if self.lookup_call(e).is_some_and(|(name, _)| name.starts_with("Entry::or_")) =>
            {
                self.mut_call(*fun, args, span).map(|_| ())
            }
            ExprKind::Assign { lhs, rhs } => {
                if self.assign_later(*lhs, *rhs, span)? || self.assign_turned(*lhs, *rhs)? {
                    return Ok(());
                }
                if self.et(*lhs).is_ref() && self.et(*lhs).ref_mutability() == Some(ty::Mutability::Mut) {
                    let place = self.place(*lhs)?;
                    if let Some((from, to)) = self.windows.get(&place).cloned() {
                        let (base, ..) = split_slice(&place).unwrap();
                        let new = self.mut_place(*rhs)?;
                        let (of, low, high) = self.window(&new)?;
                        if of == place {
                            // A part of itself.
                            self.push(format!("{to} = {from} + {high}"));
                            if low != "0" {
                                self.push(format!("{from} += {low}"));
                            }
                            return Ok(());
                        }
                        if of != base {
                            return no(span, "pointing a `&mut` variable at another place");
                        }
                        self.push(format!("{from} = {low}"));
                        self.push(format!("{to} = {high}"));
                        return Ok(());
                    }
                    return no(span, "assigning to a `&mut` variable");
                }
                if let Some(pipe) = self.pipe_place(*lhs) {
                    return self.assign_pipe(&pipe, *rhs, span);
                }
                let to = self.et(*lhs);
                if self.tr.is_function_ref(to) || !self.tr.function_places(to).is_empty() {
                    return self.assign_function(*lhs, *rhs, span);
                }
                let value = self.with_sources(|cx| {
                    let value = cx.val(*rhs)?;
                    if cx.tr.carries(cx.et(*lhs)) {
                        let place = cx.buffer(|cx| cx.with_sources(|cx| cx.place(*lhs)))?.1;
                        cx.check_places(&place, cx.et(*lhs), span)?;
                    }
                    Ok(value)
                })?;
                let value = if !value.starts_with('"') && self.is_owned_text(*lhs) {
                    format!("rs.own_text({value})")
                } else if self.is_owned_list(*lhs) {
                    format!("std.slice.to_vec({value})")
                } else {
                    value
                };
                if let Some(next) = self.end_taken(*lhs)? {
                    self.push(format!("{next} = .Some({value})"));
                    return Ok(());
                }
                let (more, place) = self.buffer(|cx| cx.place(*lhs))?;
                if self.drops && self.tr.dropped(self.et(*lhs)) != crate::host::Dropped::Never {
                    return self.replace_dropped(*lhs, &place, more, &value, span);
                }
                let boxed = place.contains(".view()") && !is_literal(&value);
                // Rust finds the place last.
                let value = if (more.is_empty() || is_literal(&value))
                    && !boxed
                    && !(place.contains('[') && self.effects(*rhs))
                    && (!self.acts_in(*lhs, &place) || is_literal(&value))
                {
                    value
                } else {
                    let t = self.et(*rhs);
                    let t = self.tr.ty(t, span)?;
                    let name = self.temp("value", &t, &value);
                    if self.tr.is_copy(self.et(*rhs)) { name } else { format!("move {name}") }
                };
                self.out.extend(more);
                let place = self.out_of_box(*lhs, place, span)?;
                let place = self.flat(place);
                not_chosen(&place, span)?;
                if place.ends_with(']') && split_slice(&place).is_some() {
                    // An array inside a longer slice.
                    let value = self.hold(&value, self.et(*rhs), "value", span)?;
                    self.push(format!("rs.copy_from(mut {place}, {value})"));
                    return Ok(());
                }
                self.push(format!("{place} = {}", unsuffixed(&value)));
                Ok(())
            }
            ExprKind::AssignOp { op, lhs, rhs } => self.assign_op(*op, *lhs, *rhs, span),
            ExprKind::Break { label, value } => {
                let target = Target::Scope(*label);
                let value = match value {
                    Some(v) if !self.et(*v).is_unit() => Some(self.val(*v)?),
                    Some(v) => {
                        self.discard(*v)?;
                        None
                    }
                    None => None,
                };
                self.leave(target, false, value, span)
            }
            ExprKind::Continue { label } => self.leave(Target::Scope(*label), true, None, span),
            ExprKind::Return { value } => {
                let value = match value {
                    Some(v) if let Some(value) = self.returned_failure(*v, span)? => Some(value),
                    Some(v) if let Some(error) = self.error_for_place(*v) => {
                        let error = self.val(error)?;
                        Some(format!(".Err({})", unsuffixed(&error)))
                    }
                    Some(v) if !self.et(*v).is_unit() => Some(self.val(*v)?),
                    Some(v) => {
                        self.discard(*v)?;
                        None
                    }
                    None => None,
                };
                self.return_(value, span)
            }
            ExprKind::Let { .. } => no(span, "`let` as a value"),
            _ if self.et(e).is_unit() || self.et(e).is_never() => {
                let text = self.val(e)?;
                if text != "()" {
                    self.push(text);
                }
                Ok(())
            }
            _ if self.is_place(e) => {
                // The place itself can be missing.
                if self.effects(e) && self.tr.is_copy(self.et(e)) {
                    let shown = self.tr.ty(self.et(e), span)?;
                    let place = self.place(e)?;
                    self.temp("looked", &shown, &place);
                }
                Ok(())
            }
            _ => {
                if let Some(text) = self.only_put(e, span)? {
                    self.push(format!("let _ = {text}"));
                    return Ok(());
                }
                if self.tr.is_iterator(self.et(e)) {
                    let mut pipe = self.pipeline(e)?;
                    return self.found_now(&mut pipe, span);
                }
                let text = self.val(e)?;
                if !is_literal(&text) && !is_name(&text) && text != ".Ok(())" {
                    self.push(format!("let _ = {text}"));
                }
                Ok(())
            }
        }
    }

    pub fn return_(&mut self, value: Option<String>, span: Span) -> R<()> {
        // A lookup only says what it finds.
        let value = value.filter(|v| v != ".None" || !self.output.is_some_and(|t| t.is_unit()));
        if self.fails(value.as_deref(), span)? {
            return Ok(());
        }
        if let Some(n) = self.returns {
            return self.leave(Target::Return(n), false, value, span);
        }
        let shown = self.output.filter(|_| value.is_some()).map(|t| self.tr.ty(t, span)).transpose()?;
        self.refill_to(0, value, shown, |v| match v {
            Some(v) => {
                let mut line = [format!("return {}", unsuffixed(&v))];
                crate::gaps::given_back(&mut line);
                line.concat()
            }
            None => "return".into(),
        })
    }

    /// Put moved values back before a jump out of `depth` loops.
    fn refill_to(
        &mut self,
        depth: usize,
        value: Option<String>,
        shown: Option<String>,
        jump: impl FnOnce(Option<String>) -> String,
    ) -> R<()> {
        let outlives = std::mem::take(&mut self.outlives);
        // One that is empty was moved for good.
        let mut refills: Vec<_> =
            self.refills.iter().rev().filter(|r| r.0 >= depth && !r.1.is_empty()).map(|r| r.1.clone()).collect();
        if outlives {
            self.leaving.extend(refills.extract_if(.., |r| crate::once::is_hold(r)));
        }
        let value = match value {
            Some(v) if !refills.is_empty() && !is_literal(&v) => {
                let name = self.fresh("result");
                let shown = shown.map_or(String::new(), |t| format!(": {t}"));
                self.push(format!("let {name}{shown} = {v}"));
                Some(format!("move {name}"))
            }
            v => v,
        };
        for refill in refills {
            self.push(refill);
        }
        let line = jump(value);
        self.push(line);
        Ok(())
    }

    /// A Blood `break` or `continue`, through other loops if necessary.
    pub fn leave(&mut self, target: Target, again: bool, value: Option<String>, span: Span) -> R<()> {
        let hit = |l: &Loop| l.names(target, again);
        let Some(at) = self.loops.iter().rposition(hit) else {
            // A loop of one turn has no next one.
            if again && self.loops.iter().any(|l| l.breaks.contains(&target)) {
                return self.leave(target, false, value, span);
            }
            return no(span, "a jump out of a closure");
        };
        if let (Target::Return(id), Some(v)) = (target, &value) {
            self.leaves_with(id, v);
        }
        self.outlives = self.takes_held(target, value.is_some(), self.loops[at].valued.as_deref(), span)?;
        if at + 1 == self.loops.len() {
            let shown = self.loops[at].valued.clone();
            return self.refill_to(at + 1, value, shown, |v| match (again, v) {
                (true, _) => "continue".into(),
                (false, Some(v)) => format!("break {}", unsuffixed(&v)),
                (false, None) => "break".into(),
            });
        }
        let slot = match value {
            None => None,
            Some(v) => {
                let v = self.leaves_loops(v, span);
                let slot = match self.loops[at].slot.clone() {
                    Some(slot) => slot,
                    None => {
                        let slot = self.fresh("found");
                        self.loops[at].slot = Some(slot.clone());
                        slot
                    }
                };
                Some(format!("{slot} = .Some({v})"))
            }
        };
        let flag = self.fresh("leave");
        // Blood would take a value that is moved back inside a loop for one that is gone after it.
        let before = self.refills.clone();
        for i in at + 1..self.loops.len() {
            let late = |r: &(usize, String)| r.0 == i && r.1.contains("move ") && !crate::once::is_hold(&r.1);
            let mut back: Vec<String> = self.refills.extract_if(.., |r| late(r)).map(|r| r.1).collect();
            back.reverse();
            self.loops[i].through.push((flag.clone(), target, again, back));
        }
        let done = self.refill_to(at + 1, None, None, |_| match slot {
            Some(slot) => format!("{slot}\n{flag} = true\nbreak"),
            None => format!("{flag} = true\nbreak"),
        });
        self.refills = before;
        done
    }

    /// Emit a loop. `head` is `loop`, or a `while` or `for` header.
    /// `f` fills the body. Returns the loop's text; its flags are declared first.
    pub fn enclosed(
        &mut self,
        head: &str,
        breaks: Vec<Target>,
        continues: Option<Target>,
        value: Option<&str>,
        f: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<String> {
        // One that nothing continues runs once.
        let once = self.seeding && continues.is_none();
        let collects = !breaks.iter().any(|b| matches!(b, Target::Scope(_))) || value.is_some() || self.can_collect();
        let collects = collects && !once;
        self.loops.push(Loop {
            collects,
            breaks: breaks.clone(),
            continues,
            slot: None,
            valued: value.map(str::to_owned),
            kept: None,
            through: Vec::new(),
        });
        let filled = self.buffer(f);
        let done = self.loops.pop().unwrap();
        // What outlives the loop is put back by the jumps out of what is around it.
        for refill in &mut self.refills {
            refill.0 = refill.0.min(self.loops.len());
        }
        let (mut lines, ()) = filled?;
        let mut text = String::new();
        if let (Some(slot), Some(t)) = (&done.slot, value) {
            // Some exits leave from an inner loop, so every value goes through the slot.
            self.push(format!("let {slot}: Option<{t}> = .None"));
            let _ = &mut lines;
        }
        text.push_str(head);
        text.push(' ');
        text.push_str(&braces(&lines));
        self.left_through = !done.through.is_empty();
        for (flag, target, again, back) in done.through {
            // Declared once, outside every loop that it leaves.
            if !self.loops.iter().any(|l| l.through.iter().any(|t| t.0 == flag)) {
                self.push(format!("let {flag} = false"));
            }
            let here = self.loops.last().is_some_and(|l| l.names(target, again));
            let slot = self.loops.last().and_then(|l| l.slot.clone());
            let valued = self.loops.last().is_some_and(|l| l.valued.is_some());
            let jump = match (here, again) {
                (true, true) => "continue".to_owned(),
                (true, false) if valued => match slot {
                    Some(slot) => format!("break rs.taken(move {slot})"),
                    None => return no(rustc_span::DUMMY_SP, "a jump with a value through loops"),
                },
                _ => "break".to_owned(),
            };
            let jump = if !again || here { jump } else { "break".to_owned() };
            if back.is_empty() {
                text.push_str(&format!("\nif {flag} {{ {jump} }}"));
            } else {
                text.push_str(&format!("\nif {flag} {{\n{}\n{jump}\n}}", back.join("\n")));
            }
        }
        Ok(text)
    }

    /// Code that can be left early: one turn of a loop.
    pub fn labelled(
        &mut self,
        breaks: Vec<Target>,
        value: Option<String>,
        f: impl FnOnce(&mut Self) -> R<Option<String>>,
    ) -> R<()> {
        let text = self.enclosed("loop", breaks, None, value.as_deref(), |cx| {
            match f(cx)? {
                Some(v) => cx.push(format!("break {v}")),
                None => {
                    if !cx
                        .out
                        .last()
                        .is_some_and(|l| l.starts_with("return") || l.ends_with("break") || l.starts_with("break "))
                    {
                        cx.push("break");
                    }
                }
            }
            Ok(())
        })?;
        self.push(text);
        Ok(())
    }

    /// The statements of a block, and its value unless it is discarded.
    pub fn block(&mut self, id: thir::BlockId, discard: bool) -> R<Option<String>> {
        let thir = self.thir.clone();
        let block = &thir[id];
        if matches!(block.safety_mode, thir::BlockSafety::ExplicitUnsafe(_))
            && !block.span.from_expansion()
            && !self.only_maps(block.span)
        {
            return no(block.span, "an `unsafe` block");
        }
        self.stretch(&block.stmts, block.expr, discard, block.span)
    }

    /// Statements up to the end of a block, and its value unless it is discarded.
    pub fn stretch(
        &mut self,
        stmts: &[thir::StmtId],
        tail: Option<ExprId>,
        discard: bool,
        span: Span,
    ) -> R<Option<String>> {
        let never = self.never.clone();
        let mut section = None;
        let done = self.stretch_(stmts, tail, discard, span, &mut section);
        if done.is_err() {
            // The caller may try another way.
            self.never = never;
            self.calls.extend(section.into_iter().flatten());
        }
        done
    }

    fn stretch_(
        &mut self,
        stmts: &[thir::StmtId],
        tail: Option<ExprId>,
        discard: bool,
        span: Span,
        section: &mut Option<BTreeSet<String>>,
    ) -> R<Option<String>> {
        let thir = self.thir.clone();
        let (open, held) = (self.refills.len(), self.held.len());
        let never = std::mem::replace(&mut self.never, "()".into());
        let mut loans = Vec::new();
        for (i, stmt) in stmts.iter().enumerate() {
            let after = &stmts[i + 1..];
            if after.is_empty() && tail.is_none() {
                self.never = never.clone();
            }
            let locked = self.locked(*stmt, after, tail)?;
            if let Locked::Rest(value) = locked {
                self.never = never;
                if let Some(outer) = section.take() {
                    self.end_section(outer, span);
                }
                return self.close(open, held, value.zip(tail));
            }
            match &thir[*stmt].kind {
                _ if matches!(locked, Locked::Cell) => {}
                thir::StmtKind::Let { .. } if self.cell_guard(*stmt)? => {}
                thir::StmtKind::Let { initializer, .. } if self.opens_section(*initializer)? => {
                    let outer = std::mem::take(&mut self.calls);
                    section.get_or_insert_with(BTreeSet::new).extend(outer);
                }
                kind => {
                    let open = self.refills.len();
                    self.statement(*stmt, span)?;
                    if let thir::StmtKind::Let { pattern, .. } = kind {
                        self.note_loan(&mut loans, pattern, open);
                    }
                }
            }
            self.end_loans(&mut loans, after, tail);
        }
        self.never = never;
        let value = match tail {
            None => None,
            Some(e) if discard => {
                self.discard(e)?;
                None
            }
            Some(e) => Some((self.val(e)?, e)),
        };
        if let Some(outer) = section.take() {
            self.end_section(outer, span);
        }
        self.close(open, held, value)
    }

    /// One statement, with the end of its temporaries.
    fn statement(&mut self, stmt: thir::StmtId, span: Span) -> R<()> {
        let (open, held) = (self.refills.len(), self.held.len());
        match &self.thir.clone()[stmt].kind {
            thir::StmtKind::Expr { expr, .. } => {
                self.discard(*expr)?;
                self.close(open, held, None)?;
            }
            thir::StmtKind::Let { pattern, initializer, else_block, .. } => {
                self.let_(pattern, *initializer, *else_block)?;
                if self.held.len() > held {
                    return no(span, "a `borrow_mut` that is kept");
                }
                self.check_else(open, *else_block, None, span)?;
                self.end_cells(open);
                self.end_let(open);
                self.end_lent(pattern, open);
            }
        }
        Ok(())
    }

    /// Put back what `lend` took out since there were `open` refills.
    pub fn close(&mut self, open: usize, held: usize, value: Option<(String, ExprId)>) -> R<Option<String>> {
        self.held.truncate(held);
        let last = self.out.last().and_then(|l| l.lines().last()).unwrap_or("").to_owned();
        let left = ["return", "break", "continue"].iter().any(|k| last.starts_with(k));
        let lasting = value.as_ref().is_some_and(|v| self.tr.refers(self.et(v.1)));
        let outliving = self.outliving(open, lasting, left);
        if self.refills.iter().skip(open).all(|r| r.1.is_empty()) {
            self.refills.truncate(open);
            self.refills.extend(outliving);
            return Ok(value.map(|v| v.0));
        }
        let value = match value {
            Some((text, e)) if !is_literal(&text) => {
                let t = self.et(e);
                let shown = self.tr.ty(t, self.span(e))?;
                let name = self.temp("result", &shown, &text);
                Some(self.passed(&name, t))
            }
            v => v.map(|v| v.0),
        };
        while self.refills.len() > open {
            let (_, line) = self.refills.pop().unwrap();
            self.end_places(&line);
            if !left && !line.is_empty() {
                self.push(line);
            }
        }
        self.refills.extend(outliving);
        Ok(value)
    }

    /// Take the payload out of the `Option` in `place`, for a `&mut` to it. It
    /// goes back at the end of the statement or block. `none` ends the other arm.
    pub fn lend(&mut self, place: &str, item: Ty<'tcx>, mut none: Vec<String>, span: Span) -> R<String> {
        let place = self.settled_place(place)?;
        if self.reading {
            let v = self.fresh("v");
            self.push(format!("let .Some({v}) = {place} else {}", braces(&none)));
            return Ok(v);
        }
        let copy = self.tr.is_copy(item);
        if !copy && self.beside_views(&place) {
            // Blood takes what an arm finds there for a view of the whole struct.
            self.takes_views(item, span)?;
            let shown = self.tr.ty(item, span)?;
            self.push(format!("if {place} is .None {}", braces(&none)));
            let name = self.temp("lent", &shown, &format!("rs.taken(move {place})"));
            let back = self.passed(&name, item);
            self.refills.push((self.loops.len(), format!("{place} = .Some({back})")));
            return Ok(name);
        }
        // A closure can't move what it captured, and what a loop after this uses can't stay moved.
        let leaves = none.iter().any(|l| l.starts_with("break") || l.starts_with("leave"));
        let replaced = !copy && !place.contains('[') && (self.in_closure || leaves);
        if !copy && !replaced && !place.contains('[') && none.iter().any(|l| l.starts_with("return")) {
            // Blood sees that the place was moved from.
            none.insert(0, format!("{place} = .None"));
        }
        let shown = self.tr.ty(item, span)?;
        let whole = match copy {
            true => place.clone(),
            // Blood does not move out of an element of a list, or what a closure captures.
            false
                if place.contains('[')
                    || self.outside.contains(place.split('.').next().unwrap()) && !self.tr.holds_view(item) =>
            {
                self.temp("whole", &format!("Option<{shown}>"), &format!("std.mem.replace(mut {place}, .None)"))
            }
            false if replaced => format!("std.mem.replace(mut {place}, .None)"),
            false => place.clone(),
        };
        let whole = if copy || replaced { whole } else { format!("move {whole}") };
        let v = self.fresh("v");
        let name =
            self.temp("lent", &shown, &format!("match {whole} {{\n.Some({v}) => {v}\n.None => {}\n}}", braces(&none)));
        let back = self.passed(&name, item);
        self.refills.push((self.loops.len(), format!("{place} = .Some({back})")));
        Ok(name)
    }

    pub fn let_(&mut self, pat: &thir::Pat<'tcx>, init: Option<ExprId>, other: Option<thir::BlockId>) -> R<()> {
        let span = pat.span.source_callsite();
        let Some(init) = init else {
            // Rust proves that it is assigned before it is read.
            if let thir::PatKind::Leaf { subpatterns } = &pat.kind {
                return subpatterns.iter().try_for_each(|sub| self.let_(&sub.pattern, None, None));
            }
            let thir::PatKind::Binding { name, var, .. } = &pat.kind else {
                return no(span, "a pattern without a value");
            };
            let t = self.mono(pat.ty);
            let copy = self.tr.is_copy(t) || self.is_mutable(var.0);
            if let (ty::Adt(def, _), false) = (t.kind(), copy)
                && def.did().is_local()
                && self.tr.dropped(t) == crate::host::Dropped::Never
            {
                return self.declare_later(var.0, name.as_str(), t, span);
            }
            let zero = self.zero(t, span)?;
            let t = self.tr.ty(t, span)?;
            let name = self.temp(name.as_str(), &t, &zero);
            self.vars.insert(var.0, Var::Text(name));
            return Ok(());
        };
        if let Some(other) = other {
            let open = self.refills.len();
            self.let_else(pat, init, other)?;
            // Rust drops what it made for the value before the `else`.
            let made = |line: &str| {
                let of = line.split_once("(mut ").or(line.split_once("(move ")).map_or("", |r| r.1);
                self.temporaries.contains(of.split(['.', ')']).next().unwrap())
            };
            if self.refills.iter().skip(open).any(|r| made(&r.1)) {
                return no(span, "a temporary value that must be dropped before an `else`");
            }
            return Ok(());
        }
        if self.let_thread(pat, init)? {
            return Ok(());
        }
        self.bind_expr(pat, init)?;
        self.note_lent(pat, init);
        Ok(())
    }

    /// `let (groups, rest) = slice.as_chunks::<N>()`
    fn bind_chunks(&mut self, parts: &[thir::FieldPat<'tcx>], slice: ExprId, size: u64, span: Span) -> R<()> {
        let t = self.et(slice);
        let Some(item) = t.peel_refs().builtin_index() else { return no(span, "`as_chunks`") };
        let mutable = t.ref_mutability() == Some(ty::Mutability::Mut);
        let base = if mutable {
            let place = self.mut_place(slice)?;
            self.settled_place(&place)?
        } else {
            self.steady(slice)?
        };
        for part in parts {
            if part.field.as_usize() == 1 {
                let rest = format!("{base}[{base}.len() - {base}.len() % {size}..{base}.len()]");
                let rest = if mutable { self.flat(rest) } else { rest };
                let rest = if mutable { self.settled_place(&rest)? } else { rest };
                self.bind(&part.pattern, &rest, t)?;
                continue;
            }
            match &part.pattern.kind {
                thir::PatKind::Wild => {}
                thir::PatKind::Binding { var, subpattern: None, .. } => {
                    let mut pipe = self.chunk_pipe(base.clone(), item, size, mutable, self.tr.tcx);
                    self.pin(&mut pipe, None, span)?;
                    self.vars.insert(var.0, Var::Pipe(pipe));
                }
                _ => return no(span, "a pattern for the groups of `as_chunks`"),
            }
        }
        Ok(())
    }

    /// Any value of the type.
    pub fn zero(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        Ok(match t.kind() {
            ty::Bool => "false".into(),
            ty::Int(_) | ty::Uint(_) | ty::Char => self.tr.scalar(t, 0),
            ty::Ref(_, i, _) if i.is_str() => "\"\"".into(),
            ty::Adt(..) if self.tr.adt_is(t, "String") => "\"\"".into(),
            ty::Adt(..) if self.tr.adt_is(t, "Option") => ".None".into(),
            ty::Adt(..) if self.tr.adt_is(t, "Vec") => "[]".into(),
            ty::Tuple(ts) => format!("({})", ts.iter().map(|t| self.zero(t, span)).collect::<R<Vec<_>>>()?.join(", ")),
            ty::Adt(def, args)
                if def.is_struct() && def.did().is_local() && self.tr.dropped(t) == crate::host::Dropped::Never =>
            {
                let mut parts = Vec::new();
                for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
                    let of = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
                    parts.push((i, self.zero(of, span)?));
                }
                self.tr.construct(t, rustc_abi::FIRST_VARIANT, parts, span)?
            }
            _ => return no(span, format!("a variable of type `{t}` without a value")),
        })
    }

    /// Bind an irrefutable pattern to an expression.
    pub fn bind_expr(&mut self, pat: &thir::Pat<'tcx>, init: ExprId) -> R<()> {
        self.with_sources(|cx| {
            cx.bind_value(pat, init)?;
            cx.note_places(pat);
            Ok(())
        })
    }

    fn bind_value(&mut self, pat: &thir::Pat<'tcx>, init: ExprId) -> R<()> {
        if let (thir::PatKind::Leaf { subpatterns }, Some((slice, size))) = (&pat.kind, self.chunk_call(init)) {
            return self.bind_chunks(subpatterns, slice, size, self.span(init));
        }
        if let (thir::PatKind::Leaf { subpatterns }, Some((name, args))) = (&pat.kind, self.lookup_call(init))
            && name == "slice::split_at_mut"
        {
            let place = self.mut_place(args[0])?;
            let (base, low, high) = self.window(&place)?;
            let middle = self.val(args[1])?;
            let middle = self.temp("middle", "u64", &unsuffixed(&middle));
            self.push(format!("if {middle} > {high} - {low} {{ rs.panic<()>(\"mid > len\") }}"));
            for part in subpatterns {
                let half = match part.field.as_usize() {
                    0 => format!("{base}[{low}..{low} + {middle}]"),
                    _ => format!("{base}[{low} + {middle}..{high}]"),
                };
                self.bind(&part.pattern, &half, part.pattern.ty)?;
            }
            return Ok(());
        }
        if self.split_end_call(init) {
            let place = self.mut_place(init)?;
            return self.bind(pat, &place, self.et(init));
        }
        if self.bind_payload(pat, init)
            || self.bind_ways(pat, init)
            || self.bind_disjoint(pat, init)?
            || self.bind_perhaps(pat, init)?
            || self.bind_open_cell(pat, init)?
            || self.bind_lazy(pat, init, pat.span)?
            || self.bind_rows(pat, init)?
            || self.bind_caught(pat, init)?
            || self.bind_chosen_iter(pat, init)?
            || self.bind_carried(pat, init)?
        {
            return Ok(());
        }
        if self.bind_array_part(pat, init)? {
            return Ok(());
        }
        if self.bind_slot(pat, init)?
            || self.bind_choice(pat, init)?
            || self.bind_lent_tuple(pat, init)?
            || self.bind_pointer(pat, init)?
        {
            return Ok(());
        }
        let span = pat.span.source_callsite();
        let t = self.et(init);
        let inner = self.peel(init);
        if let (true, thir::PatKind::Binding { var, .. }, ExprKind::Adt(adt)) =
            (self.tr.adt_is(t, "AssertKind"), &pat.kind, &self.thir[inner].kind)
        {
            // Known here: it only chooses the message of a failed assertion.
            let name = adt.adt_def.variant(adt.variant_index).name.to_string();
            self.vars.insert(var.0, Var::Text(name));
            return Ok(());
        }
        if let (thir::PatKind::Leaf { subpatterns }, ExprKind::Tuple { fields }) =
            (&pat.kind, &self.thir.clone()[inner].kind)
        {
            // `let (a, b) = (x, y)`, and the operands of `assert_eq!`.
            let simple = |p: &thir::Pat<'tcx>| {
                matches!(p.kind, thir::PatKind::Binding { subpattern: None, .. } | thir::PatKind::Wild)
            };
            // What `_` leaves in the tuple is dropped with it.
            let held = self.drops && self.tr.dropped(t) != crate::host::Dropped::Never;
            if !held && subpatterns.len() == fields.len() && subpatterns.iter().all(|p| simple(&p.pattern)) {
                for sub in subpatterns {
                    self.bind_expr(&sub.pattern, fields[sub.field.as_usize()])?;
                }
                return Ok(());
            }
        }
        if let (thir::PatKind::Leaf { .. }, ExprKind::VarRef { id }) = (&pat.kind, &self.thir[inner].kind)
            && t.is_adt()
            && self.tr.holds_view(t)
            && let Some(Var::Text(name)) = self.vars.get(&id.0).cloned()
            && self.params.iter().any(|(given, _)| *given == name)
            && !self.fixed.contains(&name)
            && self.tr.dropped(t) == crate::host::Dropped::Never
        {
            // Of a parameter, Blood takes a view in one field for one of the others too.
            let shown = self.tr.ty(t, span)?;
            let own = self.temp(&name, &shown, &format!("move {name}"));
            self.same_places(&name, &own);
            return self.bind(pat, &own, t);
        }
        let binding = match &pat.kind {
            thir::PatKind::Binding { name, mode, var, subpattern: None, .. } => Some((*name, *mode, var.0)),
            _ => None,
        };
        if let Some((_, mode, var)) = binding {
            if mode.0 == rustc_ast::ByRef::No && mode.1.is_not() && self.reads_lent_field(init) {
                let place = self.place(init)?;
                self.vars.insert(var, Var::Text(place));
                return Ok(());
            }
            if mode.0 == rustc_ast::ByRef::No && mode.1.is_not() && self.bind_lent_array(var, init)? {
                return Ok(());
            }
            if let Some((slice, size)) = self.chunk_groups(init)
                && self.et(slice).ref_mutability() != Some(ty::Mutability::Mut)
            {
                let mut pipe = self.chunks(slice, size, span)?;
                self.pin(&mut pipe, None, span)?;
                self.vars.insert(var, Var::Pipe(pipe));
                return Ok(());
            }
            if self.tr.is_iterator(t) {
                let mut pipe = self.pipeline(init)?;
                self.keep_pipe(&mut pipe, self.is_mutable(var))?;
                self.vars.insert(var, Var::Pipe(pipe));
                return Ok(());
            }
            if self.tr.is_callable(t) {
                let clo = self.closure_of(init)?;
                self.vars.insert(var, Var::Closure(clo));
                return Ok(());
            }
        }
        if t.ref_mutability() == Some(ty::Mutability::Mut) || binding.is_some_and(|b| b.1.0 != rustc_ast::ByRef::No) {
            let (place, indexed) =
                self.with_indices(|cx| if t.is_ref() { cx.mut_place(init) } else { cx.place(init) })?;
            self.bind(pat, &place, t)?;
            if indexed {
                self.check_bound(pat, &place);
            }
            if matches!(pat.kind, thir::PatKind::Wild) {
                self.check_end(&place);
            }
            return Ok(());
        }
        // A borrowed temporary is owned by the variable that borrows it.
        if let ExprKind::Borrow { arg, .. } = &self.thir[inner].kind
            && let arg = *arg
            && let ty::Ref(_, referent, _) = t.kind()
            && !self.is_place(arg)
            && !(self.in_a_constant(arg) && referent.is_freeze(self.tr.tcx, self.tr.env()))
            && !self.is_overloaded_place(arg)
            && !self.tr.by_value(*referent)
            && let Some((name, mode, var)) = binding
        {
            let value = self.val(arg)?;
            let shown = self.et(arg);
            let shown = self.tr.ty(shown, span)?;
            let name = self.temp(name.as_str(), &shown, &value);
            if mode.1.is_not() {
                self.fixed.insert(name.clone());
            }
            let owned = self.et(arg);
            self.drop_later(&name, owned, span)?;
            self.vars.insert(var, Var::Text(name));
            return Ok(());
        }
        if let thir::PatKind::Wild = pat.kind {
            // This leaves a variable as it is, while `x;` moves out of it.
            // Rust still looks for the item of a list.
            let mut at = self.peel(init);
            let looks = loop {
                match self.thir[at].kind {
                    ExprKind::Index { .. } => break true,
                    ExprKind::Deref { arg } if matches!(self.thir[self.peel(arg)].kind, ExprKind::Call { .. }) => {
                        break true;
                    }
                    ExprKind::Field { lhs, .. } | ExprKind::Deref { arg: lhs } | ExprKind::Borrow { arg: lhs, .. } => {
                        at = self.peel(lhs);
                    }
                    _ => break false,
                }
            };
            if looks {
                let place = self.place(at)?;
                let of = self.et(at);
                if self.tr.is_copy(of) || of.is_str() || of.is_slice() {
                    let shown = self.tr.ty(of, span)?;
                    self.temp("looked", &shown, &place);
                } else {
                    let shown = self.tr.ty(of, span)?;
                    self.temp("looked", &format!("view {shown}"), &place);
                }
                return Ok(());
            }
            return if self.is_place(init) { Ok(()) } else { self.discard(init) };
        }
        if t.is_never() {
            return self.discard(init);
        }
        if self.drops
            && matches!(pat.kind, thir::PatKind::Leaf { .. })
            && self.is_place(inner)
            && !t.is_ref()
            && !self.takes_all(pat)
        {
            return self.take_parts(pat, init);
        }
        let value = self.val(init)?;
        if let Some((name, mode, var)) = binding
            && !value.starts_with('"')
            && self.gives_static_text(init)
            && let Some(value) = self.kept_text(&value, t)
        {
            if !t.is_ref() {
                return self.bind(pat, &value, t);
            }
            let name = self.temp(name.as_str(), "str", &format!("rs.own_text({value})"));
            if mode.1.is_not() {
                self.fixed.insert(name.clone());
            }
            self.vars.insert(var, Var::Text(name));
            return Ok(());
        }
        if let Some((name, mode, var)) = binding
            && mode.1.is_not()
            && self.outlasts_owner(var, init)
        {
            let shown = self.tr.ty(t.peel_refs().builtin_index().unwrap(), span)?;
            let name = self.temp(name.as_str(), &format!("Vec<{shown}>"), &format!("std.slice.to_vec({value})"));
            self.fixed.insert(name.clone());
            self.vars.insert(var, Var::Text(name));
            return Ok(());
        }
        self.bind(pat, &value, t)?;
        if let Some((.., var)) = binding
            && let Some(name) = self.var_text(var)
        {
            self.note_no_functions(init, &name, t, span)?;
        }
        Ok(())
    }

    /// Bind an irrefutable pattern to the value or place `text` of type `t`.
    pub fn bind(&mut self, pat: &thir::Pat<'tcx>, text: &str, t: Ty<'tcx>) -> R<()> {
        let span = pat.span.source_callsite();
        match &pat.kind {
            thir::PatKind::Leaf { subpatterns } if let Some((whole, first)) = crate::fallible::ends(text) => {
                let (base, low, high) = self.window(whole)?;
                for part in subpatterns {
                    let half = match (part.field.as_usize(), first) {
                        (0, true) => format!("{base}[{low}]"),
                        (0, false) => format!("{base}[{high} - 1]"),
                        // An `if let` makes these before it knows that there is an item.
                        (_, true) => format!("{base}[rs.min_u64({low} + 1, {high})..{high}]"),
                        (_, false) => format!("{base}[{low}..rs.max_u64({low} + 1, {high}) - 1]"),
                    };
                    self.bind(&part.pattern, &half, part.pattern.ty)?;
                }
                Ok(())
            }
            thir::PatKind::Wild => {
                if text == ".Ok(())" {
                    return Ok(());
                }
                if let Some(mut pipe) = self.iterators.get(text).cloned() {
                    return self.found_now(&mut pipe, pat.span);
                }
                if !is_literal(text) && !is_name(text) && text.contains('(') {
                    self.push(format!("let _ = {text}"));
                }
                Ok(())
            }
            thir::PatKind::Binding { var, subpattern: None, .. } if let Some(pipe) = self.iterators.get(text) => {
                self.vars.insert(var.0, Var::Pipe(pipe.clone()));
                Ok(())
            }
            thir::PatKind::Binding { var, subpattern: None, .. } if self.tr.is_callable(t) => {
                let clo = self.function_of(text, t, span)?;
                self.vars.insert(var.0, Var::Closure(clo));
                Ok(())
            }
            thir::PatKind::Binding { name, mode, var, subpattern: None, .. } => {
                let by_ref_mut = matches!(mode.0, rustc_ast::ByRef::Yes(_, ty::Mutability::Mut));
                if by_ref_mut || t.ref_mutability() == Some(ty::Mutability::Mut) {
                    let lent = t.builtin_deref(true).is_some_and(|t| t.is_ref());
                    let place = if lent && self.windows.contains_key(text) {
                        text.to_owned()
                    } else if !by_ref_mut
                        && mode.1.is_mut()
                        && t.peel_refs().is_slice()
                        && self.is_path(&split_slice(text).map_or(text.to_owned(), |s| s.0))
                    {
                        self.moving_window(text)?
                    } else if split_slice(text).is_some_and(|(base, ..)| self.is_path(&base)) {
                        // The bounds are checked here, whatever is used later.
                        let (base, low, high) = self.window(text)?;
                        format!("{base}[{low}..{high}]")
                    } else {
                        self.settled_place(text)?
                    };
                    self.vars.insert(var.0, Var::Text(place));
                    self.note_places(pat);
                    return Ok(());
                }
                let whole = format!("{text}[..]");
                // Blood ends a second view of a `mut` parameter with the first, but not that of a part.
                let lent = t.is_ref()
                    && t.peel_refs().is_slice()
                    && self.params.iter().any(|p| p.0 == text && p.1.ref_mutability() == Some(ty::Mutability::Mut));
                let text = if lent { &whole } else { text };
                let owns = self.lists_made_texts(var.0, t);
                let shown = if mode.0 != rustc_ast::ByRef::No && !self.tr.by_value(t) && !t.is_ref() {
                    let inner = self.tr.ty(t, span)?;
                    if inner.starts_with('[') && matches!(t.kind(), ty::Slice(_)) {
                        inner
                    } else {
                        format!("view {inner}")
                    }
                } else if t.is_ref() && t.peel_refs().is_str() && text.starts_with('"') && text.contains("${") {
                    // The text is made here, so the variable owns it.
                    "str".into()
                } else if owns {
                    "Vec<str>".into()
                } else {
                    self.tr.ty(t, span)?
                };
                if t.is_unit() && mode.0 == rustc_ast::ByRef::No {
                    if text != "()" {
                        self.push(text.to_owned());
                    }
                    self.vars.insert(var.0, Var::Text("()".into()));
                    return Ok(());
                }
                // A name for an array would be a copy, which no view of it outlives.
                let item = text.strip_suffix(']').and_then(|l| l.split_once('['));
                if t.is_ref()
                    && t.peel_refs().is_array()
                    && mode.0 == rustc_ast::ByRef::No
                    && mode.1.is_not()
                    && item.is_some_and(|(list, i)| self.fixed.contains(list) && self.items.contains(i))
                {
                    self.vars.insert(var.0, Var::Text(text.to_owned()));
                    return Ok(());
                }
                // Blood ties a view of a field of what an arm finds to the arm.
                let part = shown.starts_with("view ")
                    && mode.0 != rustc_ast::ByRef::No
                    && self.is_path(text)
                    && !text.contains('[')
                    && text.split_once('.').is_some_and(|(of, _)| self.items.contains(of))
                    // It also takes one that a function may keep for a view of the loop's variable.
                    && !(self.keeps_views && matches!(t.kind(), ty::Adt(..)) && shown.starts_with("view "));
                // `|&x|`: Blood makes no `Ok(x)` of a view.
                let copied = self.is_view(text) && matches!(t.kind(), ty::Tuple(_) | ty::Adt(..)) && self.tr.is_copy(t);
                let made = (part || self.items.contains(text) && !copied) && mode.1.is_not();
                let value = if copied { self.copy_of(text) } else { text.to_owned() };
                let name = if made { value } else { self.temp(name.as_str(), &shown, &value) };
                if owns && !made {
                    self.see_view(&crate::texts::own_texts(&name));
                }
                self.same_function(text, &name);
                if mode.1.is_not() {
                    self.fixed.insert(name.clone());
                }
                if mode.0 == rustc_ast::ByRef::No {
                    self.drop_later(&name, t, span)?;
                }
                self.vars.insert(var.0, Var::Text(name));
                self.note_places(pat);
                Ok(())
            }
            thir::PatKind::Binding { subpattern: Some(sub), .. } => {
                if !self.tr.is_copy(t) {
                    return no(span, "an `@` pattern for a value that is not `Copy`");
                }
                let thir::PatKind::Binding { name, .. } = &pat.kind else { unreachable!() };
                let shown = self.tr.ty(t, span)?;
                let whole = self.temp(name.as_str(), &shown, text);
                let mut alone = pat.clone();
                let thir::PatKind::Binding { subpattern, .. } = &mut alone.kind else { unreachable!() };
                *subpattern = None;
                self.bind(&alone, &whole, t)?;
                self.bind(sub, &whole, t)
            }
            thir::PatKind::Deref { subpattern, .. } => {
                let lent = t.is_ref();
                let t = t.builtin_deref(true).ok_or((span, "a box pattern".to_owned()))?;
                // What is lent isn't dropped here.
                let drops = self.drops;
                self.drops &= !lent;
                let done = self.bind(subpattern, text, t);
                self.drops = drops;
                done
            }
            thir::PatKind::Leaf { subpatterns } | thir::PatKind::Variant { subpatterns, .. } => {
                if let thir::PatKind::Variant { .. } = &pat.kind {
                    return no(span, "an enum pattern in a `let`");
                }
                let owned = self.drops && self.tr.dropped(t) != crate::host::Dropped::Never;
                if !owned
                    && let Some(parts) = split_tuple(text)
                    && matches!(t.kind(), ty::Tuple(ts) if ts.len() == parts.len())
                {
                    // The parts are at hand, so no tuple is made.
                    let ty::Tuple(ts) = t.kind() else { unreachable!() };
                    let mut subs: Vec<_> =
                        (0..ts.len()).map(|i| subpatterns.iter().find(|s| s.field.as_usize() == i)).collect();
                    for (i, part) in parts.iter().enumerate() {
                        match subs[i].take() {
                            Some(sub) => self.bind(&sub.pattern, part, ts[i])?,
                            None if is_literal(part) || self.is_path(part) => {}
                            None => self.push(format!("let _ = {part}")),
                        }
                    }
                    return Ok(());
                }
                let whole = text.strip_prefix("move ").unwrap_or(text);
                let base = if owned && !self.in_place {
                    self.temporary(text, t, span)?
                } else if is_name(whole) || self.is_path(whole) {
                    whole.to_owned()
                } else if lends_mut(pat) {
                    // A copy would be changed instead.
                    self.settled_place(whole)?
                } else {
                    let shown = self.tr.ty(t, span)?;
                    self.temp("whole", &shown, text)
                };
                self.sourced(&base, t);
                for sub in subpatterns {
                    if self.bind_lent_field(&sub.pattern, &base, t, sub.field.as_usize())? {
                        continue;
                    }
                    let (field, t) = self.field(t, sub.field.as_usize(), span)?;
                    let mut place = format!("{base}.{field}");
                    if owned && matches!(sub.pattern.kind, thir::PatKind::Wild) {
                        continue;
                    }
                    if owned && let Some(text) = self.moved_out(&place, t, None, span)? {
                        place = text;
                    } else if !self.tr.is_copy(t) && self.moves(&sub.pattern) {
                        place = format!("move {place}");
                    }
                    self.bind(&sub.pattern, &place, t)?;
                }
                Ok(())
            }
            thir::PatKind::Array { prefix, slice: None, suffix } if suffix.is_empty() => {
                let base = if self.is_path(text) {
                    text.to_owned()
                } else if lends_mut(pat) {
                    self.settled_place(text)?
                } else {
                    let shown = self.tr.ty(t, span)?;
                    self.temp("whole", &shown, text)
                };
                let Some(item) = t.builtin_index() else { return no(span, format!("an array pattern for `{t}`")) };
                if self.moves(pat) && self.tr.holds_view(item) && self.tr.adt_is(item, "Vec") && !self.drops {
                    // Blood takes no list of references out of a list either.
                    let shown = self.tr.ty(item, span)?;
                    let names: Vec<_> = prefix.iter().map(|_| self.temp("item", &shown, "[]")).collect();
                    let (at, x) = (self.temp("at", "u64", "0"), self.fresh("x"));
                    let arms: Vec<_> =
                        names.iter().enumerate().map(|(i, name)| format!("{i} => {{ {name} = move {x} }}")).collect();
                    self.push(format!(
                        "for {x} in move {base} {{\nmatch {at} {{\n{}\n_ => {{}}\n}}\n{at} += 1\n}}",
                        arms.join("\n")
                    ));
                    for (sub, name) in prefix.iter().zip(names) {
                        self.bind(sub, &format!("move {name}"), item)?;
                    }
                    return Ok(());
                }
                if self.moves(pat) && !self.tr.is_copy(item) {
                    // Blood takes nothing out of an array.
                    if self.drops && prefix.iter().any(|p| !matches!(p.kind, thir::PatKind::Binding { .. })) {
                        return no(span, "a pattern that leaves a part of an array");
                    }
                    let shown = self.tr.ty(item, span)?;
                    let list = self.temp("items", &format!("Vec<{shown}>"), "[]");
                    let x = self.fresh("x");
                    self.push(format!("for {x} in move {base} {{ {list}.push(move {x}) }}"));
                    for sub in prefix.iter().rev() {
                        let taken = self.temp("item", &shown, &format!("rs.taken({list}.try_pop())"));
                        self.bind(sub, &format!("move {taken}"), item)?;
                    }
                    return Ok(());
                }
                for (i, sub) in prefix.iter().enumerate() {
                    let part = if self.tr.adt_is(item, "String") && base.ends_with(']') && !self.moves(sub) {
                        // Blood ties a text of an array in a list to the array, but not one that a function gives.
                        format!("rs.text_at({base}[..], {i})")
                    } else {
                        format!("{base}[{i}]")
                    };
                    self.bind(sub, &part, item)?;
                }
                Ok(())
            }
            _ => no(span, "this pattern in a `let`"),
        }
    }

    /// Whether a pattern takes ownership of what it matches.
    pub fn moves(&self, pat: &thir::Pat<'tcx>) -> bool {
        let mut found = false;
        pat.walk(|p| {
            if let thir::PatKind::Binding { mode, ty, .. } = &p.kind {
                let t = self.mono(*ty);
                found |= mode.0 == rustc_ast::ByRef::No && !self.tr.is_copy(t) && !t.is_ref();
            }
            !matches!(p.kind, thir::PatKind::Deref { .. })
        });
        found
    }

    pub fn is_path(&self, text: &str) -> bool {
        !text.is_empty()
            && text.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '[' | ']'))
            && !text.starts_with(|c: char| c.is_ascii_digit() || c == '.' || c == '[')
    }

    /// A place whose indices no later statement can change.
    pub fn settled_place(&mut self, text: &str) -> R<String> {
        let mut out = String::new();
        let mut rest = text;
        while let Some(open) = rest.find('[') {
            out.push_str(&rest[..=open]);
            let mut depth = 1;
            let close = rest[open + 1..]
                .char_indices()
                .find(|(_, c)| {
                    depth += i32::from(*c == '[') - i32::from(*c == ']');
                    depth == 0
                })
                .map(|(i, _)| i + open + 1)
                .unwrap_or(rest.len());
            let index = &rest[open + 1..close];
            let indexes = rest[..open].ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | ']' | ')'));
            if !indexes && index.contains('(') {
                return no(rustc_span::DUMMY_SP, "a list with calls in it as a place");
            }
            if is_literal(index) || !indexes {
                out.push_str(index);
            } else {
                let parts =
                    split_slice(&format!("x[{index}]")).map_or_else(|| vec![index.to_owned()], |p| vec![p.1, p.2]);
                let parts: Vec<_> = parts
                    .into_iter()
                    .map(|p| {
                        if p.is_empty() || is_literal(&p) || self.fixed.contains(&p) {
                            return p;
                        }
                        let at = self.temp("at", "u64", &p);
                        self.fixed.insert(at.clone());
                        at
                    })
                    .collect();
                out.push_str(&parts.join(".."));
            }
            rest = &rest[close..];
        }
        out.push_str(rest);
        Ok(out)
    }

    pub fn field(&mut self, t: Ty<'tcx>, index: usize, span: Span) -> R<(String, Ty<'tcx>)> {
        match t.kind() {
            // A pattern looks through a reference, and its names are references.
            ty::Ref(_, inner, mutable) => {
                let (name, t) = self.field(*inner, index, span)?;
                Ok((name, Ty::new_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t, *mutable)))
            }
            ty::Tuple(ts) => Ok((index.to_string(), ts[index])),
            ty::Adt(def, args) if def.is_struct() => {
                let path = self.tr.path(def.did());
                if path == "std::cmp::Reverse" {
                    return Ok(("value".into(), args.type_at(0)));
                }
                if !def.did().is_local() && !path.starts_with("std::ops::Range") && path != "std::process::Output" {
                    return no(span, format!("a field of `{path}`"));
                }
                if self.tr.lent_fields(t).iter().any(|f| f.0 == index) {
                    return no(span, "a `&mut` field of a struct in this position");
                }
                let field = &def.non_enum_variant().fields[rustc_abi::FieldIdx::from_usize(index)];
                self.tr.kept_field(field, span)?;
                let t = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
                Ok((crate::tr::field_name(field), t))
            }
            _ => no(span, format!("a field of `{t}`")),
        }
    }

    // Control flow

    pub fn if_(&mut self, cond: ExprId, then: ExprId, other: Option<ExprId>, discard: bool) -> R<Option<String>> {
        let open = self.refills.len();
        let done = self.if_else(cond, then, other, discard)?;
        self.none_before_else(cond, other, open)?;
        self.check_else(open, None, other, self.span(cond))?;
        Ok(done)
    }

    /// Rust drops what it made for an `if let` before the `else`.
    fn none_before_else(&self, cond: ExprId, other: Option<ExprId>, open: usize) -> R<()> {
        let mut parts = Vec::new();
        self.conjuncts(cond, &mut parts);
        if other.is_some()
            && parts.iter().any(|&p| matches!(self.thir[self.peel(p)].kind, ExprKind::Let { .. }))
            && self.refills.iter().skip(open).any(|r| crate::host::is_drop(&r.1))
        {
            return no(self.span(cond), "a temporary value that must be dropped before an `else`");
        }
        Ok(())
    }

    fn if_else(&mut self, cond: ExprId, then: ExprId, other: Option<ExprId>, discard: bool) -> R<Option<String>> {
        let cond = other.and_then(|other| self.without_pool(cond, then, other)).unwrap_or(cond);
        if let ExprKind::Let { expr, pat } = &self.thir.clone()[self.peel(cond)].kind
            && self.is_entry(*expr)
        {
            let arms = [(Some(&**pat), None, Some(then)), (None, None, other)];
            let text = self.match_entry(*expr, &arms, discard, self.span(cond))?;
            if discard {
                self.push(text);
                return Ok(None);
            }
            return Ok(Some(text));
        }
        if other.is_none() && self.only_shrinks(cond, then) {
            return Ok((!discard).then(|| "()".into()));
        }
        if let ExprKind::Let { expr, pat } = &self.thir.clone()[self.peel(cond)].kind
            && self.tr.holds_pipe(self.et(*expr))
        {
            let whole = self.et(then);
            let arms = [(Some(&**pat), Some(then)), (None, other)];
            return self.choose_carried(*expr, &arms, whole, discard, self.span(cond));
        }
        if let Some(done) = self.if_let(cond, then, other, discard)? {
            return Ok(done);
        }
        let (vars, open) = (self.vars.clone(), self.refills.len());
        let (lines, text) = if self.takes_out(cond) { (Vec::new(), None) } else { self.buffer(|cx| cx.cond(cond))? };
        let text = match text {
            Some(text) => {
                self.out.extend(lines);
                text
            }
            // The condition needs statements between its parts.
            None => {
                self.vars = vars;
                self.refills.truncate(open);
                return self.stepped_if(cond, then, other, discard);
            }
        };
        let mut yes = self.copies(self.span(cond))?;
        yes.extend(self.body(then, discard)?);
        self.vars = vars;
        let found_in = self.found_in.clone();
        if matches!(&self.thir[self.peel(cond)].kind, ExprKind::Let { expr, .. } if self.looks_in_tree(*expr)) {
            // Nothing is out of the tree here.
            for (_, back) in &self.refills[open..] {
                self.found_in.insert(back.clone(), Vec::new());
            }
        }
        let mut no_ = match other {
            Some(e) => self.body(e, discard)?,
            None => self.absent_end(then)?,
        };
        self.found_in = found_in;
        if let (Some(other), false) = (other, discard) {
            self.say_slice(&mut yes, then);
            self.say_slice(&mut no_, other);
            // Blood lets no view of a checked text out of a branch in a closure.
            let inside = self.in_closure && (self.et(then).is_adt() || matches!(self.et(then).kind(), ty::Tuple(_)));
            if inside || self.tr.refers(self.et(then)) || self.tr.refers(self.et(other)) {
                // The text that a branch checked lasts as long as the views of it.
                for lines in [&mut yes, &mut no_] {
                    let value = lines.last().filter(|_| inside).cloned().unwrap_or_default();
                    self.checked_before(lines, &value);
                }
            }
        }
        Ok(self.finish_if(text, yes, no_, discard))
    }

    fn finish_if(&mut self, cond: String, yes: Vec<String>, no: Vec<String>, discard: bool) -> Option<String> {
        let mut text = format!("if {cond} {}", braces(&yes));
        if !no.is_empty() {
            if no.len() == 1 && no[0].starts_with("if ") && !no[0].contains("\nif ") {
                text.push_str(&format!(" else {}", no[0]));
            } else {
                text.push_str(&format!(" else {}", braces(&no)));
            }
        }
        if discard {
            self.push(text);
            None
        } else {
            Some(text)
        }
    }

    /// `if a && b` where evaluating `b` takes statements.
    fn stepped_if(&mut self, cond: ExprId, then: ExprId, other: Option<ExprId>, discard: bool) -> R<Option<String>> {
        let t = self.et(then);
        let t = if t.is_never() { other.map_or(t, |o| self.et(o)) } else { t };
        let value = !discard && !t.is_unit() && !t.is_never();
        let shown = if value { Some(self.tr.ty(t, self.span(cond))?) } else { None };
        let mut parts = Vec::new();
        self.conjuncts(cond, &mut parts);
        let open = self.refills.len();
        let done = self.one_turn(shown.as_deref(), t, |cx| {
            cx.steps(&parts, then, value)?;
            cx.none_before_else(cond, other, open)?;
            let lines = match other {
                Some(e) => cx.body(e, !value)?,
                None => Vec::new(),
            };
            cx.finish_turn(lines, value);
            Ok(())
        });
        // What the turn made ended with it.
        self.refills.truncate(open);
        done
    }

    pub fn finish_turn(&mut self, mut lines: Vec<String>, value: bool) {
        let ends = |l: &String| {
            let last = l.lines().last().unwrap_or("");
            last.starts_with("return") || last.starts_with("break") || last.starts_with("continue")
        };
        let last = match lines.last().is_some_and(ends) {
            true => None,
            false if value => lines.pop(),
            false => Some(String::new()),
        };
        self.out.extend(lines);
        let Some(last) = last else { return };
        let (kept, shown) = match self.loops.last() {
            Some(Loop { kept: Some((kept, shown)), .. }) => (Some(kept.clone()), Some(shown.clone())),
            l => (None, l.and_then(|l| l.valued.clone())),
        };
        // What was taken out of its place goes back before the turn ends.
        let done = self.refill_to(self.loops.len(), value.then_some(last), shown, |v| match (v, kept) {
            (None, _) => "break".into(),
            (Some(v), None) => format!("break {v}"),
            (Some(v), Some(kept)) => format!("{kept} = .Some({v})\nbreak"),
        });
        done.unwrap();
    }

    pub fn steps(&mut self, parts: &[ExprId], then: ExprId, value: bool) -> R<()> {
        let Some((first, rest)) = parts.split_first() else {
            let lines = self.body(then, !value)?;
            self.finish_turn(lines, value);
            return Ok(());
        };
        if self.takes_out(*first) {
            let ExprKind::Let { expr, pat } = &self.thir.clone()[self.peel(*first)].kind else {
                return no(self.span(*first), "this condition");
            };
            if self.nested_lookup(pat, *expr) {
                let text = self.take_nested(pat, *expr, |cx| Ok(cx.buffer(|cx| cx.steps(rest, then, value))?.0))?;
                self.push(text);
                return Ok(());
            }
            // Leaving the turn has a value only on the way through the last part.
            let text = self.take_let(
                pat,
                *expr,
                (false, self.is_left(*expr, &[self.span(then)])),
                |cx| Ok(cx.buffer(|cx| cx.with_given(|cx| cx.steps(rest, then, value)))?.0),
                |_| Ok(Vec::new()),
            )?;
            self.push(text);
            return Ok(());
        }
        let text = match self.cond(*first)? {
            Some(text) => text,
            None => self.val(*first)?,
        };
        let starts = self.copies(self.span(*first))?;
        // What the other parts take out goes back in their block.
        let (mut lines, ()) = self.buffer(|cx| {
            let (open, held) = (cx.refills.len(), cx.held.len());
            cx.steps(rest, then, value)?;
            cx.close(open, held, None).map(|_| ())
        })?;
        lines.splice(0..0, starts);
        self.push(format!("if {text} {}", braces(&lines)));
        Ok(())
    }

    /// Statements that end with the drops of what the pattern before them took.
    fn with_given(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let (open, held) = (self.refills.len(), self.held.len());
        for (name, t) in std::mem::take(&mut self.given) {
            self.drop_later(&name, t, self.at)?;
        }
        f(self)?;
        self.close(open, held, None).map(|_| ())
    }

    pub fn conjuncts(&self, e: ExprId, parts: &mut Vec<ExprId>) {
        match &self.thir[self.peel(e)].kind {
            ExprKind::LogicalOp { op: LogicalOp::And, lhs, rhs } => {
                self.conjuncts(*lhs, parts);
                self.conjuncts(*rhs, parts);
            }
            _ => parts.push(e),
        }
    }

    /// The text of a condition, or `None` if a part after the first needs statements.
    pub fn cond(&mut self, e: ExprId) -> R<Option<String>> {
        let e = self.without_address(e);
        let (before, held) = (self.out.len(), self.held.len());
        let (vars, refills) = (self.vars.clone(), self.refills.clone());
        let copies = self.pending_copies.len();
        let text = self.cond_(e)?;
        if text.is_none() {
            // The parts are evaluated in another way.
            self.out.truncate(before);
            self.held.truncate(held);
            self.pending_copies.truncate(copies);
            (self.vars, self.refills) = (vars, refills);
        }
        Ok(text)
    }

    fn cond_(&mut self, e: ExprId) -> R<Option<String>> {
        let inner = self.peel(e);
        match &self.thir.clone()[inner].kind {
            ExprKind::LogicalOp { op, lhs, rhs } => {
                let Some(left) = self.cond(*lhs)? else { return Ok(None) };
                let (lines, right) = self.buffer(|cx| cx.cond(*rhs))?;
                let Some(right) = right else { return Ok(None) };
                if !lines.is_empty() {
                    return Ok(None);
                }
                let (sign, wrap): (_, fn(&str) -> bool) = match op {
                    LogicalOp::And => ("&&", |t| t.contains("||")),
                    LogicalOp::Or => ("||", |t| t.contains("&&")),
                };
                let side = |t: String| if wrap(&t) && atom(&t) != t { format!("({t})") } else { t };
                Ok(Some(format!("{} {sign} {}", side(left), side(right))))
            }
            ExprKind::Let { expr, pat } => self.test(pat, *expr).map(Some),
            _ => {
                let text = self.settled(e)?;
                // Braces would end the condition.
                Ok(Some(if text.contains('{') && atom(&text) == text && !text.starts_with('(') {
                    format!("({text})")
                } else {
                    text
                }))
            }
        }
    }

    /// The value of a condition, after which what was made for it is dropped.
    fn settled(&mut self, e: ExprId) -> R<String> {
        let (open, held) = (self.refills.len(), self.held.len());
        let text = self.val(e)?;
        let guard = |r: &(usize, String)| crate::locks::guard_in(&r.1).is_some();
        if self.refills.len() == open
            || !self.drops && !self.borrows_cells(open) && !self.refills[open..].iter().any(guard)
        {
            return Ok(text);
        }
        Ok(self.close(open, held, Some((text, e)))?.unwrap())
    }

    fn loop_(&mut self, e: ExprId, body: ExprId, discard: bool) -> R<Option<String>> {
        let span = self.span(e);
        let ExprKind::Loop { .. } = self.thir[e].kind else { return no(span, "loop") };
        let t = self.et(e);
        let value = !discard && !t.is_unit() && !t.is_never();
        let shown = if value { Some(self.tr.ty(t, span)?) } else { None };
        let scope = self.loop_scope(body, e);
        let targets =
            (scope.iter().map(|s| Target::Scope(*s)).collect::<Vec<_>>(), scope.first().map(|s| Target::Scope(*s)));
        // `while c { .. }` arrives as `loop { if c { .. } else { break } }`.
        let inner = self.peel(body);
        if let ExprKind::If { cond, then, else_opt: Some(other), .. } = self.thir.clone()[inner].kind.clone()
            && !value
            && self.is_plain_break(other)
        {
            let (vars, pending, open) = (self.vars.clone(), self.pending_copies.len(), self.refills.len());
            let (lines, text) = self.buffer(|cx| if cx.takes_out(cond) { Ok(None) } else { cx.cond(cond) })?;
            if let (true, Some(text)) = (lines.is_empty(), text) {
                let head = match self.emptied(&text, cond, span) {
                    Some((list, name)) => {
                        self.push(format!("{list}.reverse()"));
                        format!("for {name} in {list}")
                    }
                    None => format!("while {text}"),
                };
                let text = self.enclosed(&head, targets.0, targets.1, None, |cx| {
                    let mut lines = cx.copies(span)?;
                    lines.extend(cx.body(then, true)?);
                    cx.out.extend(lines);
                    Ok(())
                })?;
                self.vars = vars;
                self.push(text);
                return Ok(None);
            }
            self.vars = vars;
            self.pending_copies.truncate(pending);
            self.refills.truncate(open);
        }
        let text = self.enclosed("loop", targets.0, targets.1, shown.as_deref(), |cx| {
            let lines = cx.body(body, true)?;
            cx.out.extend(lines);
            Ok(())
        })?;
        if value {
            if self.left_through {
                return no(span, "a jump through a loop with a value");
            }
            return Ok(Some(text));
        }
        self.push(text);
        Ok(None)
    }

    /// The scopes that `break` and `continue` name for this loop.
    fn loop_scope(&self, body: ExprId, e: ExprId) -> Vec<Scope> {
        let mut found = Vec::new();
        let _ = body;
        // THIR labels a loop with the scope that encloses the loop expression.
        for (_, expr) in self.thir.exprs.iter_enumerated() {
            if let ExprKind::Scope { region_scope, value, .. } = &expr.kind {
                let mut at = *value;
                loop {
                    if at == e {
                        found.push(*region_scope);
                        break;
                    }
                    match &self.thir[at].kind {
                        ExprKind::Scope { value, .. } => at = *value,
                        // A loop that only returns.
                        ExprKind::NeverToAny { source } => at = *source,
                        _ => break,
                    }
                }
            }
        }
        found
    }

    fn is_plain_break(&self, e: ExprId) -> bool {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::Break { value: None, .. } => true,
            ExprKind::NeverToAny { source } => self.is_plain_break(*source),
            ExprKind::Block { block } => {
                let block = &self.thir[*block];
                match (block.stmts.len(), block.expr) {
                    (0, Some(e)) => self.is_plain_break(e),
                    (1, None) => match &self.thir[block.stmts[0]].kind {
                        thir::StmtKind::Expr { expr, .. } => self.is_plain_break(*expr),
                        _ => false,
                    },
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub fn depth(&self) -> usize {
        self.loops.len()
    }

    pub fn made(&mut self) -> Target {
        self.made += 1;
        Target::Made(self.made)
    }

    /// Put a lent value back at the end of the block and at every exit before it.
    pub fn keep_lent(&mut self, line: String) {
        self.refills.push((self.loops.len(), line));
        self.keep_group(self.refills.len() - 1);
    }

    pub fn names(&self) -> HashSet<String> {
        self.used.clone()
    }

    pub fn with_refill<T>(&mut self, refill: String, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.refills.push((self.loops.len(), refill));
        let done = f(self);
        self.refills.pop();
        done
    }

    /// The first scope that names an expression, for loops made from `for`.
    pub fn scopes_of(&self, e: ExprId) -> Vec<Target> {
        self.loop_scope(e, e).into_iter().map(Target::Scope).collect()
    }

    // Values

    /// The texts of several operands, whatever uses them how often and in what order.
    pub fn operands(&mut self, es: &[ExprId], f: impl Fn(&mut Self, usize, ExprId) -> R<String>) -> R<Vec<String>> {
        let mut texts = self.operands_in_order(es, f)?;
        let plain = |cx: &Self, j: usize, text: &str| {
            is_literal(text)
                || text.is_empty()
                || !cx.acts_in(es[j], text) && (cx.et(es[j]).is_ref() || text.starts_with("mut "))
        };
        let others = |i: usize| (0..texts.len()).any(|j| j != i && !plain(self, j, &texts[j]));
        if (0..texts.len()).any(|i| self.acts_in(es[i], &texts[i]) && others(i)) {
            for (j, text) in texts.iter_mut().enumerate() {
                if !plain(self, j, text) {
                    self.settle_operand(es[j], text)?;
                }
            }
        }
        Ok(texts)
    }

    /// Evaluate an operand here, of which later code may change something.
    pub fn settle_operand(&mut self, e: ExprId, text: &mut String) -> R<()> {
        let t = self.et(e);
        if self.is_path(text)
            && !is_literal(text)
            && let Some(of) = self.lent_copy(e)
        {
            let shown = self.tr.ty(of, self.span(e))?;
            *text = self.temp("first", &shown, text);
            return Ok(());
        }
        if self.drops && self.tr.dropped(t) != crate::host::Dropped::Never {
            // `keep_operand` saw to it.
            return Ok(());
        }
        let fixed =
            is_literal(text) || text.starts_with("mut ") || text.starts_with("move ") || self.items.contains(text);
        let borrowed = t.is_ref() && !matches!(t.kind(), ty::Ref(_, i, _) if self.tr.by_value(*i));
        let mutable = t.ref_mutability() == Some(ty::Mutability::Mut);
        if (mutable || borrowed) && text.contains('[') {
            *text = self.settled_place(text)?;
            return Ok(());
        }
        if fixed
            || mutable
            || borrowed && self.is_path(text)
            || self.tr.is_callable(t)
            || self.tr.perhaps(t).is_some()
            || self.tr.apart(t).is_some()
        {
            return Ok(());
        }
        // What is made for a comparison is lent to it from here.
        let lent = self.borrowed_arg(e);
        let made = t.is_ref() && text.starts_with("match ") && !self.is_place(lent);
        let t = if made { self.et(lent) } else { t };
        let shown = self.tr.ty(t, self.span(e))?;
        let name = self.temp("first", &shown, text);
        self.same_function(text, &name);
        *text = if self.tr.is_copy(t) { name } else { format!("move {name}") };
        Ok(())
    }

    /// The type of a copy that is lent, such as `&{ n += 1; n }`, whose text can be the variable's.
    pub fn lent_copy(&self, e: ExprId) -> Option<Ty<'tcx>> {
        let ExprKind::Borrow { arg, .. } = self.thir[self.peel(e)].kind else { return None };
        let of = self.et(arg);
        let of = Some(of).filter(|&of| !self.is_place(arg) && !of.is_ref() && self.tr.is_copy(of));
        of.filter(|_| {
            matches!(
                self.thir[self.peel(arg)].kind,
                ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. }
            )
        })
    }

    /// The texts of several operands, each to be used once and in this order.
    pub fn operands_in_order(
        &mut self,
        es: &[ExprId],
        f: impl Fn(&mut Self, usize, ExprId) -> R<String>,
    ) -> R<Vec<String>> {
        let mut texts: Vec<String> = Vec::new();
        let mut kept = false;
        let mut leaving = Vec::new();
        for (i, &e) in es.iter().enumerate() {
            let part = self.made + 1;
            let refills = self.refills.clone();
            self.straight.insert(part);
            let done = self.buffer(|cx| {
                let text = f(cx, i, e)?;
                cx.of_any_length(e, text)
            });
            if done.is_err() {
                self.refills = refills;
            }
            let (lines, text) = done?;
            self.always_run(part);
            if !lines.is_empty() {
                for (j, earlier) in texts.iter_mut().enumerate() {
                    self.settle_operand(es[j], earlier)?;
                }
            }
            self.out.extend(lines);
            texts.push(text);
            if self.drops {
                self.keep_operand(es, i, &mut kept, &mut texts, &mut leaving)?;
            }
        }
        for (name, t) in leaving {
            self.moved_for_good(&name, t, None, self.at)?;
        }
        Ok(texts)
    }

    /// An owned value; a place is copied or moved from.
    pub fn val(&mut self, e: ExprId) -> R<String> {
        if self.begins_exit(e) {
            return self.in_exit(e, |cx| cx.val(e));
        }
        if let Some(from) = self.frees_place(e) {
            return self.with_split(e, from, |cx| cx.val(e));
        }
        let span = self.span(e);
        self.at = span;
        if let Some(number) = self.chosen(e)? {
            return Ok(number);
        }
        if let Some(name) = self.known_subject(e) {
            return Ok(name);
        }
        if self.makes_message(e) {
            let text = self.format_text(e)?;
            return Ok(if text.contains("${") { self.temp("message", "str", &text) } else { text });
        }
        let thir = self.thir.clone();
        let t = self.et(e);
        if !self.tr.iters_unread && self.tr.kept_iter(t) && self.peel(e) == e {
            return self.slice_iter_value(e, span);
        }
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.val(*value),
            ExprKind::PlaceTypeAscription { source, .. }
            | ExprKind::ValueTypeAscription { source, .. }
            | ExprKind::ValueExpr { source }
            | ExprKind::Reborrow { source, .. } => self.val(*source),
            ExprKind::ByUse { expr, .. } => self.val(*expr),
            ExprKind::NeverToAny { source } => {
                let shown = self.never_type(t, span)?;
                let saved = std::mem::replace(&mut self.never, shown.clone());
                let done = self.discard(*source);
                self.never = saved;
                done?;
                // Not reached. It only gives the expression its type.
                Ok(if shown == "()" { shown } else { format!("rs.unreachable<{shown}>()") })
            }
            ExprKind::VarRef { .. }
            | ExprKind::UpvarRef { .. }
            | ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::Deref { .. } => {
                if let Some(text) = self.known_pointer(e)? {
                    return Ok(text);
                }
                let text = self.place(e)?;
                if self.tr.is_copy(t)
                    && let ExprKind::Deref { arg } = thir[e].kind
                    && self.tr.adt_is(self.et(arg), "Box")
                    && let Some(boxed) = text.strip_suffix(".view()")
                {
                    return Ok(format!("{boxed}.get()"));
                }
                if !self.tr.is_copy(t)
                    && let ExprKind::Deref { arg } = thir[e].kind
                    && self.et(arg).boxed_ty().is_some_and(|of| !self.tr.is_object(of))
                    && let Some(boxed) = text.strip_suffix(".view()")
                    && (self.is_path(boxed) || matches!(thir[self.peel(arg)].kind, ExprKind::Call { .. }))
                {
                    let boxed = match self.is_path(boxed) {
                        true => boxed.to_owned(),
                        false => {
                            let shown = self.tr.ty(self.et(arg), span)?;
                            self.temp("boxed", &shown, boxed)
                        }
                    };
                    return Ok(format!("std.Box.take(mut {boxed})"));
                }
                if let Some(text) = self.moved_out(&text, t, Some(e), span)? {
                    return Ok(text);
                }
                if let Some(text) = self.taken_from_box(e, &text) {
                    return Ok(text);
                }
                if let ty::Array(_, n) = t.kind()
                    && text.starts_with("match ")
                    && text.contains("rs.panic<view [")
                {
                    // Blood copies no array out of a view of it.
                    let n = n.try_to_target_usize(self.tr.tcx).filter(|&n| n <= 64);
                    let n = n.ok_or((span, "copying an array of more than 64 items".to_owned()))?;
                    let shown = self.tr.ty(t, span)?;
                    let list = self.temp("list", &format!("view {shown}"), &text);
                    return Ok(format!("[{}]", (0..n).map(|i| format!("{list}[{i}]")).collect::<Vec<_>>().join(", ")));
                }
                if let ExprKind::Deref { arg } = thir[e].kind
                    && self.tr.is_copy(t)
                    && !t.is_ref()
                    && text.starts_with("match ")
                    && let lent = self.tr.ty(self.et(arg), span)?
                    && lent.starts_with("view ")
                {
                    let found = self.temp("found", &lent, &text);
                    return Ok(self.copy_of(&found));
                }
                let owned = !self.tr.is_copy(t) && !t.is_ref();
                if owned && let Some(made) = self.made_again(&text, t, span)? {
                    return Ok(made);
                }
                if !owned && !t.is_ref() && self.tr.owns_text(t) {
                    let lent = matches!(thir[e].kind, ExprKind::Deref { .. }) && text.contains('(');
                    return Ok(if lent { format!("{}.to_owned()", atom(&text)) } else { self.copy_of(&text) });
                }
                // What `?` and the like find is a view of a struct that is not small.
                if !owned
                    && matches!(thir[e].kind, ExprKind::Deref { arg } if self.et(arg).is_ref())
                    && t.is_adt()
                    && !self.tr.by_value(t)
                    && !self.tr.refers(t)
                    && (text.ends_with('?') || text.starts_with("match "))
                {
                    return Ok(format!("{}.to_owned()", atom(&text)));
                }
                Ok(if owned && self.is_path(&text) { format!("move {text}") } else { text })
            }
            ExprKind::Borrow { arg, borrow_kind } => {
                if matches!(borrow_kind, BorrowKind::Mut { .. }) {
                    return self.mut_place(e);
                }
                if self.all_of_no_bytes(*arg) {
                    return Ok(self.no_bytes());
                }
                let text = self.view(*arg)?;
                if let ty::Array(item, n) = self.et(*arg).kind()
                    && n.try_to_target_usize(self.tr.tcx) == Some(0)
                {
                    // `[]` takes its type from its place, which may not have one.
                    let shown = self.tr.ty(*item, span)?;
                    let key = format!("[] of {shown}");
                    if let Some(name) = self.tables.get(&key) {
                        return Ok(name.clone());
                    }
                    // It is lent for as long as anything can keep it.
                    let name = self.fresh("none");
                    self.tops.push(format!("let {name}: [{shown}; 0] = []"));
                    self.tables.insert(key, name.clone());
                    return Ok(name);
                }
                let of = self.et(*arg);
                if text.starts_with('[') && self.tr.adt_is(of, "Vec") {
                    // Only a variable makes a list of an array.
                    let shown = self.tr.ty(of, span)?;
                    return Ok(self.temp("list", &shown, &text));
                }
                // A borrowed value stays where it is.
                Ok(text.strip_prefix("move ").map(str::to_owned).unwrap_or(text))
            }
            ExprKind::Block { block } => {
                let b = &thir[*block];
                if b.targeted_by_break {
                    let region = b.region_scope;
                    let value = if t.is_unit() || t.is_never() { None } else { Some(self.tr.ty(t, span)?) };
                    return self.captured(vec![Target::Scope(region)], value, |cx| cx.block(*block, false));
                }
                match self.block(*block, false)? {
                    Some(text) => Ok(text),
                    None => Ok("()".into()),
                }
            }
            ExprKind::If { cond, then, else_opt, .. } => {
                if t.is_unit() {
                    self.if_(*cond, *then, *else_opt, true)?;
                    return Ok("()".into());
                }
                Ok(self.if_(*cond, *then, *else_opt, false)?.unwrap_or_else(|| "()".into()))
            }
            ExprKind::Match { .. } => {
                if t.is_unit() {
                    let text = self.match_(e, true)?;
                    if !text.is_empty() {
                        self.push(text);
                    }
                    return Ok("()".into());
                }
                self.match_(e, false)
            }
            ExprKind::Loop { body } => {
                if t.is_unit() || t.is_never() {
                    self.loop_(e, *body, true)?;
                    return Ok("()".into());
                }
                Ok(self.loop_(e, *body, false)?.unwrap())
            }
            ExprKind::Assign { .. }
            | ExprKind::AssignOp { .. }
            | ExprKind::Break { .. }
            | ExprKind::Continue { .. }
            | ExprKind::Return { .. } => {
                self.discard(e)?;
                Ok("()".into())
            }
            ExprKind::LogicalOp { op, lhs, rhs } => {
                let vars = self.vars.clone();
                let (lines, text) = self.buffer(|cx| cx.cond(e))?;
                if let Some(text) = text {
                    self.out.extend(lines);
                    return Ok(text);
                }
                self.vars = vars;
                let name = self.fresh("holds");
                let left = self.settled(*lhs)?;
                self.push(format!("let {name}: bool = {left}"));
                let (mut lines, right) = self.buffer(|cx| cx.settled(*rhs))?;
                lines.push(format!("{name} = {right}"));
                let test = if matches!(op, LogicalOp::And) { name.clone() } else { format!("!{name}") };
                self.push(format!("if {test} {}", braces(&lines)));
                Ok(name)
            }
            ExprKind::Let { expr, pat } => self.test(pat, *expr),
            ExprKind::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::Sub)
                    && let Some(text) = self.distance(*lhs, *rhs)?
                {
                    return Ok(text);
                }
                let (l, r) = (self.et(*lhs), self.et(*rhs));
                if l.is_raw_ptr()
                    && let Some(text) = self.compared_places(*op, *lhs, *rhs)?
                {
                    return Ok(text);
                }
                let texts = self.operands(&[*lhs, *rhs], |cx, _, e| cx.val(e))?;
                self.binary(*op, l, r, &texts[0], &texts[1], span)
            }
            ExprKind::Unary { op, arg } => {
                let text = self.val(*arg)?;
                match op {
                    UnOp::Not if t.peel_refs().is_bool() => Ok(format!("!{}", atom(&text))),
                    UnOp::Not if self.is_wide(t) => Ok(format!("{}.not({text})", wide(t))),
                    UnOp::Neg if self.is_wide(t) => Ok(format!("rs.I128.neg({text})")),
                    UnOp::Not => Ok(format!("~{}", atom(&text))),
                    UnOp::Neg => Ok(negated(&text)),
                    _ => no(span, "this unary operator"),
                }
            }
            ExprKind::Cast { source } => {
                let from = self.et(*source);
                let text = self.val(*source)?;
                self.cast(from, t, &text, span)
            }
            ExprKind::PointerCoercion { source, cast, .. } => {
                use rustc_middle::ty::adjustment::PointerCoercion::*;
                match cast {
                    Unsize
                        if t.is_ref()
                            && self.tr.is_any(t.peel_refs())
                            && self.tr.is_any(self.et(*source).peel_refs()) =>
                    {
                        self.val(*source)
                    }
                    Unsize if t.boxed_ty().is_some_and(|of| self.tr.is_any(of)) => self.any_box(*source, span),
                    Unsize if self.tr.is_keeper(t) => self.keeper(*source, span),
                    Unsize if self.tr.is_shared_bytes(t) => self.bytes_object(*source, span),
                    Unsize if !matches!(t.builtin_deref(true).map(|t| *t.kind()), Some(ty::Dynamic(..))) => {
                        if self.tr.adt_is(t, "Box") {
                            return no(span, "a boxed slice");
                        }
                        // A literal lives for ever, so a function may also give it back.
                        if self.is_no_bytes(*source) {
                            return Ok(self.no_bytes());
                        }
                        let text = self.val(*source)?;
                        if is_name(&text) && self.is_view(&text) && self.et(*source).peel_refs().is_array() {
                            return Ok(format!("{text}[..]"));
                        }
                        self.part_in_guard(text, t, span)
                    }
                    Unsize if let Some(text) = self.as_dyn_write(*source, t, span)? => Ok(text),
                    // To `dyn Error` without `Send` and `Sync`.
                    Unsize if self.tr.is_dyn_error(self.et(*source).peel_refs()) => self.val(*source),
                    Unsize if t.ref_mutability().is_some_and(|m| m.is_not()) && self.tr.is_dyn_error(t.peel_refs()) => {
                        self.error_ref(*source, span)
                    }
                    Unsize if self.tr.is_object(t.peel_refs()) => self.object(*source, t, span),
                    ReifyFnPointer(_) | ClosureFnPointer(_) => self.fn_pointer(*source, t, span),
                    Unsize if self.tr.is_stored_function(t) => no(span, "storing a function"),
                    _ => no(span, "this pointer coercion"),
                }
            }
            ExprKind::Literal { lit, neg } => self.literal(&lit.node, *neg, t, span),
            ExprKind::NonHirLiteral { lit, .. } => Ok(self.tr.scalar(t, lit.to_bits_unchecked())),
            ExprKind::ConstParam { param, .. } => {
                let c = self.mono(ty::Const::new_param(self.tr.tcx, *param));
                match c.try_to_leaf() {
                    Some(v) => Ok(self.tr.scalar(t, v.to_bits_unchecked())),
                    None => no(span, "a const parameter"),
                }
            }
            ExprKind::ConstBlock { did, args } => {
                if t.is_unit() {
                    // Rust ran it when it compiled this instance.
                    return Ok("()".into());
                }
                let args = self.mono(*args);
                if self.tr.adt_is(t, "Cell")
                    && let Some(did) = did.as_local()
                {
                    // Rust makes a new one of it at each use.
                    let (thir, body) = thir_of(self.tr, did)?;
                    return self.inside(thir, args, HashMap::new(), |cx| cx.val(body));
                }
                match self.tr.constant(*did, args, t, span)? {
                    Some(text) => Ok(text),
                    None => no(span, "a const block of this type"),
                }
            }
            ExprKind::NamedConst { def_id, args, .. } => {
                let args = self.mono(*args);
                if let Some(text) = self.std_const(*def_id, args, t) {
                    return Ok(text);
                }
                match self.tr.constant(*def_id, args, t, span)? {
                    Some(text) => {
                        let text = self.table(text, t, span)?;
                        let copied = !t.is_ref() && self.tr.owns_text(t) && self.is_path(&text);
                        Ok(if copied { self.copy_of(&text) } else { text })
                    }
                    None if def_id.is_local() => self.expand_const(*def_id, args),
                    None => no(span, format!("the constant `{}`", self.tr.path(*def_id))),
                }
            }
            ExprKind::StaticRef { def_id, .. } => {
                let Some(body) = def_id.as_local() else { return no(span, "a foreign static") };
                if self.tr.tcx.is_mutable_static(*def_id) {
                    return no(span, "a mutable static");
                }
                let of = t.builtin_deref(true).unwrap_or(t);
                if !of.is_freeze(self.tr.tcx, self.tr.env()) {
                    if let Some(text) = self.unset_static(body, of, span)? {
                        return Ok(text);
                    }
                    return no(span, "a static that can change");
                }
                let text = static_name(self.tr, body, of, span)?;
                self.table(text, of, span)
            }
            ExprKind::Repeat { value, count } => {
                let text = self.val(*value)?;
                let count = self.mono(*count);
                let Some(n) = count.try_to_target_usize(self.tr.tcx) else { return no(span, "a repeat count") };
                if n == 0 {
                    if self.effects(*value) {
                        let of = self.et(*value);
                        if !self.tr.is_copy(of) {
                            return no(span, "an empty array of a value that is made and dropped");
                        }
                        self.hold(&text, of, "unused", span)?;
                    }
                    return Ok("[]".into());
                }
                if self.tr.owns_text(self.et(*value)) {
                    if n > 32 || self.effects(*value) {
                        return no(span, "an array of many copies of a value with a text");
                    }
                    return Ok(format!("[{}]", vec![text; n as usize].join(", ")));
                }
                if self.tr.adt_is(self.et(*value), "Cell") {
                    // Blood repeats only what it can copy.
                    if n > 256 || !matches!(self.thir[self.peel(*value)].kind, ExprKind::ConstBlock { .. }) {
                        return no(span, "an array of this many cells");
                    }
                    return Ok(format!("[{}]", vec![text; n as usize].join(", ")));
                }
                // Blood compiles no such array in a function value.
                if n <= 64 && is_literal(&text) && self.in_function_value() {
                    return Ok(format!("[{}]", vec![text; n as usize].join(", ")));
                }
                Ok(format!("[{text}; {n}]"))
            }
            ExprKind::Array { .. }
                if t.builtin_index().is_some_and(|t| t.ref_mutability() == Some(ty::Mutability::Mut)) =>
            {
                no(span, "a list of `&mut`")
            }
            ExprKind::Array { fields } => {
                if let Some(spelled) = self.spelled(fields, t)? {
                    return Ok(spelled);
                }
                let texts = self.operands_in_order(fields, |cx, _, e| {
                    let text = cx.val(e)?;
                    // A list has no place for a text that is made in it.
                    let made = cx.et(e).is_ref() && text.starts_with('"') && text.contains("${");
                    Ok(if made { cx.temp("text", "str", &text) } else { text })
                })?;
                Ok(format!("[{}]", texts.join(", ")))
            }
            ExprKind::Tuple { fields } if !self.tr.function_places(t).is_empty() => {
                self.function_tuple(fields, t, span)
            }
            ExprKind::Tuple { fields } => {
                let texts = self.operands_in_order(fields, |cx, _, e| {
                    let (text, t) = (cx.val(e)?, cx.et(e));
                    // Blood knows the type of `[]` in an arm only from a variable.
                    if t.is_ref()
                        && cx.tr.adt_is(t.peel_refs(), "Vec")
                        && text.starts_with("if ")
                        && text.lines().any(|line| line.trim() == "[]")
                    {
                        let shown = cx.tr.ty(t.peel_refs(), span)?;
                        return Ok(cx.temp("list", &shown, &text));
                    }
                    // Nor does it take a `.None` for a view.
                    if t.is_ref() && text == ".None" {
                        let shown = cx.tr.ty(t.peel_refs(), span)?;
                        return Ok(cx.temp("none", &shown, &text));
                    }
                    Ok(cx.whole_list(text, t))
                })?;
                if texts.len() == 1 {
                    return no(span, "a tuple of one element");
                }
                let whole = |(text, &e): (String, &ExprId)| {
                    let list = self.et(e).is_ref() && self.et(e).peel_refs().is_slice() && self.tr.lends_list(&text);
                    if list { format!("{text}[..]") } else { text }
                };
                let mut texts: Vec<_> = texts.into_iter().zip(fields).map(whole).collect();
                // Blood takes `list[(n - 3)..]` for a move of the list beside another part of it.
                for i in 1..texts.len() {
                    let (before, rest) = texts.split_at_mut(i);
                    let open = rest[0].strip_suffix(")..]").and_then(|text| text.split_once("[("));
                    if let Some((list, start)) = open
                        && self.is_path(list)
                        && before.iter().any(|text| text.strip_prefix(list).is_some_and(|t| t.starts_with('[')))
                    {
                        rest[0] = format!("{list}[({start})..{list}.len()]");
                    }
                }
                Ok(format!("({})", texts.join(", ")))
            }
            ExprKind::Adt(adt) => self.adt(e, adt, t, span),
            ExprKind::Call { fun, args, .. } => self.call(e, *fun, args),
            ExprKind::ZstLiteral { .. } | ExprKind::Closure(_) => no(span, "a function as a value"),
            other => {
                let shown = format!("{other:?}");
                no(span, format!("the expression {}", shown.split([' ', '(']).next().unwrap()))
            }
        }
    }

    /// Code with its own exits, as a value.
    pub fn captured(
        &mut self,
        breaks: Vec<Target>,
        value: Option<String>,
        f: impl FnOnce(&mut Self) -> R<Option<String>>,
    ) -> R<String> {
        let Some(shown) = value else {
            self.labelled(breaks, None, f)?;
            return Ok("()".into());
        };
        let text = self.enclosed("loop", breaks, None, Some(&shown), |cx| {
            if let Some(v) = f(cx)? {
                cx.push(format!("break {v}"));
            }
            Ok(())
        })?;
        let name = self.fresh("value");
        // Jumps to outer loops come after the loop, where its value is not used.
        let (head, rest) = match text.find("\nif leave") {
            Some(at)
                if !text[at..].contains('}') || text[at..].matches('{').count() == text[at..].matches('}').count() =>
            {
                text.split_at(at)
            }
            _ => (text.as_str(), ""),
        };
        if !rest.is_empty() {
            return no(rustc_span::DUMMY_SP, "a jump out of an expanded closure");
        }
        self.push(format!("let {name}: {shown} = {head}"));
        Ok(if shown.starts_with("view ") || shown.starts_with('[') { name } else { format!("move {name}") })
    }

    fn adt(&mut self, e: ExprId, adt: &thir::AdtExpr<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let _ = e;
        if self.tr.adt_is(t, "Option") && !self.tr.function_places(t).is_empty() {
            return self.maybe_function(adt.fields.iter().next().map(|f| f.expr), t, span);
        }
        if let (Some(side), Some((single, _))) = (self.tr.side, self.tr.two_ways(t)) {
            return self.side_of(adt, single, side, span);
        }
        if self.tr.adt_is(t, "FxBuildHasher") {
            return Ok("()".into());
        }
        if self.tr.adt_is(t, "Wrapping") {
            return self.val(adt.fields[0].expr);
        }
        let given = self.given_fields(adt)?;
        let ids: Vec<_> = given.iter().map(|f| f.expr).collect();
        let mut lent: Vec<usize> = self.tr.lent_fields(t).into_iter().map(|f| f.0).collect();
        if !lent.is_empty()
            && adt.adt_def.did().is_local()
            && self.tr.lent_variant(adt.adt_def) != Some(adt.variant_index)
        {
            self.no_places(t, span)?;
            lent.clear();
        }
        let functions = !self.tr.function_places(t).is_empty();
        let texts = self.operands_in_order(&ids, |cx, i, e| {
            if functions && cx.tr.is_callable(cx.et(e)) {
                return cx.function_token(e);
            }
            if !lent.contains(&given[i].name.as_usize()) {
                let text = cx.val(e)?;
                // Blood makes a slice of an array here, but not of a view of one.
                let of_array = |cx: &Self| cx.et(cx.uncoerced(e)).builtin_deref(true).is_some_and(|t| t.is_array());
                let whole = cx.et(e).is_ref() && cx.et(e).peel_refs().is_slice() && cx.is_view(&text) && of_array(cx);
                return Ok(if whole { format!("{text}[..]") } else { text });
            }
            if cx.tr.is_perhaps_field(t, given[i].name.as_usize()) {
                return match cx.perhaps_value(e, "there")? {
                    Some(name) => Ok(name),
                    None => no(cx.span(e), "this `Option<&mut T>` in a field"),
                };
            }
            let place = cx.mut_place(e)?;
            if !cx.is_path(&place) && !place.contains('[') {
                return no(cx.span(e), "a `&mut` field that refers to a temporary");
            }
            cx.settled_place(&place)
        })?;
        let mut fields: Vec<(usize, String)> =
            given.iter().map(|f| f.name.as_usize()).zip(texts.into_iter().map(|t| unsuffixed(&t))).collect();
        let mut behind: Vec<(String, String)> = Vec::new();
        if !lent.is_empty() {
            let perhaps: Vec<usize> = lent.iter().copied().filter(|&i| self.tr.is_perhaps_field(t, i)).collect();
            let place = |i: &usize| {
                let text = fields.iter().find(|f| f.0 == *i).map(|f| f.1.clone())?;
                if perhaps.contains(i) { self.lent_perhaps(&text) } else { Some(text) }
            };
            let Some(list) = lent.iter().map(place).collect::<Option<Vec<String>>>() else {
                return no(span, "a `&mut` field from another struct");
            };
            behind = self.tr.lent_fields(t).into_iter().map(|field| field.1).zip(list.iter().cloned()).collect();
            self.made_with(t, list);
            fields.retain(|f| !lent.contains(&f.0) || perhaps.contains(&f.0));
        }
        match &adt.base {
            thir::AdtExprBase::None => {}
            thir::AdtExprBase::Base(base) => {
                let from = if self.is_place(base.base) {
                    self.place(base.base)?
                } else {
                    let (lines, value) = self.buffer(|cx| cx.val(base.base))?;
                    if !lines.is_empty()
                        || self.acts_in(base.base, &value)
                        || fields.iter().zip(&ids).any(|(f, &e)| self.acts_in(e, &f.1))
                    {
                        for (i, (_, text)) in fields.iter_mut().enumerate() {
                            self.settle_operand(ids[i], text)?;
                        }
                    }
                    self.out.extend(lines);
                    let shown = self.tr.ty(t, span)?;
                    self.temp("base", &shown, &value)
                };
                for (i, &field) in base.field_types.iter().enumerate() {
                    // What is left out is empty in the base too.
                    let left = adt.adt_def.is_struct()
                        && self
                            .tr
                            .is_left_out(&adt.adt_def.non_enum_variant().fields[rustc_abi::FieldIdx::from_usize(i)]);
                    if left || fields.iter().any(|f| f.0 == i) {
                        continue;
                    }
                    let (name, _) = self.field(t, i, span)?;
                    let copy = self.tr.is_copy(self.mono(field));
                    fields.push((i, if copy { format!("{from}.{name}") } else { format!("move {from}.{name}") }));
                }
            }
            thir::AdtExprBase::DefaultFields(_) => return no(span, "default field values"),
        }
        if !functions {
            if self.tr.adt_is(t, "Option")
                && let [(_, text)] = &mut fields[..]
                && let ty::Tuple(parts) = crate::models::generic_first(t).kind()
                && !parts.is_empty()
                && parts.iter().all(|t| t.is_scalar())
                && self.is_path(text)
                && text.split_once('.').is_some_and(|(of, _)| self.is_view(of))
            {
                // Blood takes the whole pair for a view of what it was read from.
                *text = format!("({})", (0..parts.len()).map(|i| format!("{text}.{i}")).collect::<Vec<_>>().join(", "));
            }
            return self.tr.construct(t, adt.variant_index, fields, span);
        }
        // In a variable that has the functions.
        let parts: Vec<_> =
            fields.iter().map(|(i, text)| Ok((self.field(t, *i, span)?, text.clone()))).collect::<R<_>>()?;
        let mut kept = parts.iter().map(|((_, t), _)| self.tr.field_function(*t).is_none());
        fields.retain(|_| kept.next().unwrap());
        let value = self.tr.construct(t, adt.variant_index, fields, span)?;
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("made", &shown, &value);
        for ((field, _), text) in parts {
            self.same_function(&text, &format!("{name}.{field}"));
        }
        for (field, place) in behind {
            self.same_function(&place, &format!("{name}.{field}"));
        }
        if let Some(Some(places)) = self.sources.last().filter(|_| !lent.is_empty()).cloned() {
            self.beside.insert(name.clone(), Some(places));
        }
        Ok(if self.tr.is_copy(t) { name } else { format!("move {name}") })
    }

    pub fn expand_const(&mut self, def: DefId, args: GenericArgsRef<'tcx>) -> R<String> {
        let (thir, body) = thir_of(self.tr, def.expect_local())?;
        self.inside(thir, args, HashMap::new(), |cx| cx.val(body))
    }

    /// Translate part of another body in place.
    pub fn inside<T>(
        &mut self,
        thir: Rc<Thir<'tcx>>,
        args: GenericArgsRef<'tcx>,
        vars: Env<'tcx>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let thir = std::mem::replace(&mut self.thir, thir);
        let args = std::mem::replace(&mut self.args, args);
        let vars = std::mem::replace(&mut self.vars, vars);
        let (uses, exits) = (std::mem::take(&mut self.uses), std::mem::take(&mut self.exits));
        let splits = std::mem::take(&mut self.splits);
        let open = self.refills.len();
        let done = self.check_drops(false).and_then(|()| self.check_guards()).and_then(|()| f(self));
        let done = done.and_then(|done| self.none_left(open, false, self.body_span()).map(|()| done));
        (self.uses, self.exits, self.splits) = (uses, exits, splits);
        self.thir = thir;
        self.args = args;
        self.vars = vars;
        done
    }

    fn literal(&mut self, lit: &rustc_ast::LitKind, neg: bool, t: Ty<'tcx>, span: Span) -> R<String> {
        use rustc_ast::LitKind;
        Ok(match lit {
            LitKind::Str(s, _) => crate::tr::quote(s.as_str()),
            LitKind::ByteStr(bytes, _) => bytes_text(bytes.as_byte_str()),
            LitKind::Byte(b) => format!("{b}u8"),
            LitKind::Char(c) => format!("{}u32", *c as u32),
            LitKind::Int(n, _) => match t.kind() {
                ty::Float(_) => format!("{}{}.0{t}", if neg { "-" } else { "" }, n.get()),
                _ if neg => self.tr.scalar(t, n.get().wrapping_neg()),
                _ => self.tr.scalar(t, n.get()),
            },
            LitKind::Bool(b) => b.to_string(),
            LitKind::Float(s, _) => {
                let s = s.as_str().replace('_', "");
                let s = if s.ends_with('.') {
                    format!("{s}0")
                } else if s.contains(['.', 'e']) {
                    s
                } else {
                    format!("{s}.0")
                };
                format!("{}{s}{t}", if neg { "-" } else { "" })
            }
            _ => return no(span, "this literal"),
        })
    }

    pub fn is_wide(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Uint(ty::UintTy::U128) | ty::Int(ty::IntTy::I128))
    }

    pub fn int_name(&self, t: Ty<'tcx>) -> Option<String> {
        match t.kind() {
            ty::Uint(ty::UintTy::Usize) => Some("u64".into()),
            ty::Int(ty::IntTy::Isize) => Some("i64".into()),
            ty::Uint(ty::UintTy::U128) | ty::Int(ty::IntTy::I128) => None,
            ty::Uint(_) | ty::Int(_) => Some(t.to_string()),
            ty::Char => Some("u32".into()),
            ty::Adt(..) if self.tr.adt_is(t, "NonZero") => {
                let ty::Adt(_, args) = t.kind() else { unreachable!() };
                self.int_name(args.type_at(0))
            }
            _ => None,
        }
    }

    pub fn binary(&mut self, op: BinOp, l: Ty<'tcx>, r: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<String> {
        let sign = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::BitXor => "^",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            _ => return no(span, "this operator"),
        };
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        if self.is_wide(l) {
            if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                return Ok(format!("{} {sign} {}", wrapped(a), wrapped(b)));
            }
            let name = match op {
                BinOp::Add => "add",
                BinOp::Sub => "sub",
                BinOp::Mul => "mul",
                BinOp::Div => "div",
                BinOp::Rem => "rem",
                BinOp::BitXor => "xor",
                BinOp::BitAnd => "and",
                BinOp::BitOr => "or",
                BinOp::Shl => "shl",
                _ => "shr",
            };
            let b = if shift { self.to_int(r, "u64", b, span)? } else { b.to_owned() };
            return Ok(format!("{}.{name}({a}, {b})", wide(l)));
        }
        if l.is_bool() && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) {
            let name = match op {
                BinOp::BitAnd => "and",
                BinOp::BitOr => "or",
                _ => "xor",
            };
            return Ok(format!("rs.{name}({a}, {b})"));
        }
        if l.is_bool() && !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Ok(format!("rs.bit({a}) {sign} rs.bit({b})"));
        }
        if l.is_unit() {
            return no(span, "comparing `()`");
        }
        let b = if shift {
            // The count is masked, so its low bits are enough.
            let to = self.int_name(l).ok_or((span, "a shift".to_owned()))?;
            self.to_int(r, &to, b, span)?
        } else {
            b.to_owned()
        };
        let (mut a, mut b) = (a.to_owned(), b);
        if !is_literal(&b) {
            a = unsuffixed(&a);
        } else {
            b = unsuffixed(&b);
        }
        Ok(format!("{} {sign} {}", atom(&a), atom(&b)))
    }

    /// An integer as another integer type, keeping its low bits.
    pub fn to_int(&mut self, from: Ty<'tcx>, to: &str, text: &str, span: Span) -> R<String> {
        if self.is_wide(from) {
            return Ok(if to == "u64" { format!("{}.lo", atom(text)) } else { format!("{}.lo.to_{to}()", atom(text)) });
        }
        let Some(name) = self.int_name(from) else { return no(span, format!("`{from}` as an integer")) };
        if name == to {
            return Ok(text.to_owned());
        }
        if text.trim_start_matches('(').starts_with("match ") {
            // The numbers in the arms have a type only in a variable.
            let held = self.hold(text, from, "value", span)?;
            return Ok(format!("{held}.to_{to}()"));
        }
        let plain = unsuffixed(text);
        if is_literal(text) && !plain.starts_with('-') && plain != text && plain.parse::<u128>().is_ok_and(|n| n < 128)
        {
            return Ok(format!("{plain}{to}"));
        }
        Ok(format!("{}.to_{to}()", atom(text)))
    }

    pub fn cast(&mut self, from: Ty<'tcx>, to: Ty<'tcx>, text: &str, span: Span) -> R<String> {
        if from == to {
            return Ok(text.to_owned());
        }
        if self.is_wide(to) {
            let name = wide(to);
            return match from.kind() {
                _ if self.is_wide(from) => Ok(format!("{name}.bits({text}.hi, {text}.lo)")),
                ty::Int(_) => Ok(format!("{name}.signed({})", self.to_int(from, "i64", text, span)?)),
                ty::Bool => Ok(format!("{name}.from(rs.bit({text}).to_u64())")),
                _ => Ok(format!("{name}.from({})", self.to_int(from, "u64", text, span)?)),
            };
        }
        match (from.kind(), to.kind()) {
            (ty::Bool, ty::Int(_) | ty::Uint(_)) => {
                let to = self.int_name(to).unwrap();
                Ok(if to == "u8" { format!("rs.bit({text})") } else { format!("rs.bit({text}).to_{to}()") })
            }
            (ty::Adt(def, _), ty::Int(_) | ty::Uint(_)) if def.is_enum() => {
                let name = self.discriminant(from, *def, span)?;
                let text = text.strip_prefix("move ").unwrap_or(text);
                let to = self.int_name(to).unwrap();
                Ok(if to == "i64" { format!("{name}({text})") } else { format!("{name}({text}).to_{to}()") })
            }
            (ty::Int(_) | ty::Uint(_) | ty::Char, ty::Int(_) | ty::Uint(_) | ty::Char) => {
                let to = self.int_name(to).ok_or((span, "`i128`".to_owned()))?;
                self.to_int(from, &to, text, span)
            }
            (ty::Int(_) | ty::Uint(_), ty::Float(_)) if self.int_name(from).is_some() => {
                Ok(format!("{}.to_{to}()", atom(text)))
            }
            (ty::Float(_), ty::Int(_) | ty::Uint(_)) => {
                let to = self.int_name(to).ok_or((span, "a float as 128 bits".to_owned()))?;
                Ok(format!("{}.to_{to}()", atom(text)))
            }
            (ty::Float(_), ty::Float(_)) => Ok(format!("{}.to_{to}()", atom(text))),
            _ => no(span, format!("`{from}` as `{to}`")),
        }
    }

    /// A function from an enum value to its discriminant.
    pub fn discriminant(&mut self, t: Ty<'tcx>, def: ty::AdtDef<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let name = if def.did().is_local() { format!("{shown}.discriminant") } else { "ordering_discriminant".into() };
        let made = self.tr.helper(format!("discriminant {shown}"), name, |tr, name| {
            let mut arms = Vec::new();
            for (index, discr) in def.discriminants(tr.tcx) {
                let width = match discr.ty.kind() {
                    ty::Int(i) => i.bit_width().unwrap_or(64),
                    _ => 128,
                };
                let value = ((discr.val << (128 - width)) as i128) >> (128 - width);
                let variant = def.variant(index);
                let rest = match variant.ctor_kind() {
                    Some(rustc_hir::def::CtorKind::Const) => String::new(),
                    Some(_) => format!("({})", vec!["_"; variant.fields.len()].join(", ")),
                    None => " { .. }".into(),
                };
                arms.push(format!(".{}{rest} => {}", crate::tr::variant_name(variant), value as i64));
            }
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@inline\npub fn {name}(x: {shown})"),
                result: " -> i64".into(),
                body: format!("{{\nmatch x {{\n{}\n}}\n}}", arms.join("\n")),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })?;
        Ok(made)
    }

    fn assign_op(&mut self, op: AssignOp, lhs: ExprId, rhs: ExprId, span: Span) -> R<()> {
        let (l, r) = (self.et(lhs), self.et(rhs));
        let value = self.val(rhs)?;
        let (more, place) = self.buffer(|cx| {
            let place = cx.place(lhs)?;
            let place = cx.out_of_box(lhs, place, span)?;
            Ok(cx.flat(place))
        })?;
        let value = if more.is_empty() && !self.acts_in(rhs, &value) && !self.acts_in(lhs, &place) || is_literal(&value)
        {
            value
        } else {
            // Rust reads the place last.
            let shown = self.tr.ty(r, span)?;
            self.temp("value", &shown, &value)
        };
        self.out.extend(more);
        not_chosen(&place, span)?;
        let op: BinOp = op.into();
        if self.is_wide(l) || l.is_bool() {
            let text = self.binary(op, l, r, &place, &value, span)?;
            self.push(format!("{place} = {text}"));
            return Ok(());
        }
        let text = self.binary(op, l, r, "0", &value, span)?;
        let mut parts = text.splitn(3, ' ');
        let (_, sign, value) = (parts.next(), parts.next().unwrap(), parts.next().unwrap());
        let value = in_parentheses(value).unwrap_or(value);
        self.push(format!("{place} {sign}= {}", unsuffixed(value)));
        Ok(())
    }

    /// Whether evaluating the expression could be observed.
    pub fn effects(&self, e: ExprId) -> bool {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::VarRef { .. }
            | ExprKind::UpvarRef { .. }
            | ExprKind::Literal { .. }
            | ExprKind::NamedConst { .. }
            | ExprKind::ConstParam { .. } => false,
            ExprKind::Binary { op, lhs, rhs } => {
                matches!(op, BinOp::Div | BinOp::Rem) || self.effects(*lhs) || self.effects(*rhs)
            }
            ExprKind::Unary { arg, .. }
            | ExprKind::Cast { source: arg }
            | ExprKind::Field { lhs: arg, .. }
            | ExprKind::Borrow { arg, .. }
            | ExprKind::Deref { arg } => self.effects(*arg),
            ExprKind::Tuple { fields } => fields.iter().any(|f| self.effects(*f)),
            _ => true,
        }
    }

    // Places

    fn var(&mut self, id: rustc_hir::HirId, span: Span) -> R<String> {
        match self.vars.get(&id) {
            Some(Var::Text(text)) => Ok(text.clone()),
            Some(Var::Closure(_)) => no(span, "a closure as a value"),
            Some(Var::Lazy(_)) => no(span, "a `LazyCell` as a value"),
            Some(Var::Perhaps(_)) => no(span, "an iterator inside a value, but for `x.into_iter().flatten()`"),
            Some(Var::Arena) => no(span, "the arena as a value"),
            Some(Var::Pipe(pipe)) => {
                let pipe = pipe.clone();
                self.gather_chunks(pipe, span)
            }
            None => no(span, "a variable out of reach"),
        }
    }

    pub fn is_overloaded_place(&self, e: ExprId) -> bool {
        let e = self.peel(e);
        matches!(&self.thir[e].kind, ExprKind::Deref { .. }) || self.is_place(e)
    }

    /// The text of a place. A reference stands for what it refers to.
    pub fn place(&mut self, e: ExprId) -> R<String> {
        let (open, held) = (self.refills.len(), self.held.len());
        let text = self.place_(e)?;
        if !self.staying.is_empty() && crate::order::root(&self.thir, e).is_some_and(|var| self.staying.contains(&var))
        {
            return Ok(text);
        }
        let within = |a: &str, b: &str| a.strip_prefix(b).is_some_and(|r| r.is_empty() || r.starts_with(['.', '[']));
        let overlaps = |taken: &str| within(&text, taken) || within(taken, &text);
        for at in 0..open.min(self.refills.len()) {
            let line = &self.refills[at].1;
            let taken = match self.found_in.get(line) {
                Some(places) => places.iter().any(|p| overlaps(p)),
                None => crate::lent::refilled(line).into_iter().any(overlaps),
            };
            if taken && !self.release(at) {
                return no(self.span(e), "using a value while a pattern holds a `&mut` into it");
            }
        }
        if self.held[..held].iter().any(|taken| overlaps(taken)) {
            return no(self.span(e), "using a value while a pattern holds a `&mut` into it");
        }
        Ok(text)
    }

    fn known_subject(&self, e: ExprId) -> Option<String> {
        let (thir, of, name) = self.subject.as_ref()?;
        (Rc::ptr_eq(thir, &self.thir) && self.peel(e) == *of).then(|| name.clone())
    }

    fn place_(&mut self, e: ExprId) -> R<String> {
        if let Some(name) = self.known_subject(e) {
            return Ok(name);
        }
        let span = self.span(e);
        let thir = self.thir.clone();
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.place_(*value),
            ExprKind::PlaceTypeAscription { source, .. } | ExprKind::ValueTypeAscription { source, .. } => {
                self.place_(*source)
            }
            ExprKind::VarRef { id: thir::LocalVarId(id) }
            | ExprKind::UpvarRef { var_hir_id: thir::LocalVarId(id), .. } => {
                let text = self.var(*id, span)?;
                self.read_lender(&text, self.et(e));
                Ok(text)
            }
            ExprKind::Deref { arg } => {
                let t = self.et(*arg);
                if self.tr.adt_is(t, "Box") {
                    let text = self.place_(*arg)?;
                    let whole = matches!(t.boxed_ty(), Some(of) if of.is_slice() || of.is_str());
                    let within = self.opened.get(&text).cloned();
                    return Ok(if whole { text } else { within.unwrap_or_else(|| format!("{text}.view()")) });
                }
                if t.is_raw_ptr() {
                    return no(span, "a raw pointer");
                }
                let inner = self.peel(*arg);
                if let ExprKind::Call { fun, args, .. } = &thir[inner].kind
                    && let Some(text) = self.overloaded(*fun, args, span)?
                {
                    return Ok(text);
                }
                match &thir[inner].kind {
                    ExprKind::Call { .. } | ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::Block { .. }
                        if t.ref_mutability() == Some(ty::Mutability::Mut) =>
                    {
                        self.mut_place(inner)
                    }
                    ExprKind::Borrow { arg, .. } => self.place_(*arg),
                    _ => self.place_(inner),
                }
            }
            ExprKind::Field { lhs, name, .. } if self.tuple_part(*lhs, name.as_usize()).is_some() => {
                Ok(self.tuple_part(*lhs, name.as_usize()).unwrap())
            }
            ExprKind::Field { lhs, name, .. } if self.chunk_call(*lhs).is_some() => {
                self.chunk_part(*lhs, name.as_usize(), span)
            }
            ExprKind::Field { lhs, name, .. }
                if matches!(self.et(*lhs).kind(), ty::Tuple(_)) && !self.is_overloaded_place(*lhs) =>
            {
                if let Some(item) = self.nth_item(*lhs, name.index())? {
                    return Ok(item);
                }
                let t = self.et(*lhs);
                let base = self.place_(*lhs)?;
                let base = if self.is_path(&base) {
                    base
                } else {
                    let shown = self.tr.ty(t, span)?;
                    self.temp("pair", &shown, &base)
                };
                let (field, _) = self.field(t, name.as_usize(), span)?;
                Ok(format!("{base}.{field}"))
            }
            // The parts of such a pair are places of their own.
            ExprKind::Field { lhs, name, .. }
                if let ty::Tuple(ts) = self.et(*lhs).kind()
                    && ts.iter().any(crate::pats::is_mut_ref)
                    && let ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } =
                        &thir[self.peel(*lhs)].kind
                    && let Some(Var::Text(text)) = self.vars.get(&id.0)
                    && let Some(parts) = split_tuple(text) =>
            {
                Ok(parts[name.as_usize()].clone())
            }
            ExprKind::Field { lhs, .. } if self.tr.adt_is(self.et(*lhs), "Wrapping") => {
                let text = self.place_(*lhs)?;
                Ok(atom(&text))
            }
            ExprKind::Field { lhs, name, .. }
                if let Some(crate::kept_iters::Kept::Place(text)) = self.kept_field(*lhs, name.as_usize()) =>
            {
                Ok(text)
            }
            ExprKind::Field { lhs, name, variant_index } => {
                let t = self.et(*lhs);
                if t.is_enum() {
                    let _ = variant_index;
                    return no(span, "a field of an enum");
                }
                let base = self.place_(*lhs)?;
                if let Some(place) = self.lent_field(&base, t, name.as_usize(), span)? {
                    return Ok(place);
                }
                let (field, _) = self.field(t, name.as_usize(), span)?;
                Ok(format!("{}.{field}", atom(&base)))
            }
            ExprKind::Index { lhs, index } => {
                let base = self.place_(*lhs)?;
                let mut base = self.row(base, self.et(*lhs), span)?;
                if base.starts_with('[') && self.tr.refers(self.et(e)) {
                    // Blood lends nothing of a list without a name.
                    let shown = self.tr.ty(self.et(*lhs), span)?;
                    base = self.temp("items", &shown, &base);
                }
                let text = self.val(*index)?;
                self.note_index(self.et(*lhs), &unsuffixed(&text));
                let [text, _] = self.once(&base, *lhs, *index, [text, String::new()])?;
                Ok(format!("{}[{}]", atom(&base), unsuffixed(&text)))
            }
            ExprKind::Block { .. } if self.peel(e) != e => self.place_(self.peel(e)),
            _ => match self.lent_value(e)? {
                Some(name) => Ok(name),
                None => self.val(e),
            },
        }
    }

    /// `Index` and `Deref` calls of `std`, which Blood has as places.
    fn overloaded(&mut self, fun: ExprId, args: &[ExprId], span: Span) -> R<Option<String>> {
        let ty::FnDef(def, _) = self.et(fun).kind() else { return Ok(None) };
        let path = self.tr.path(*def);
        match path.as_str() {
            "std::ops::Index::index" | "std::ops::IndexMut::index_mut" => {
                let image = self.indexes_image(fun);
                if !image && let Some(place) = self.own_index(fun, args, path.ends_with("mut"), span)? {
                    return Ok(place);
                }
                let container = self.et(args[0]).peel_refs();
                let index = self.et(args[1]);
                let sequence = matches!(container.kind(), ty::Slice(_) | ty::Array(..) | ty::Str)
                    || ["Vec", "String"].iter().any(|n| self.tr.adt_is(container, n))
                    || self.tr.named(container) == Some(crate::paths::Named::BStr);
                if !sequence {
                    return Ok(None);
                }
                if self.tr.adt_is(index, "RangeFull") && self.is_no_bytes(args[0]) {
                    return Ok(Some(self.no_bytes()));
                }
                let mut base = self.place(args[0])?;
                if base.starts_with('[') {
                    let shown = self.tr.ty(container, span)?;
                    base = self.temp("items", &shown, &base);
                }
                if let Some(made) = self.made_list(args[0]).filter(|_| base.ends_with(')')) {
                    // Its length is asked too, so a call has a name.
                    let shown = self.tr.ty(made, span)?;
                    let view = if made.boxed_ty().is_some() && base.ends_with(".view()") { ".view()" } else { "" };
                    base = self.temp("items", &shown, base.strip_suffix(view).unwrap()) + view;
                }
                let mut base = atom(&self.row(base, container, span)?);
                if index.is_usize() {
                    let asked = matches!(
                        self.thir[self.peel(args[1])].kind,
                        ExprKind::Match { match_source: rustc_hir::MatchSource::TryDesugar(_), .. }
                    );
                    if asked && !self.is_path(&base) && self.tr.adt_is(container, "Vec") {
                        // The list comes before the index, which may leave the function.
                        let shown = format!("view {}", self.tr.ty(container, span)?);
                        base = self.temp("items", &shown, &base);
                    }
                    let index = self.val(args[1])?;
                    let [index, _] = self.once(&base, args[0], args[1], [index, String::new()])?;
                    if let Some(item) = self.map_item(&base, &index) {
                        return Ok(Some(item));
                    }
                    if image {
                        let at = format!("rs.image_at({}, {base}.len())", unsuffixed(&index));
                        let at = if path.ends_with("mut") { self.temp("at", "u64", &at) } else { at };
                        return Ok(Some(format!("{base}[{at}]")));
                    }
                    self.note_index(container, &unsuffixed(&index));
                    let field = |(call, field): (&str, &str)| call.starts_with(char::is_alphabetic) && is_name(field);
                    if self.tr.adt_is(container, "Vec")
                        && base.rsplit_once(").").is_some_and(field)
                        && self.output.is_some_and(|t| self.tr.refers(t))
                    {
                        // Nor one of a field of what it gives, unless the list has a name.
                        let shown = format!("view {}", self.tr.ty(container, span)?);
                        base = self.temp("items", &shown, &base);
                    }
                    if self.tr.adt_is(container, "Vec")
                        && base.ends_with(')')
                        && !base.starts_with('(')
                        && self.output.is_some_and(|t| self.tr.refers(t))
                    {
                        // Blood lets no item of a `view Vec` that a function gives leave this one.
                        return Ok(Some(format!("{base}[..][{}]", unsuffixed(&index))));
                    }
                    return Ok(Some(format!("{base}[{}]", unsuffixed(&index))));
                }
                let (low, high) = self.bounds(args[1], span)?;
                let [low, high] = self.once(&base, args[0], args[1], [low, high])?;
                if let Some(part) = self.map_range(&base, &low, &high) {
                    return Ok(Some(part));
                }
                let whole = low.is_empty() && high.is_empty();
                if whole && container.is_array() {
                    return Ok(Some(format!("{base}[..]")));
                }
                if whole && base.contains('(') {
                    return Ok(Some(format!("{base}[..]")));
                }
                if image {
                    // It is read twice.
                    let low = if low.contains('(') { self.temp("start", "u64", &low) } else { low };
                    let end = format!("rs.image_end({low}, {high}, {base}.len())");
                    // Blood reads nothing of a list while a part of it is lent to change.
                    let end = if path.ends_with("mut") { self.temp("end", "u64", &end) } else { end };
                    return Ok(Some(format!("{base}[{}..{end}]", range_end(&low))));
                }
                let high = if whole { format!("{base}.len()") } else { high };
                Ok(Some(format!("{base}[{}..{}]", range_end(&low), range_end(&high))))
            }
            "std::ops::Deref::deref" | "std::ops::DerefMut::deref_mut" => {
                let t = self.et(args[0]).peel_refs();
                if self.tr.is_shared_map(t) && !path.ends_with("mut") {
                    let map = self.steady(args[0])?;
                    return Ok(Some(self.read_map(&map)));
                }
                // It is read already.
                if self.tr.is_map(t)
                    && let place = self.place(args[0])?
                    && self.unread.contains_key(&place)
                {
                    return Ok(Some(place));
                }
                if !path.ends_with("mut")
                    && let Some(part) = self.tr.deref_part(t)
                {
                    return Ok(Some(format!("{}{part}", atom(&self.place(args[0])?))));
                }
                if ["Vec", "String", "Mmap"].iter().any(|n| self.tr.adt_is(t, n)) {
                    if path.ends_with("mut") {
                        return self.mut_place(args[0]).map(Some);
                    }
                    let place = self.place(args[0])?;
                    let mut arg = self.peel(args[0]);
                    while let ExprKind::Borrow { arg: of, .. } | ExprKind::Deref { arg: of } = &self.thir[arg].kind {
                        arg = self.peel(*of);
                    }
                    // Blood takes no `view Vec` where it wants a slice.
                    let asked = |cx: &Self| {
                        matches!(
                            cx.thir[arg].kind,
                            ExprKind::Match { match_source: rustc_hir::MatchSource::TryDesugar(_), .. }
                        ) || matches!(&cx.thir[arg].kind, ExprKind::Call { ty, .. }
                            if matches!(ty.kind(), ty::FnDef(def, _)
 if !["core", "alloc", "std"].contains(&cx.tr.tcx.crate_name(def.krate).as_str())))
                    };
                    if self.tr.adt_is(t, "Vec") && !self.is_path(&place) && asked(self) {
                        let mut made = self.peel(args[0]);
                        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[made].kind {
                            made = self.peel(*arg);
                        }
                        let view = if self.et(made).is_ref() { "view " } else { "" };
                        let shown = format!("{view}{}", self.tr.ty(t, span)?);
                        return Ok(Some(format!("{}[..]", self.temp("list", &shown, &place))));
                    }
                    let vector = self.is_view(&place) && !self.tr.adt_is(t, "String");
                    return Ok(Some(if vector { format!("{place}[..]") } else { place }));
                }
                if self.tr.adt_is(t, "MutexGuard") {
                    if let Some(name) = self.passing_guard(args[0])? {
                        return Ok(Some(name));
                    }
                    return self.place(args[0]).map(Some);
                }
                if self.tr.is_anyhow(t) {
                    return Ok(Some(format!("{}.links[..]", atom(&self.place(args[0])?))));
                }
                if let Some(inner) = self.tr.cow_of(t) {
                    let place = self.steady(args[0])?;
                    return Ok(Some(self.cow_view(inner, &place)));
                }
                if self.tr.shared_of(t).is_some() && !path.ends_with("mut") {
                    return self.shared_place(args[0], span).map(Some);
                }
                if self.tr.named(t).is_some() && !path.ends_with("mut") {
                    let place = self.steady(args[0])?;
                    return self.name_bytes(&place, t, span).map(Some);
                }
                self.field_of_deref(fun, args[0], span)
            }
            _ => Ok(None),
        }
    }

    /// `v[i]` for a place `v[a..b][i - a]`, as Blood changes no item of a slice.
    pub fn flat(&mut self, place: String) -> String {
        let Some((of, at, rest)) = (0..place.len())
            .filter(|&i| place.as_bytes()[i] == b'[')
            .find_map(|i| split_slice(&place[..i]).map(|of| (of, i, bracket(&place, i))))
        else {
            return place;
        };
        let (base, low, high) = of;
        let index = place[at + 1..rest].to_owned();
        let part = split_slice(&place[..=rest]).is_some();
        if part && !base.starts_with("rs.") && rest + 1 < place.len() {
            // A part of a part, with something in it.
            return match self.window(&place[..=rest]) {
                Ok((base, low, high)) => self.flat(format!("{base}[{low}..{high}]{}", &place[rest + 1..])),
                Err(_) => place,
            };
        }
        if part || base.starts_with("rs.") {
            return place;
        }
        let low = if low.is_empty() { "0".to_owned() } else { self.temp("low", "u64", &low) };
        let high = if high.is_empty() { format!("{base}.len()") } else { high };
        let high = self.temp("high", "u64", &high);
        self.push(format!("rs.check_range({low}, {high}, {base}.len())"));
        let index = self.temp("at", "u64", &index);
        self.push(format!("rs.check_index({index}, {high} - {low})"));
        let tail = place[rest + 1..].to_owned();
        self.flat(format!("{base}[{low} + {index}]{tail}"))
    }

    /// The list that a `&mut [T]` is part of, and its checked bounds in variables or numbers.
    pub fn window(&mut self, place: &str) -> R<(String, String, String)> {
        let (base, low, high) = split_slice(place).unwrap_or((place.to_owned(), String::new(), String::new()));
        if split_slice(&base).is_some() && !base.starts_with("rs.") {
            let (of, from, to) = self.window(&base)?;
            let size = self.temp("size", "u64", &format!("{to} - {from}"));
            let low = self.temp("low", "u64", if low.is_empty() { "0" } else { &low });
            let high = self.temp("high", "u64", if high.is_empty() { &size } else { &high });
            self.push(format!("rs.check_range({low}, {high}, {size})"));
            let (low, high) = (format!("{from} + {low}"), format!("{from} + {high}"));
            let (low, high) = (self.temp("from", "u64", &low), self.temp("to", "u64", &high));
            self.fixed.extend([low.clone(), high.clone()]);
            return Ok((of, low, high));
        }
        let whole = low.is_empty() && high.is_empty();
        let end = |cx: &mut Self, text: String, name: &str| {
            if is_literal(&text) || is_name(&text) && cx.fixed.contains(&text) {
                return text;
            }
            let name = cx.temp(name, "u64", &text);
            cx.fixed.insert(name.clone());
            name
        };
        let low = end(self, if low.is_empty() { "0".into() } else { low }, "low");
        let high = end(self, if high.is_empty() { format!("{base}.len()") } else { high }, "high");
        if !whole {
            self.push(format!("rs.check_range({low}, {high}, {base}.len())"));
        }
        Ok((base, low, high))
    }

    /// A variable that holds a `&mut [T]` and can be moved along it.
    pub fn moving_window(&mut self, place: &str) -> R<String> {
        let (base, low, high) = self.window(place)?;
        let from = self.temp("from", "u64", &low);
        let to = self.temp("to", "u64", &high);
        let text = format!("{base}[{from}..{to}]");
        self.windows.insert(text.clone(), (from, to));
        Ok(text)
    }

    /// `x` in a closure's `Some(x)`, for an `x` that is `&mut`.
    pub fn apply_place(&mut self, clo: &Clo<'tcx>, args: Vec<(String, Ty<'tcx>)>, span: Span) -> R<String> {
        let Clo::Inline { def, args: generic, env } = clo else { return no(span, "a function that returns `&mut`") };
        let (thir, body) = thir_of(self.tr, *def)?;
        if has_return(&thir) {
            return no(span, "a `&mut` that a closure returns early");
        }
        let (vars, generic) = ((**env).clone(), *generic);
        self.inside(thir, generic, vars, |cx| {
            let params: Vec<_> = cx.thir.params.iter().skip(1).filter_map(|p| p.pat.clone()).collect();
            for (pat, (text, t)) in params.iter().zip(&args) {
                cx.bind(pat, text, *t)?;
            }
            cx.some_place(body)
        })
    }

    pub fn some_place(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let inner = self.peel(e);
        match &thir[inner].kind {
            ExprKind::Block { block } => {
                let b = &thir[*block];
                self.statements(&b.stmts, b.span)?;
                match b.expr {
                    Some(e) => self.some_place(e),
                    None => no(span, "a block without a value"),
                }
            }
            ExprKind::Call { args, .. } if args.len() == 1 && self.is_some(inner) => self.mut_place(args[0]),
            ExprKind::Adt(adt) if self.is_some(inner) => self.mut_place(adt.fields[0].expr),
            _ => no(span, "this way to make an `Option<&mut T>`"),
        }
    }

    /// Whether this is `Some(…)`, written out.
    pub fn is_some(&self, e: ExprId) -> bool {
        match &self.thir[e].kind {
            ExprKind::Adt(adt) => adt.adt_def.variant(adt.variant_index).name.as_str() == "Some",
            ExprKind::Call { fun, .. } => match self.et(*fun).kind() {
                ty::FnDef(def, _) => {
                    self.tr.tcx.is_constructor(*def)
                        && self.tr.tcx.item_name(self.tr.tcx.parent(*def)).as_str() == "Some"
                }
                _ => false,
            },
            _ => false,
        }
    }

    pub fn statements(&mut self, stmts: &[thir::StmtId], span: Span) -> R<()> {
        stmts.iter().try_for_each(|&stmt| self.statement(stmt, span))
    }

    /// The bounds of a range expression as `low` and exclusive `high`; empty if open.
    pub fn bounds(&mut self, e: ExprId, span: Span) -> R<(String, String)> {
        let inner = self.peel(e);
        let t = self.et(e);
        let ty::Adt(def, _) = t.kind() else { return no(span, format!("an index of type `{t}`")) };
        let name = self.tr.tcx.item_name(def.did()).to_string();
        if let ExprKind::Adt(adt) = &self.thir.clone()[inner].kind {
            let ids: Vec<_> = adt.fields.iter().map(|f| f.expr).collect();
            let mut texts = self.operands(&ids, |cx, _, e| cx.val(e))?.into_iter().map(|t| unsuffixed(&t));
            return Ok(match name.as_str() {
                "Range" => (texts.next().unwrap(), texts.next().unwrap()),
                "RangeFrom" => (texts.next().unwrap(), String::new()),
                "RangeTo" => (String::new(), texts.next().unwrap()),
                "RangeFull" => (String::new(), String::new()),
                "RangeToInclusive" => (String::new(), format!("rs.after({})", texts.next().unwrap())),
                _ => return no(span, format!("an index of type `{t}`")),
            });
        }
        if let ExprKind::Call { args, fun, .. } = &self.thir.clone()[inner].kind
            && let ty::FnDef(def, _) = self.et(*fun).kind()
            && self.tr.path(*def) == "std::ops::RangeInclusive::<Idx>::new"
        {
            let texts = self.operands(args, |cx, _, e| cx.val(e))?;
            return Ok((unsuffixed(&texts[0]), format!("rs.after({})", texts[1])));
        }
        if name == "RangeFull" {
            return Ok((String::new(), String::new()));
        }
        if name != "Range" {
            return no(span, format!("an index of type `{t}`"));
        }
        let text = self.place(e)?;
        let text = if self.is_path(&text) {
            text
        } else {
            let shown = self.tr.ty(t, span)?;
            self.temp("range", &shown, &text)
        };
        Ok((format!("{text}.start"), format!("{text}.end")))
    }

    /// A shared borrow of an expression.
    pub fn view(&mut self, arg: ExprId) -> R<String> {
        if self.is_overloaded_place(arg) || self.tr.owns_text(self.et(arg)) {
            return self.place(arg);
        }
        if let Some(name) = self.lent_value(arg)? {
            return Ok(name);
        }
        let text = self.val(arg)?;
        Ok(text)
    }

    /// The place that a `&mut` expression refers to.
    pub fn mut_place(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let inner = self.peel(e);
        if let Some(given) = self.spread_part(inner) {
            return self.mut_place(given);
        }
        match &self.thir.clone()[inner].kind {
            ExprKind::Borrow { arg, .. } => {
                if let Some(name) = self.lent_block(*arg)? {
                    return Ok(name);
                }
                let mut arg = self.peel(*arg);
                // `&mut *&mut x`
                while let ExprKind::Deref { arg: lent } = &self.thir[arg].kind
                    && let ExprKind::Borrow { arg: of, .. } = self.thir[self.peel(*lent)].kind
                {
                    if let Some(name) = self.lent_block(of)? {
                        return Ok(name);
                    }
                    arg = self.peel(of);
                }
                // `&mut *{ statements; place }`
                if let ExprKind::Deref { arg: lent } = &self.thir[arg].kind
                    && let lent = self.peel(*lent)
                    && matches!(self.thir[lent].kind, ExprKind::Block { .. })
                    && crate::pats::is_mut_ref(self.et(lent))
                {
                    return self.mut_place(lent);
                }
                if self.is_overloaded_place(arg) {
                    let place = self.place(arg)?;
                    let place = self.out_of_box(arg, place, span)?;
                    return Ok(self.flat(place));
                }
                if let Some(name) = self.lent_value(arg)? {
                    return Ok(name);
                }
                let value = self.val(arg)?;
                let t = self.et(arg);
                let made = value.trim_start_matches("move ");
                if matches!(self.thir[arg].kind, ExprKind::Adt(_)) && self.tr.carries(t) && is_name(made) {
                    // It was put into a variable of its own, for what is beside it.
                    return Ok(made.to_owned());
                }
                let shown = self.tr.ty(t, span)?;
                Ok(self.temp("lent", &shown, &value))
            }
            ExprKind::PointerCoercion { source, .. } => self.mut_place(*source),
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } | ExprKind::Field { .. } => self.place(inner),
            ExprKind::Deref { .. } => self.place(inner),
            ExprKind::Block { .. } => {
                let text = self.val_block_place(inner)?;
                Ok(text)
            }
            ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } => {
                let ExprKind::Call { args, .. } = &self.thir.clone()[self.peel(*scrutinee)].kind else {
                    return no(span, "`?`");
                };
                let none = |cx: &mut Self, _: &str| cx.buffer(|cx| cx.return_(Some(".None".into()), span)).map(|b| b.0);
                let lines = none(self, "()")?;
                if let Some(place) = self.found_payload(args[0], &none)? {
                    return Ok(place);
                }
                if let Some((cond, place)) = self.mut_lookup(args[0])? {
                    self.push(format!("if !({cond}) {}", braces(&lines)));
                    return Ok(place);
                }
                if let Some(arg) = self.as_mut_arg(args[0]) {
                    let item = crate::models::generic_first(self.et(arg).peel_refs());
                    let place = self.mut_place(arg)?;
                    return self.lend(&place, item, lines, span);
                }
                if let Some(place) = self.place_or_error(args[0], span)? {
                    return Ok(place);
                }
                match self.mut_or_error(args[0], span)? {
                    Some(place) => Ok(place),
                    None => no(span, "`?` on this `Option<&mut T>`"),
                }
            }
            ExprKind::Call { args, .. }
                if !self.reading
                    && self.lookup_call(inner).is_some_and(|(name, _)| name == "AsMut::as_mut")
                    && let Some(of) = self.et(args[0]).peel_refs().boxed_ty()
                    && self.et(inner).peel_refs() == of
                    && !of.is_slice()
                    && !of.is_str() =>
            {
                let place = self.mut_place(args[0])?;
                self.unboxed(&place, of, span)
            }
            ExprKind::Call { fun, args, .. } => match self.mut_call(*fun, args, span)? {
                Some(place) => Ok(place),
                None => no(span, "a `&mut` that a function returns"),
            },
            ExprKind::Match { match_source: rustc_hir::MatchSource::Normal, .. } | ExprKind::If { .. } => {
                if let ExprKind::Match { scrutinee, arms, .. } = &self.thir.clone()[inner].kind
                    && let Ok((lines, Some(place))) = self.buffer(|cx| cx.only_arm(*scrutinee, arms, span))
                {
                    self.out.extend(lines);
                    return Ok(place);
                }
                if self.is_number_choice(inner) && self.trial(|cx| cx.landed_place(inner)).is_err() {
                    return self.choice_place(inner);
                }
                self.landed_place(inner)
            }
            _ => no(span, "a `&mut` value of this form"),
        }
    }

    fn val_block_place(&mut self, e: ExprId) -> R<String> {
        let thir = self.thir.clone();
        let ExprKind::Block { block } = &thir[e].kind else { unreachable!() };
        let b = &thir[*block];
        self.statements(&b.stmts, b.span)?;
        match b.expr {
            Some(e) => self.mut_place(e),
            None => no(b.span, "a block without a value"),
        }
    }

    // Calls

    /// An argument for a parameter of type `t`.
    pub fn arg(&mut self, e: ExprId, t: Ty<'tcx>) -> R<String> {
        let span = self.span(e);
        if t.ref_mutability() == Some(ty::Mutability::Mut) {
            if self.tr.is_callable(t) {
                return self.closure_arg(e);
            }
            let place = self.mut_place(e)?;
            let place = if self.is_path(&place) || place.contains('[') {
                place
            } else {
                return no(span, "a `&mut` to a temporary");
            };
            if t.builtin_deref(true).unwrap().is_ref() {
                return Ok(place);
            }
            return Ok(format!("mut {place}"));
        }
        if self.tr.is_callable(t) {
            return self.closure_arg(e);
        }
        if self.tr.perhaps(t).is_some() {
            return match self.perhaps_value(e, "there")? {
                Some(name) => Ok(name),
                None => no(span, "this `Option<&mut T>` as an argument"),
            };
        }
        let mut text = self.val(e)?;
        if self.tr.is_copy(t)
            && let Some(name) = text.strip_prefix("move ")
        {
            // What was made for this place, but the function takes a copy.
            text = name.to_owned();
        }
        if t.is_ref() && t.peel_refs().is_slice() && text.starts_with("rs.unwrap(") {
            // Blood asks for an `Option` of a slice where one of a `Vec` is given.
            let of = self.listed_in(e);
            if self.tr.adt_is(of, "Vec") {
                let shown = self.tr.ty(of, span)?;
                return Ok(self.temp("list", &shown, &text));
            }
        }
        if !t.is_ref() && self.tr.owns_text(t) {
            // It is lent, and the result may be its text.
            text.truncate(text.strip_suffix(".clone()").map_or(text.len(), str::len));
        }
        if t.is_ref() && t.peel_refs().is_str() && text.starts_with("if ") && text.contains('"') {
            // The arms may be a literal and a view, which only a variable takes.
            return Ok(self.temp("text", "view str", &text));
        }
        let text = self.whole_list(text, t);
        let text = self.lent_cell(e, text, t)?;
        Ok(unsuffixed(&text))
    }

    fn closure_arg(&mut self, e: ExprId) -> R<String> {
        let clo = self.closure_of(e)?;
        self.closure_text(&clo, self.span(e))
    }

    /// Apply a closure that Blood runs elsewhere: a jump in it can't name a loop outside.
    pub fn apply_apart(&mut self, clo: &Clo<'tcx>, args: Vec<(String, Ty<'tcx>)>, span: Span) -> R<String> {
        let loops = std::mem::take(&mut self.loops);
        let refills = std::mem::take(&mut self.refills);
        // It counts those loops.
        let ahead = self.ahead.take();
        let output = self.closure_sig(clo, span)?.1;
        let done = self.within_closure(|cx| Ok((cx.apply(clo, args, span)?, output))).and_then(|text| {
            // They would be written after the closure, or never.
            let left = !self.refills.is_empty();
            if left { no(span, "a reference to a value that is put back after a closure") } else { Ok(text) }
        });
        self.loops = loops;
        self.refills = refills;
        self.ahead = ahead;
        done
    }

    /// A closure as a Blood closure, for a parameter of a Blood function.
    pub fn closure_text(&mut self, clo: &Clo<'tcx>, span: Span) -> R<String> {
        if let Clo::Param { name, .. } = clo {
            return Ok(name.clone());
        }
        if let Clo::Inline { def, .. } = clo {
            let home = self.tr.tcx.typeck_root_def_id(def.to_def_id());
            if self.tr.leads_to(def.to_def_id(), home, true) {
                return no(span, "a closure that calls the function that it is written in");
            }
        }
        let (inputs, output) = self.closure_sig(clo, span)?;
        let outside = self.names();
        let mut names = Vec::new();
        let mut args = Vec::new();
        for t in &inputs {
            let name = self.fresh("x");
            if let Some((inputs, output)) = self.tr.dyn_signature(self.tr.called_type(*t)) {
                names.push(self.tr.callable_param(&name, &inputs, output, span)?);
                args.push((name, *t));
                continue;
            }
            let (mode, shown) = self.param(*t, span)?;
            names.push(format!("{mode}{name}: {shown}"));
            args.push((name, *t));
        }
        let outside = std::mem::replace(&mut self.outside, outside);
        let made = self.buffer(|cx| cx.apply_apart(clo, args, span));
        self.outside = outside;
        let (mut lines, value) = made?;
        if !output.is_unit() || value != "()" {
            lines.push(if self.tr.gives_range(output) { format!("{value}.clone()") } else { value });
        }
        if inputs.is_empty() {
            if let [line] = &mut lines[..] {
                bare_literals(line);
            }
            return Ok(format!("{{ => {} }}", if lines.len() == 1 { lines[0].clone() } else { braces(&lines) }));
        }
        let body = if lines.len() == 1 && !lines[0].contains('\n') { lines[0].clone() } else { braces(&lines) };
        Ok(format!("{{ ({}) -> {} => {body} }}", names.join(", "), self.tr.given_type(output, span)?))
    }

    pub fn closure_sig(&mut self, clo: &Clo<'tcx>, span: Span) -> R<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        Ok(match clo {
            Clo::Runs { run, .. } => return self.closure_sig(run, span),
            Clo::Param { inputs, output, .. } => (inputs.clone(), *output),
            Clo::Item { def, args } => {
                let sig = self.tr.signature(*def, args);
                (sig.inputs().to_vec(), sig.output())
            }
            Clo::Inline { def, args, .. } => {
                let t = self.tr.tcx.type_of(*def).instantiate_identity().skip_norm_wip();
                let saved = std::mem::replace(&mut self.args, args);
                let clo = self.closure_type(t, String::new(), span);
                self.args = saved;
                let Clo::Param { inputs, output, .. } = clo? else { unreachable!() };
                (inputs, output)
            }
        })
    }

    pub fn closure_of(&mut self, e: ExprId) -> R<Clo<'tcx>> {
        let span = self.span(e);
        let inner = self.peel(e);
        match &self.thir.clone()[inner].kind {
            ExprKind::Closure(c) => {
                let mut env = self.vars.clone();
                // A `move` closure keeps the values of now.
                for (capture, upvar) in self.tr.tcx.closure_captures(c.closure_id).iter().zip(&c.upvars) {
                    let t = self.et(*upvar);
                    let root = capture.get_root_variable();
                    if let Some(name) = self.seen_through(capture, *upvar, inner)? {
                        env.insert(root, Var::Text(name));
                        continue;
                    }
                    if !capture.is_by_ref()
                        && !capture.place.projections.is_empty()
                        && self.tr.is_copy(t)
                        && !t.is_ref()
                        && self.is_mutable(root)
                        && (self.assigned_after(root, inner, true) || self.closure_changes(c.closure_id, root))
                    {
                        let whole = self.mono(capture.place.base_ty);
                        let known = self.vars.get(&root).cloned();
                        let Some(Var::Text(text)) = known.filter(|_| self.tr.is_copy(whole)) else {
                            return no(span, "a `move` closure with a part of a variable that changes");
                        };
                        let shown = self.tr.ty(whole, span)?;
                        let name = self.temp("kept", &shown, &text);
                        env.insert(root, Var::Text(name));
                        continue;
                    }
                    if !capture.is_by_ref() && self.assigned_after(root, inner, self.tr.is_copy(t)) {
                        let whole = capture.place.projections.is_empty();
                        let Some(Var::Text(text)) = env.get(&root).cloned().filter(|_| whole) else {
                            return no(span, "a `move` closure with a part of a variable that changes afterwards");
                        };
                        let shown = self.tr.ty(t, span)?;
                        let value = if t.is_ref() { text } else { self.passed(&text, t) };
                        let name = self.temp("kept", &shown, &value);
                        env.insert(root, Var::Text(name));
                        continue;
                    }
                    if !capture.is_by_ref()
                        && self.tr.is_copy(t)
                        && !t.is_ref()
                        && capture.place.projections.is_empty()
                        && let Some(Var::Text(text)) = env.get(&root).cloned()
                        && self.is_mutable(root)
                    {
                        let shown = self.tr.ty(t, span)?;
                        let name = self.temp("kept", &shown, &text);
                        env.insert(root, Var::Text(name));
                    }
                }
                Ok(Clo::Inline { def: c.closure_id, args: self.args, env: Rc::new(env) })
            }
            ExprKind::ZstLiteral { .. } => match self.et(inner).kind() {
                ty::FnDef(def, args) => Ok(Clo::Item { def: *def, args: args.no_bound_vars().unwrap() }),
                _ => no(span, "a function value"),
            },
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.closure_of(*arg),
            ExprKind::PointerCoercion { source, .. }
                if self.tr.dyn_signature(self.tr.called_type(self.et(inner))).is_some()
                    || matches!(self.et(*source).kind(), ty::Closure(..) | ty::FnDef(..)) =>
            {
                self.closure_of(*source)
            }
            ExprKind::PointerCoercion {
                source,
                cast:
                    ty::adjustment::PointerCoercion::ClosureFnPointer(_)
                    | ty::adjustment::PointerCoercion::ReifyFnPointer(_),
                ..
            } => self.closure_of(*source),
            ExprKind::Field { .. } if self.tr.field_function(self.et(inner)).is_some() => {
                // The struct that it is read from is no part of the value at hand.
                let read = self.sources.len();
                let token = self.place(inner)?;
                self.sources.truncate(read);
                self.function_of(&token, self.et(inner), span)
            }
            ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } => {
                self.function_or_return(*scrutinee, span)
            }
            ExprKind::VarRef { id } => self.pointer_var(inner, id.0, span),
            ExprKind::UpvarRef { var_hir_id, .. } => self.pointer_var(inner, var_hir_id.0, span),
            ExprKind::NamedConst { .. } => no(span, "a constant function"),
            _ => match self.et(inner).peel_refs().kind() {
                ty::FnDef(def, args) => Ok(Clo::Item { def: *def, args: args.no_bound_vars().unwrap() }),
                _ => {
                    let ExprKind::Call { fun, args, .. } = &self.thir.clone()[inner].kind else {
                        return no(span, "a computed function value");
                    };
                    if self.lends_box(*fun, args) {
                        return self.closure_of(args[0]);
                    }
                    if self.tr.called_type(self.et(inner)) != self.et(inner).peel_refs() && self.is_box_new(*fun) {
                        return self.closure_of(args[0]);
                    }
                    if let Some((clo, given)) = self.called(*fun, args, span)? {
                        return self.apply_with(&clo, given, span, |cx, body| cx.closure_tail(body));
                    }
                    let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return no(span, "a function value") };
                    let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
                    if !def.is_local() {
                        return no(span, "a closure from `std`");
                    }
                    self.expand_call(def, generic, args, span, |cx, body| cx.closure_tail(body))
                }
            },
        }
    }

    /// The closure at the end of a body.
    fn closure_tail(&mut self, e: ExprId) -> R<Clo<'tcx>> {
        let thir = self.thir.clone();
        let inner = self.peel(e);
        let ExprKind::Block { block } = &thir[inner].kind else { return self.closure_of(inner) };
        let b = &thir[*block];
        self.statements(&b.stmts, b.span)?;
        match b.expr {
            Some(e) => self.closure_tail(e),
            None => no(b.span, "a closure"),
        }
    }

    /// `f(x)` on a closure, which is `Fn::call(&f, (x,))`: the closure and its arguments.
    pub fn called(
        &mut self,
        fun: ExprId,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<(Clo<'tcx>, Vec<(String, Ty<'tcx>)>)>> {
        let ty::FnDef(def, _) = *self.et(fun).kind() else { return Ok(None) };
        if !self.tr.tcx.trait_of_assoc(def).is_some_and(|t| self.tr.tcx.is_fn_trait(t)) {
            return Ok(None);
        }
        if let Some(called) = self.stored_call(args[0], span)? {
            return Ok(Some(called));
        }
        let clo = self.closure_of(args[0])?;
        let tuple = self.peel(args[1]);
        let ExprKind::Tuple { fields } = &self.thir.clone()[tuple].kind else {
            return no(span, "a call with a tuple");
        };
        let inputs = self.closure_sig(&clo, span)?.0;
        let mut texts = self.operands_in_order(fields, |cx, i, e| match inputs[i] {
            t if cx.tr.is_callable(t) => cx.function_token(e),
            t if cx.tr.dyn_item(t.peel_refs()).is_some() => cx.iterator_token(e),
            t => cx.arg(e, t),
        })?;
        if !matches!(clo, Clo::Inline { .. }) {
            self.copied_beside(fields, &mut texts, &inputs);
        }
        let texts = texts.into_iter().map(|t| t.strip_prefix("mut ").map(str::to_owned).unwrap_or(t));
        let mut given: Vec<_> = texts.zip(inputs).collect();
        for (place, _) in given.iter_mut().filter(|(place, t)| crate::pats::is_mut_ref(*t) && place.ends_with(']')) {
            *place = self.checked_item(place)?;
        }
        Ok(Some((clo, given)))
    }

    pub fn is_mutable(&self, id: rustc_hir::HirId) -> bool {
        match self.tr.tcx.hir_node(id) {
            rustc_hir::Node::Pat(pat) => {
                matches!(pat.kind, rustc_hir::PatKind::Binding(rustc_hir::BindingMode(_, ty::Mutability::Mut), ..))
            }
            _ => true,
        }
    }

    pub fn closure_var(&mut self, id: rustc_hir::HirId, span: Span) -> R<Clo<'tcx>> {
        match self.vars.get(&id) {
            Some(Var::Closure(clo)) => Ok(clo.clone()),
            _ => no(span, "a function in a variable"),
        }
    }

    /// Call a closure with argument texts. The result is a text.
    pub fn apply(&mut self, clo: &Clo<'tcx>, mut args: Vec<(String, Ty<'tcx>)>, span: Span) -> R<String> {
        if !matches!(clo, Clo::Inline { .. }) {
            for (text, _) in &mut args {
                *text = self.function_text(text, span)?;
            }
        }
        // One that returns a reference out of a cell is written out here, as where it is called.
        let lent = match clo {
            Clo::Item { def, args: generic } if def.is_local() && self.tr.tcx.trait_of_assoc(*def).is_none() => {
                let sig = self.tr.signature(*def, generic);
                self.wants_expansion(*def, &sig)
                    && args.iter().all(|(_, t)| self.tr.dropped(*t) == crate::host::Dropped::Never)
            }
            _ => false,
        };
        match clo {
            Clo::Runs { .. } => no(span, "a run of a list as a value"),
            Clo::Param { name, .. } => {
                // Blood lends a slice parameter to a function that it doesn't know only as a part.
                let part = |a: &str, t: Ty<'tcx>| {
                    let list = t.ref_mutability() == Some(ty::Mutability::Mut) && t.peel_refs().is_slice();
                    list && self.params.iter().any(|(name, of)| name == a.trim_start_matches("mut ") && *of == t)
                };
                let given = |a: &str, t| format!("{}{}", self.passed(a, t), if part(a, t) { "[..]" } else { "" });
                let texts: Vec<_> = args.iter().map(|(a, t)| given(a, *t)).collect();
                Ok(format!("{name}({})", texts.join(", ")))
            }
            // Blood ties a part of a constant text to the turn of the loop when a function gives it back.
            Clo::Item { def, args: generic }
                if def.is_local()
                    && (lent
                        || self.tr.gives_static(*def) && self.passes_on_text(&self.tr.signature(*def, generic)))
                    && !self.tr.recurs(*def) =>
            {
                let (thir, body) = thir_of(self.tr, def.expect_local())?;
                let output = self.tr.signature(*def, generic).output();
                let returns = has_return(&thir);
                self.inside(thir, generic, HashMap::new(), |cx| {
                    let params: Vec<_> = cx.thir.params.iter().map(|p| p.pat.clone()).collect();
                    for (pat, (text, t)) in params.iter().zip(&args) {
                        if let Some(pat) = pat {
                            cx.bind(pat, text, *t)?;
                        }
                    }
                    cx.expanded(body, returns, output, span)
                })
            }
            Clo::Item { def, args: generic } => self.apply_item(*def, generic, args, span),
            Clo::Inline { def, args: generic, env } => {
                let (thir, body) = thir_of(self.tr, *def)?;
                let output = self.closure_sig(clo, span)?.1;
                let returns = has_return(&thir);
                let vars = (**env).clone();
                let generic = *generic;
                // Its body is code of the function that it is written in, which may call the
                // function that calls it here once more.
                let home = self.tr.tcx.typeck_root_def_id(def.to_def_id());
                let inner = self.expanding.iter().rposition(|&f| f == home).map_or(0, |i| i + 1);
                let left = self.expanding.split_off(inner);
                let done = self.inside(thir, generic, vars, |cx| {
                    let params: Vec<_> = cx.thir.params.iter().skip(1).map(|p| p.pat.clone()).collect();
                    for (pat, (text, t)) in params.iter().zip(&args) {
                        if let Some(pat) = pat {
                            if cx.drops && cx.tr.dropped(*t) != crate::host::Dropped::Never {
                                // Each way out of the body drops it.
                                cx.entering.push((pat.clone(), text.clone(), *t));
                                continue;
                            }
                            cx.bind(pat, text, *t)?;
                        }
                    }
                    cx.expanded(body, returns, output, span)
                });
                self.expanding.extend(left);
                done
            }
        }
    }

    /// A body in place of a call to it.
    pub fn expanded(&mut self, body: ExprId, returns: bool, output: Ty<'tcx>, span: Span) -> R<String> {
        if let (true, Some(look)) = (returns && self.entering.is_empty(), self.one_look(body)) {
            let tail = self.look_once(look, span)?;
            return self.expanded(tail, false, output, span);
        }
        self.made += 1;
        let id = self.made;
        let saved = self.returns.replace(id);
        let closure = std::mem::replace(&mut self.in_closure, true);
        let old = self.output.replace(output);
        let (open, held) = (self.refills.len(), self.held.len());
        let leaving = self.leaving.clone();
        let entering = std::mem::take(&mut self.entering);
        let enter = |cx: &mut Self| entering.iter().try_for_each(|(pat, text, t)| cx.bind(pat, text, *t));
        let done = if returns {
            let shown =
                if output.is_unit() || output.is_never() { Ok(None) } else { self.tr.ty(output, span).map(Some) };
            shown.and_then(|shown| {
                self.with_ahead(vec![Target::Return(id)], shown, |cx| {
                    enter(cx)?;
                    if output.is_unit() {
                        cx.discard(body)?;
                        cx.close(open, held, None)?;
                        cx.push("break");
                        return Ok(None);
                    }
                    let text = cx.val(body)?;
                    cx.leaves_with(id, &text);
                    if cx.tr.refers(output) && !cx.drops {
                        Ok(Some(text))
                    } else {
                        cx.close(open, held, Some((text, body)))
                    }
                })
            })
        } else if output.is_unit() {
            let done = enter(self).and_then(|()| self.discard(body));
            done.and_then(|()| self.close(open, held, None)).map(|_| "()".to_owned())
        } else if self.tr.refers(output) && !self.drops {
            self.val(body)
        } else {
            let done = enter(self).and_then(|()| self.val(body));
            done.and_then(|text| self.close(open, held, Some((text, body)))).map(Option::unwrap)
        };
        self.returns = saved;
        self.in_closure = closure;
        self.output = old;
        self.leaving = leaving;
        if let (Ok(text), true) = (&done, returns)
            && let Some(name) = self.left_with(id, text, output, span)?
        {
            return Ok(name);
        }
        // The arms may be a list and a slice.
        match done {
            Ok(text) if text.starts_with("match ") && output.is_ref() && output.peel_refs().is_slice() => {
                let shown = self.tr.ty(output, span)?;
                Ok(self.temp("found", &shown, &text))
            }
            // Blood takes the type of a bare variant from the variable.
            Ok(text)
                if text.starts_with("match ")
                    && ["=> .Some(", "=> .Ok(", "=> .Err("].iter().any(|v| text.contains(v))
                    && !self.tr.lends(output) =>
            {
                let shown = self.tr.ty(output, span)?;
                let name = self.temp("found", &shown, &text);
                Ok(self.passed(&name, output))
            }
            done => done,
        }
    }

    /// A copy of a variable, which may be a view of the value.
    pub fn is_in_closure(&self) -> bool {
        self.in_closure
    }

    pub fn is_view(&self, name: &str) -> bool {
        self.views.contains(name)
    }

    /// The text that stands for a variable, if it is no closure or iterator.
    pub fn var_text(&self, id: rustc_hir::HirId) -> Option<String> {
        match self.vars.get(&id) {
            Some(Var::Text(text)) => Some(text.clone()),
            _ => None,
        }
    }

    /// Blood takes the result of some functions for a view of the text they get, if that is a view.
    pub fn no_view(&self, s: String) -> String {
        let viewed = self.is_view(&s) || self.is_view(&format!("{s}: str")) || self.items.contains(&s);
        if viewed { format!("{s}.to_owned()") } else { s }
    }

    pub fn copy_of(&self, text: &str) -> String {
        format!(
            "{}.{}()",
            atom(text),
            if self.views.contains(text) || text.ends_with(".view()") { "to_owned" } else { "clone" }
        )
    }

    /// An argument text with the mode that its type asks for.
    pub fn passed(&self, text: &str, t: Ty<'tcx>) -> String {
        if t.ref_mutability() == Some(ty::Mutability::Mut) {
            if t.builtin_deref(true).unwrap().is_ref() {
                return text.to_owned();
            }
            format!("mut {}", text.trim_start_matches("mut "))
        } else if !self.tr.is_copy(t) && !t.is_ref() && self.is_path(text) {
            format!("move {text}")
        } else if (!t.is_ref() && self.tr.holds_view(t) || t.is_ref() && t.peel_refs().is_str()) && self.is_path(text) {
            // The pairs of a list may own what this is a view of.
            let whole = |t: Ty<'tcx>| t.is_ref() && t.peel_refs().is_adt() && !self.tr.adt_is(t.peel_refs(), "String");
            if let ty::Tuple(ts) = t.kind()
                && self.items.contains(text)
                && self.tr.is_copy(t)
                && ts.iter().any(whole)
            {
                let parts: Vec<_> =
                    ts.iter().enumerate().map(|(i, t)| self.passed(&format!("{text}.{i}"), t)).collect();
                return format!("({})", parts.join(", "));
            }
            // Blood lets a function keep only what the caller owns.
            if t.is_ref() { format!("{text}.clone()") } else { self.copy_of(text) }
        } else {
            text.to_owned()
        }
    }

    /// Resolve a trait method to the implementation for these types.
    pub fn resolve(&self, def: DefId, args: GenericArgsRef<'tcx>, span: Span) -> R<(DefId, GenericArgsRef<'tcx>)> {
        if !matches!(self.tr.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
            return Ok((def, args));
        }
        if let Some(of) = args.types().next()
            && of.is_ref()
            && let ty::Adt(adt, _) = of.peel_refs().kind()
            && (adt.did().is_local(), self.tr.tcx.item_name(def).as_str()) == (true, "as_ref")
            && self.std_name(def) == "AsRef::as_ref"
        {
            // That of `&T` only calls that of `T`, and a reference stands for what it refers to.
            let rest = args.iter().skip(1);
            let args = std::iter::once(of.peel_refs().into()).chain(rest);
            return self.resolve(def, self.tr.tcx.mk_args_from_iter(args), span);
        }
        match ty::Instance::try_resolve(self.tr.tcx, self.tr.env(), def, args) {
            Ok(Some(found)) => match found.def {
                ty::InstanceKind::Item(def) => Ok((def, found.args)),
                _ => Ok((def, args)),
            },
            _ => no(span, "an unresolved call"),
        }
    }

    fn call(&mut self, e: ExprId, fun: ExprId, args: &[ExprId]) -> R<String> {
        let span = self.span(e);
        let ty::FnDef(def, generic) = *self.et(fun).kind() else {
            return self.call_pointer(fun, args, span);
        };
        let generic = generic.no_bound_vars().unwrap();
        if let Some(text) = self.spread_call(e, args)? {
            return Ok(text);
        }
        if let Some((clo, mut given)) = self.called(fun, args, span)? {
            // Rust reads the item of a list even for a parameter without a name, after what stands before it.
            let plain = |cx: &Self, t: Ty<'tcx>| cx.tr.is_copy(t) && !t.is_ref();
            let last = given.iter().rposition(|(text, t)| plain(self, *t) && text.contains('['));
            if let (Clo::Inline { .. }, Some(last)) = (&clo, last) {
                for (text, t) in &mut given[..=last] {
                    if plain(self, *t) {
                        *text = self.hold(text, *t, "given", span)?;
                    } else if text.contains('(') {
                        return no(span, "a call before an item of a list as arguments of a closure");
                    }
                }
            }
            return self.apply(&clo, given, span);
        }
        if let Some(text) = self.ask_carried(e, args, span)? {
            return Ok(text);
        }
        if self.tr.tcx.is_constructor(def) {
            return no(span, "a constructor call");
        }
        if self.tr.tcx.item_name(def).as_str() == "get_or_init"
            && let Some(rows) = self.built_rows(args, span)?
        {
            return Ok(rows);
        }
        let (found, found_args) = self.resolve(def, generic, span)?;
        if self.tr.tcx.trait_of_assoc(found).is_some()
            && found_args.types().next().is_some_and(|t| self.tr.is_object(t))
        {
            return self.object_call(found, found_args, args, span);
        }
        let forwards =
            Some(def) == self.tr.tcx.lang_items().next_fn() && self.tr.two_ways(generic.type_at(0)).is_some();
        if found.is_local() && !self.derived(found) && !forwards {
            if let [cell] = args
                && matches!(self.std_name(found).as_str(), "Deref::deref" | "Lazy::force")
                && let Some(value) = self.lazy_static(*cell, span)?
            {
                return Ok(value);
            }
            return self.with_payloads(e, args, |cx| cx.call_local(found, found_args, args, span));
        }
        let outer = std::mem::take(&mut self.takes_payloads);
        let done = self.std_call(e, def, generic, args);
        self.takes_payloads = outer;
        done
    }

    /// Whether a method was written by `#[derive]` and Blood derives it too.
    fn derived(&self, def: DefId) -> bool {
        let Some(parent) = self.tr.tcx.opt_parent(def) else { return false };
        matches!(self.tr.tcx.def_kind(parent), DefKind::Impl { .. })
            && self.tr.tcx.is_automatically_derived(parent)
            && !matches!(self.tr.tcx.item_name(def).as_str(), "default")
    }

    pub fn call_local(&mut self, def: DefId, generic: GenericArgsRef<'tcx>, args: &[ExprId], span: Span) -> R<String> {
        if self.tr.tcx.item_name(def).as_str() == crate::merge::UNCLEAR {
            return no(span, "a function whose types rustc can't tell with all crates in one");
        }
        if let Some(text) = self.libm_call(def, args)? {
            return Ok(text);
        }
        if let Some(text) = self.storage_call(def, generic, args, span)? {
            return Ok(text);
        }
        if let Some(text) = self.seeded_call(def, generic, args, span)? {
            return Ok(text);
        }
        let sig = self.known_callables(self.tr.signature(def, generic), args);
        if sig.output().ref_mutability() == Some(ty::Mutability::Mut) {
            return no(span, "a `&mut` that a function returns");
        }
        if self.tr.lends(sig.output()) {
            return no(span, "a `&mut` inside a returned value");
        }
        let bound = !self.loops.is_empty() && self.tr.binds_view(&sig)
            // One that calls itself can't be written out, and Blood checks the view.
            || self.tr.captures_beside(&sig) && !self.tr.recurs(def);
        let made = self.tr.carries(sig.output());
        let bound = bound
            || self.tr.runs_thread(def, sig.inputs())
            || self.tr.lends_locked(def, generic)
            || self.tr.stores_given(&sig) && !self.tr.recurs(def);
        let bound = bound || self.wants_expansion(def, &sig) || self.picks_apart(def, &sig);
        let bound = bound
            || !self.tr.recurs(def)
                && (self.seems_lent(def, &sig, args, span)
                    || self.lends_piece(args, sig.inputs())
                    || self.tr.lists_tree(&sig)
                    || self.passes_static_text(def, &sig, args)
                    || self.only_builds(def, &sig)
                    || self.seems_stored(sig.inputs(), args)
                    || self.reads_for_result(def, &sig, args)
                    || !self.is_returned(span)
                        && self
                            .tr
                            .untied(def, &sig)
                            .iter()
                            .any(|&i| self.changed_after(args[i], args[args.len() - 1])));
        if self.expands(&sig) || self.tr.copies_text(def) || made || bound || self.lends_literal(&sig, args) {
            if self.tr.is_iterator(sig.output()) || matches!(sig.output().kind(), ty::Closure(..) | ty::FnDef(..)) {
                return no(span, "an iterator or closure as a value");
            }
            return self.expand_call(def, generic, args, span, |cx, body| {
                let output = sig.output();
                let returns = has_return(&cx.thir);
                cx.expanded(body, returns, output, span)
            });
        }
        let moves = self.tr.moves_lent(def);
        if moves && self.tr.recurs(def) {
            return no(span, "a function that calls itself and points a view in what it is lent further along");
        }
        if (moves || self.cuts_view(args, sig.inputs(), span)) && !self.tr.recurs(def) {
            let open = self.cutting.len();
            let only_fields = moves
                && def.as_local().is_some_and(|d| {
                    self.tr.tcx.thir_body(d).is_ok_and(|(thir, _)| self.tr.keeps_fields(&thir.borrow()))
                });
            if !only_fields {
                let roots: Vec<_> = args.iter().filter_map(|&a| self.root_text(a)).collect();
                self.cutting.extend(roots);
            }
            let output = sig.output();
            let done = self.expand_call(def, generic, args, span, |cx, body| {
                let returns = has_return(&cx.thir);
                cx.expanded(body, returns, output, span)
            });
            self.cutting.truncate(open);
            return done;
        }
        let name = self.tr.instance(def, generic);
        self.calls.insert(name.clone());
        let inputs = sig.inputs().to_vec();
        let written = self.out.len();
        let mut texts = self.operands_in_order(args, |cx, i, e| cx.struct_arg(e, inputs[i]))?;
        self.read_before_lent(&mut texts, &inputs, span)?;
        self.copied_beside(args, &mut texts, &inputs);
        for (i, text) in texts.iter_mut().enumerate() {
            if let Some(of) = self.tr.owned_option(def, &sig, i) {
                *text = self.owned_argument(text, of, span)?;
            }
            if self.copies_list(def, &inputs, i) {
                self.copied_list_argument(text, span)?;
            }
            if inputs[i].is_ref() && inputs[i].peel_refs().is_slice() && self.tr.lends_list(text) {
                text.push_str("[..]");
            }
        }
        let views = |t: Ty<'tcx>, cx: &Self| t.is_ref() || cx.tr.holds_view(t);
        // Blood takes a result that lives for ever for a view of what the function may change.
        let lasts = !self.tr.recurs(def)
            && self.tr.lasts(def)
            && args.iter().zip(&inputs).any(|(&e, t)| {
                if self.tr.apart(*t).is_some() {
                    return true;
                }
                // A value that was given away is this function's own.
                let own = |name: &String| {
                    let of = self.params.iter().find(|(given, _)| given == name).map(|(_, of)| *of);
                    of.is_none_or(|of| !of.is_ref() && !self.tr.is_copy(of) && !self.tr.holds_view(of))
                };
                let of = self.lent_from(e);
                let made_here = || self.root_type(of).is_some_and(|t| !t.is_ref());
                // So is what is made for the call, `&[]` too.
                let made = self.uncoerced(e);
                let temporary =
                    !self.is_place(made) && (self.et(made).is_array() || self.tr.adt_is(self.et(made), "Vec"));
                let temporary = temporary
                    && !matches!(self.thir[made].kind, ExprKind::Literal { .. } | ExprKind::NamedConst { .. });
                let empty = t.is_ref() && temporary;
                let given_away = |name: &String| self.params.iter().any(|(given, _)| given == name) && own(name);
                // It has other names in a function that is written out for the same reason.
                // A reference in a field, whose text is no copy, refers to something else than the value it is in.
                let elsewhere = match &self.thir[self.peel(of)].kind {
                    ExprKind::Field { lhs, name, variant_index } if self.et(of).is_ref() => {
                        let adt = self.et(*lhs).ty_adt_def();
                        adt.is_none_or(|adt| {
                            let field = &adt.variant(*variant_index).fields[*name];
                            !self.tr.owned_text(adt, field) && !self.tr.owned_list(adt, field)
                        })
                    }
                    _ => false,
                };
                empty
                    || t.is_ref() && (self.lasting && !elsewhere || self.root_text(of).as_ref().is_some_and(given_away))
                    || t.ref_mutability() == Some(ty::Mutability::Mut) && self.root_text(e).as_ref().is_some_and(own)
                    || t.is_ref() && made_here() && self.root_text(of).is_some_and(|n| own(&n) && !self.is_view(&n))
            });
        if (lasts || texts.iter().any(|t| t.starts_with("mut lent") || t.contains(", mut lent")))
            && views(sig.output(), self)
            && self.output.is_some_and(|t| views(t, self))
        {
            // Blood ties what comes out of the temporary to it, and it ends here.
            if self.tr.recurs(def) {
                return no(span, "views from a temporary that a call changes");
            }
            // The arguments are made again there.
            self.out.truncate(written);
            let output = sig.output();
            let lasting = self.lasting;
            self.lasting |= lasts;
            let done = self.expand_call(def, generic, args, span, |cx, body| {
                let returns = has_return(&cx.thir);
                cx.expanded(body, returns, output, span)
            });
            self.lasting = lasting;
            return done;
        }
        let stores = self.tr.stores_views(&inputs);
        for (i, (text, &t)) in texts.iter_mut().zip(&inputs).enumerate() {
            if stores && !is_literal(text) && self.tr.is_static_text(def, i) {
                *text = format!("rs.own_text({text})");
                continue;
            }
            if crate::exprs::is_name(text) && !self.is_param(text) && self.passes_by(def, args[i], i) {
                text.push_str(".clone()");
                continue;
            }
            if stores && self.tr.is_copy(t) && self.tr.holds_view(t) || self.tr.gives_back(t, sig.output()) {
                *text = self.passed(text, t);
            } else if self.tr.is_lent_whole(def, &sig, i) {
                *text = text.trim_start_matches("move ").to_owned();
            }
        }
        self.lent_beside(&mut texts);
        if let (Some(&e), Some(&t)) = (args.first(), inputs.first()) {
            // It was made here and is used once, so the other arguments can't see it.
            texts[0] = self.without_functions(e, std::mem::take(&mut texts[0]), t, span)?;
        }
        let mut texts = self.beside_args(texts, &inputs, span)?;
        if self.tr.asks_caller(def) {
            texts.push(self.called_from(span)?);
        }
        let made = format!("{name}({})", texts.join(", "));
        let lends_copy = inputs.iter().any(|t| !t.is_ref() && self.tr.owns_text(*t));
        if self.ahead.is_some() && lends_copy && sig.output().is_ref() && sig.output().peel_refs().is_str() {
            // The result may be the text of an argument that ends with the code written out here.
            return Ok(self.checked_text("str", "\"\"", &format!("rs.own_text({made})")));
        }
        Ok(made)
    }

    /// `f(&mut x, x.items()[0])`: Blood lends nothing that a function in another argument looks into.
    fn read_before_lent(&mut self, texts: &mut [String], inputs: &[Ty<'tcx>], span: Span) -> R<()> {
        let looks = |text: &String, texts: &[String]| {
            let lent = texts.iter().filter_map(|t| t.strip_prefix("mut "));
            !text.starts_with("mut ") && lent.into_iter().any(|x| text.contains(&format!("({x})")))
        };
        let Some(last) = texts.iter().rposition(|t| looks(t, texts)) else { return Ok(()) };
        for (text, &t) in texts.iter_mut().zip(inputs).take(last + 1) {
            let plain = is_literal(text) || self.is_path(text) || text.starts_with("mut ") || text.starts_with("move ");
            if !plain && self.tr.is_copy(t) && !t.is_ref() && !self.tr.is_callable(t) {
                let shown = self.tr.ty(t, span)?;
                *text = self.temp("first", &shown, text);
            }
        }
        Ok(())
    }

    /// Whether a function makes a text from numbers.
    fn passes_on_text(&self, sig: &ty::FnSig<'tcx>) -> bool {
        sig.output().is_ref() && sig.output().peel_refs().is_str() && sig.inputs().iter().all(|&t| self.tr.is_copy(t))
    }

    /// Whether a function takes or returns an iterator, and so has no Blood form.
    pub fn expands(&self, sig: &ty::FnSig<'tcx>) -> bool {
        self.tr.expands(sig)
    }

    /// Bind a function's parameters and run `f` on its body, in place of a call.
    pub fn expand_call<T>(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        span: Span,
        f: impl FnOnce(&mut Self, ExprId) -> R<T>,
    ) -> R<T> {
        if self.expanding.contains(&def) {
            return no(span, "a recursive function that takes an iterator");
        }
        let caller = if self.tr.asks_caller(def) { Some(self.called_from(span)?) } else { None };
        let (thir, body) = thir_of(self.tr, def.expect_local())?;
        let open = self.refills.len();
        let mut vars: Env<'tcx> = HashMap::new();
        for (param, &arg) in thir.params.iter().zip(args) {
            let Some(pat) = &param.pat else { continue };
            let outer = std::mem::take(&mut vars);
            // The argument belongs to the caller, the pattern to the callee.
            let before: HashSet<_> = self.vars.keys().copied().collect();
            let saved = self.vars.clone();
            if let (thir::PatKind::Binding { var, mode, subpattern: None, .. }, ExprKind::VarRef { id }) =
                (&pat.kind, &self.thir[self.referent(arg)].kind)
                && mode.1.is_not()
                && let Some(Var::Text(text)) = self.vars.get(&id.0)
                && self.fixed.contains(text)
                && (self.is_view(text) || !self.tr.map_lent.contains(&def))
            {
                let text = text.clone();
                self.vars.insert(var.0, Var::Text(text));
            } else if !self.pass_rows(pat, arg, &thir) {
                self.bind_expr(pat, arg)?;
            }
            vars = outer;
            for (id, var) in &self.vars {
                if !before.contains(id) || pat_binds(pat, *id) {
                    vars.insert(*id, var.clone());
                }
            }
            self.vars = saved;
        }
        self.expanding.push(def);
        let generic = self.tr.tcx.erase_and_anonymize_regions(generic);
        let sig = self.tr.signature(def, generic);
        let passes = self.passes_text || self.passes_static_text(def, &sig, args);
        let before = std::mem::replace(&mut self.passes_text, passes);
        // The function drops its parameters, the caller what it made for them.
        let done = self.none_left(open, true, span).and_then(|()| {
            let caller = caller.map(|text| (text, thir.clone()));
            let outer = std::mem::replace(&mut self.caller, caller);
            let done = self.inside(thir, generic, vars, |cx| f(cx, body));
            self.caller = outer;
            done
        });
        self.passes_text = before;
        self.expanding.pop();
        done
    }

    /// `rs.panic`, typed for the place where the value would go.
    pub fn panic(&mut self, message: &str) -> String {
        format!("rs.panic<{}>({message})", self.never)
    }

    pub fn output(&self) -> Option<Ty<'tcx>> {
        self.output
    }

    /// Whether this is the body of a function in place of a call to it.
    pub fn written_out(&self) -> bool {
        self.returns.is_some()
    }

    /// Whether `?` can be written as Blood's own.
    pub fn plain_question(&self) -> bool {
        self.returns.is_none() && !self.in_closure && !self.drops && self.refills.is_empty()
    }
}

/// The runtime's type for a 128-bit integer.
pub fn wide(t: Ty<'_>) -> &'static str {
    if matches!(t.kind(), ty::Int(_)) { "rs.I128" } else { "rs.U128" }
}

fn pat_binds(pat: &thir::Pat<'_>, id: rustc_hir::HirId) -> bool {
    let mut found = false;
    pat.walk_always(|p| {
        if let thir::PatKind::Binding { var, .. } = &p.kind {
            found |= var.0 == id;
        }
    });
    found
}

pub fn has_return(thir: &Thir<'_>) -> bool {
    thir.exprs.iter().any(|e| matches!(e.kind, ExprKind::Return { .. }))
}

fn range_end(text: &str) -> String {
    if text.is_empty() { String::new() } else { atom(text) }
}

/// The parts of a tuple that is written out.
pub fn split_tuple(text: &str) -> Option<Vec<String>> {
    let inner = in_parentheses(text)?;
    let (mut parts, mut start, mut depth, mut quoted) = (Vec::new(), 0, 0i32, false);
    let mut chars = inner.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' if quoted => {
                chars.next();
            }
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
            }
            ',' if !quoted && depth == 0 => {
                parts.push(inner[start..i].trim().to_owned());
                start = i + 1;
            }
            _ => {}
        }
    }
    if parts.is_empty() {
        return None;
    }
    parts.push(inner[start..].trim().to_owned());
    Some(parts)
}

/// A struct literal needs parentheses beside an operator.
fn wrapped(text: &str) -> String {
    if text.ends_with('}') { format!("({text})") } else { atom(text) }
}

pub fn bytes_text(bytes: &[u8]) -> String {
    let mut out = String::from("b\"");
    for &b in bytes {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            32..=126 => out.push(b as char),
            _ => out.push_str(&format!("\\x{b:02x}")),
        }
    }
    out.push('"');
    out
}

/// Whether a pattern binds a `&mut` into what it matches.
fn lends_mut(pat: &thir::Pat<'_>) -> bool {
    let mut found = false;
    pat.walk_always(|p| {
        if let thir::PatKind::Binding { mode, .. } = &p.kind {
            found |= matches!(mode.0, rustc_ast::ByRef::Yes(_, ty::Mutability::Mut));
        }
    });
    found
}
