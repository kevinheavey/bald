//! Cells that are filled once with a value that holds references.
//!
//! A local cell that only its own function looks at is an `Option`. A box of `std.hot` takes no
//! views, so any other cell has a copy that owns what the references refer to, and each look at it
//! copies the value back, with references into what is held.
use crate::exprs::{Cx, Var, braces};
use crate::once::words;
use crate::tr::{FnOut, R, Tr, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, StmtId, StmtKind, Thir};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

/// What a value with other values in it is.
#[derive(PartialEq)]
enum Kind {
    Option,
    Result,
    List,
    Map,
    Set,
}

impl<'tcx> Tr<'tcx> {
    /// Whether the value of a cell needs a copy that owns what it refers to.
    pub fn owns_copy(&self, inner: Ty<'tcx>) -> bool {
        self.refers(inner)
    }

    /// What a box holds of a value.
    pub fn boxed_kind(&mut self, inner: Ty<'tcx>, span: Span) -> R<String> {
        if !self.owns_copy(inner) {
            return self.ty(inner, span);
        }
        let refused =
            |why| no(span, format!("a cell that is filled once with a value that holds references{why}: `{inner}`"));
        if let Some(why) = self.unheld(inner) {
            return refused(why);
        }
        let mut calls = BTreeSet::new();
        let shown = self.owned(inner, span).and_then(|shown| {
            self.copied("x", inner, true, &mut calls, span)?;
            self.copied("x", inner, false, &mut calls, span)?;
            Ok(shown)
        });
        shown.or_else(|_| refused(""))
    }

    /// The item type and length of a small array.
    pub fn few_items(&self, t: Ty<'tcx>) -> Option<(Ty<'tcx>, u64)> {
        let ty::Array(item, n) = *t.kind() else { return None };
        n.try_to_target_usize(self.tcx).filter(|&n| n <= 8).map(|n| (item, n))
    }

    /// Why no box can hold a value with references.
    pub fn unheld(&self, inner: Ty<'tcx>) -> Option<&'static str> {
        let cell = |t: Ty<'tcx>| self.holds_cell(t, &mut Default::default());
        if inner.walk().filter_map(|a| a.as_type()).any(cell) {
            return Some(" and a cell");
        }
        // Blood's `Box`, which `rs.Arc` has, takes no views.
        let shared = |t: Ty<'tcx>| self.shared_of(t).is_some_and(|of| self.refers(of));
        if inner.walk().filter_map(|a| a.as_type()).any(shared) {
            return Some(", in an `Arc` or `Rc`");
        }
        // It returns no list of lists of views from a function.
        let nests = match self.few_items(inner) {
            // Each is copied where the array is.
            Some((item, _)) => self.nests_views(item, false),
            None => self.nests_views(inner, false),
        };
        nests.then_some(", in lists of lists")
    }

    fn nests_views(&self, t: Ty<'tcx>, inside: bool) -> bool {
        if !self.refers(t) {
            return false;
        }
        match t.kind() {
            ty::Ref(_, t, _) => self.nests_views(*t, inside),
            ty::Slice(item) | ty::Array(item, _) => self.refers(*item) && inside || self.nests_views(*item, true),
            ty::Tuple(ts) => ts.iter().any(|t| self.nests_views(t, inside)),
            ty::Adt(def, args) if def.did().is_local() => self.kept_fields(*def).any(|f| {
                let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                of != t && self.nests_views(of, inside)
            }),
            ty::Adt(_, args) => {
                let list = !["Option", "Result", "Arc", "Rc", "Box"].iter().any(|n| self.adt_is(t, n));
                list && inside || args.types().any(|t| self.nests_views(t, inside || list))
            }
            _ => false,
        }
    }

    /// Whether this is a `Copy` struct with references, so that a copy for a reference to one is small.
    pub fn is_record(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if def.is_struct() && self.container(t).is_none())
            && self.is_copy(t)
            && self.refers(t)
    }

    /// The type that owns what a `t` refers to.
    pub fn owned(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        if t.is_ref() && self.is_record(t.peel_refs()) {
            return self.owned(t.peel_refs(), span);
        }
        if !self.refers(t) {
            return self.ty(t, span);
        }
        if let ty::Tuple(ts) = t.kind() {
            let ts = ts.iter().map(|t| self.owned(t, span)).collect::<R<Vec<_>>>()?;
            return Ok(format!("({})", ts.join(", ")));
        }
        if let Some((item, n)) = self.few_items(t) {
            return Ok(format!("[{}; {n}]", self.owned(item, span)?));
        }
        let Some((kind, items)) = self.container(t) else { return self.kept(t, span) };
        let items = items.into_iter().map(|t| self.owned(t, span)).collect::<R<Vec<_>>>()?.join(", ");
        Ok(match kind {
            Kind::Option => format!("Option<{items}>"),
            Kind::Result => format!("Result<{items}>"),
            Kind::List => format!("Vec<{items}>"),
            Kind::Map => format!("std.Map<{items}>"),
            Kind::Set => format!("std.Set<{items}>"),
        })
    }

    fn container(&self, t: Ty<'tcx>) -> Option<(Kind, Vec<Ty<'tcx>>)> {
        let ty::Adt(def, args) = t.kind() else { return None };
        if def.did().is_local() {
            return None;
        }
        let first = args.types().next()?;
        // Blood has another table for these keys.
        let plain = |t: Ty<'tcx>| self.text_key(t).is_none() && !self.is_array_key(t);
        Some(match self.path(def.did()).as_str() {
            "std::option::Option" => (Kind::Option, vec![first]),
            "std::result::Result" => (Kind::Result, vec![first, args.type_at(1)]),
            "std::vec::Vec" => (Kind::List, vec![first]),
            "std::boxed::Box" if let ty::Slice(item) = first.kind() => (Kind::List, vec![*item]),
            "std::collections::HashMap" | "hashbrown::HashMap" if plain(first) => {
                (Kind::Map, vec![first, args.type_at(1)])
            }
            "std::collections::HashSet" | "hashbrown::HashSet" if plain(first) => (Kind::Set, vec![first]),
            _ => return None,
        })
    }

    /// The function that copies a container to the one that owns, or back.
    pub fn container_copy(&mut self, t: Ty<'tcx>, keep: bool, span: Span) -> R<Option<String>> {
        let Some((kind, items)) = self.container(t) else { return Ok(None) };
        let word = if keep { "keep" } else { "lend" };
        let key = format!("{word} {}", self.tcx.erase_and_anonymize_regions(t));
        if let Some(name) = self.known_helper(&key) {
            return if self.failed.contains(&name) { no(span, format!("copying `{t}`")) } else { Ok(Some(name)) };
        }
        let (own, lent) = (self.owned(t, span)?, self.ty(t, span)?);
        let (from, to) = if keep { (lent, own) } else { (own, lent) };
        let (mut shown, mut kinds) = (Vec::new(), Vec::new());
        for &item in &items {
            kinds.push(self.owned(item, span)?);
            shown.push(if keep { self.owned(item, span)? } else { self.ty(item, span)? });
        }
        let refer: Vec<bool> = items.iter().map(|&t| self.refers(t)).collect();
        let name = format!("{word}_{}", self.short(t));
        self.helper(key, name, |tr, name| {
            let mut calls = BTreeSet::new();
            let records: Vec<bool> = items.iter().map(|t| tr.is_record(t.peel_refs())).collect();
            let passed = |i: usize, name: &str| {
                let view = items[i].is_ref() && !records[i];
                if keep || !view && !items[i].is_scalar() { format!("move {name}") } else { name.to_owned() }
            };
            // Each reference to such a record is one to a row, which needs a place.
            let at = usize::from(kind == Kind::Map);
            let rows = if !keep && matches!(kind, Kind::List | Kind::Map) && items[at].is_ref() && records[at] && shown[at].starts_with("view ") {
                Some(tr.lent_rows(name, &from, items[at].peel_refs(), kind == Kind::Map, span)?)
            } else {
                None
            };
            let needs = rows.iter().map(|_| crate::arena::ARENA).collect();
            let mut more: Vec<String> = rows.iter().cloned().collect();
            let row = rows.as_ref().map(|_| tr.ty(items[at].peel_refs(), span)).transpose()?;
            let mut copy = |x: &str, i: usize| tr.copied(x, items[i], keep, &mut calls, span);
            let body = match kind {
                Kind::List if let Some(rows) = &rows => {
                    let of = row.as_ref().unwrap();
                    format!("if x.len() == 0 {{ return [] }}\nrs.row_views<{of}>({rows}(x))")
                }
                Kind::Map if let Some(rows) = &rows => {
                    let (of, over) = (row.as_ref().unwrap(), format!("{name}_over"));
                    let body = format!(
                        "let made: {to} = std.Map.new()\nlet keys = std.Map.keys_view(x)\nfor i in 0..keys.len() {{\nlet key: {} = {}\nlet row: view {of} = rows[i]\nlet _ = std.Map.put(mut made, {}, move row)\n}}\nmove made",
                        shown[0],
                        copy("keys[i]", 0)?,
                        passed(0, "key")
                    );
                    let head = format!("fn {name}_over(x: {from}, rows: [{of}])");
                    let result = format!(" -> {to} from {{ x, rows }}");
                    let used = std::mem::take(&mut calls);
                    let over = tr.helper(format!("over {name}"), over, |_, helper| {
                        Ok(FnOut {
                            name: helper.to_owned(),
                            head: head.replacen(&format!("{name}_over"), helper, 1),
                            result,
                            body: format!("{{\n{body}\n}}"),
                            calls: used,
                            needs: BTreeSet::new(),
                        })
                    })?;
                    more.push(over.clone());
                    format!("if std.Map.len(x) == 0 {{ return std.Map.new() }}\n{over}(x, {rows}(x))")
                }
                Kind::Result if keep => format!(
                    "match x {{\n.Ok(v) => .Ok({})\n.Err(e) => .Err({})\n}}",
                    copy("v", 0)?,
                    copy("e", 1)?
                ),
                Kind::Result => {
                    let (good, bad) = (&kinds[0], &kinds[1]);
                    // The side at the end is one with references.
                    let last = usize::from(!refer[0]);
                    let side = ["Ok", "Err"];
                    let lines = |i: usize, copy: &mut dyn FnMut(&str, usize) -> R<String>| -> R<[String; 2]> {
                        let look = ["good_of", "error_of"][i];
                        let own = format!("let own: view {} = rs.{look}<{good}, {bad}>(x)\n", kinds[i]);
                        Ok([own, format!(".{}({})", side[i], copy("own", i)?)])
                    };
                    let first = 1 - last;
                    let start = if refer[first] {
                        let [own, value] = lines(first, &mut copy)?;
                        format!("if x is .{}(_) {{\n{own}return {value}\n}}\n", side[first])
                    } else {
                        format!("if x is .{0}(v) {{ return .{0}({1}) }}\n", side[first], copy("v", first)?)
                    };
                    let [own, value] = lines(last, &mut copy)?;
                    format!("{start}{own}{value}")
                }
                // Blood lets no view of what a pattern binds out of the function.
                Kind::Option if !keep => {
                    let own = inside(&from);
                    let mut given = format!(".Some({})", copy("own", 0)?);
                    // Blood takes such a table only from the function that has the rows as a parameter.
                    if let Some((text, functions)) = tr.over_rows(items[0], &shown[0], "own", span)? {
                        given = text;
                        calls = functions;
                    }
                    format!("if x is .None {{ return .None }}\nlet own: view {own} = rs.payload<{own}>(x)\n{given}")
                }
                Kind::Option => format!("match x {{\n.Some(v) => .Some({})\n.None => .None\n}}", copy("v", 0)?),
                Kind::List => format!(
                    "let made: {to} = []\nfor i in 0..x.len() {{\nlet item: {} = {}\nmade.push({})\n}}\nmove made",
                    shown[0],
                    copy("x[i]", 0)?,
                    passed(0, "item")
                ),
                Kind::Set => format!(
                    "let made: {to} = std.Set.new()\nlet items = std.Set.items_view(x)\nfor i in 0..items.len() {{\nlet item: {} = {}\nlet _ = std.Set.insert(mut made, {})\n}}\nmove made",
                    shown[0],
                    copy("items[i]", 0)?,
                    passed(0, "item")
                ),
                Kind::Map => format!(
                    "let made: {to} = std.Map.new()\nlet keys = std.Map.keys_view(x)\nlet values = std.Map.values_view(x)\nfor i in 0..keys.len() {{\nlet key: {} = {}\nlet value: {} = {}\nlet _ = std.Map.put(mut made, {}, {})\n}}\nmove made",
                    shown[0],
                    copy("keys[i]", 0)?,
                    shown[1],
                    copy("values[i]", 1)?,
                    passed(0, "key"),
                    passed(1, "value")
                ),
            };
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("pub fn {name}(x: {from})"),
                result: format!(" -> {to}"),
                body: format!("{{\n{body}\n}}"),
                calls: calls.into_iter().chain(more).collect(),
                needs,
            })
        })
        .map(Some)
    }

    /// `Some` of a list or map that is lent with rows, without the function that does both.
    fn over_rows(&mut self, t: Ty<'tcx>, shown: &str, x: &str, span: Span) -> R<Option<(String, BTreeSet<String>)>> {
        let Some((kind @ (Kind::List | Kind::Map), items)) = self.container(t) else { return Ok(None) };
        let Some(name) = self.container_copy(t, false, span)? else { return Ok(None) };
        let Some(rows) = self.known_helper(&format!("rows of {name}")) else { return Ok(None) };
        let mut functions = BTreeSet::from([rows.clone()]);
        let (empty, made) = if kind == Kind::Map {
            let over = self.known_helper(&format!("over {name}")).unwrap();
            functions.insert(over.clone());
            (format!("std.Map.len({x}) == 0 {{ return .Some(std.Map.new()) }}"), format!("{over}({x}, {rows}({x}))"))
        } else {
            let of = self.ty(items[0].peel_refs(), span)?;
            (format!("{x}.len() == 0 {{ return .Some([]) }}"), format!("rs.row_views<{of}>({rows}({x}))"))
        };
        Ok(Some((format!("if {empty}\nlet made: {shown} = {made}\n.Some(move made)"), functions)))
    }

    /// The function that lends the records of a list, or the values of a map, as rows that stay.
    /// They need one of their own: Blood ties views of rows that a variable has to that variable.
    fn lent_rows(&mut self, name: &str, from: &str, of: Ty<'tcx>, map: bool, span: Span) -> R<String> {
        let shown = self.ty(of, span)?;
        self.helper(format!("rows of {name}"), format!("{name}_rows"), |tr, helper| {
            let mut calls = BTreeSet::new();
            let (start, list) = if map { ("let own = std.Map.values_view(x)\n", "own") } else { ("", "x") };
            let mut row = |i: &str| tr.copied(&format!("{list}[{i}]"), of, false, &mut calls, span);
            let body = format!(
                "{{\n{start}let rows: [{shown}] = std.slice.new<{shown}>({list}.len(), {})\nfor i in 1..{list}.len() {{\nrows[i] = {}\n}}\nrows\n}}",
                row("0")?,
                row("i")?
            );
            Ok(FnOut {
                name: helper.to_owned(),
                head: format!("fn {helper}(x: {from})"),
                result: format!(" -> [{shown}]"),
                body,
                calls,
                needs: BTreeSet::from([crate::arena::ARENA]),
            })
        })
    }
}

/// `T` of the text `Option<T>`.
fn inside(shown: &str) -> &str {
    shown.split_once('<').unwrap().1.strip_suffix('>').unwrap()
}

/// The variable that an expression borrows or is.
fn variable(thir: &Thir<'_>, mut e: ExprId) -> Option<rustc_hir::HirId> {
    loop {
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => e = *value,
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => e = *arg,
            ExprKind::VarRef { id } => return Some(id.0),
            ExprKind::UpvarRef { var_hir_id, .. } => return Some(var_hir_id.0),
            _ => return None,
        }
    }
}

/// The variable and fields of a place.
pub fn path(thir: &Thir<'_>, e: ExprId) -> Option<(rustc_hir::HirId, Vec<usize>)> {
    match &thir[e].kind {
        ExprKind::Scope { value, .. } => path(thir, *value),
        ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => path(thir, *arg),
        ExprKind::Field { lhs, name, .. } => {
            let (var, mut fields) = path(thir, *lhs)?;
            fields.push(name.as_usize());
            Some((var, fields))
        }
        _ => variable(thir, e).map(|var| (var, Vec::new())),
    }
}

/// `if let Some(v) = cell.get() { return v; }`, statements, and an end that looks into the cell too.
pub struct Look {
    cell: ExprId,
    stmts: Vec<StmtId>,
    tail: ExprId,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The cell in `cell.get()`, or another of these methods.
    fn cell_in(&self, e: ExprId, methods: &[&str]) -> Option<ExprId> {
        let (name, args) = self.lookup_call(e)?;
        let (owner, method) = name.split_once("::")?;
        let found = matches!(owner, "OnceCell" | "OnceLock") && methods.contains(&method);
        found.then(|| args[0]).filter(|&cell| self.tr.boxed_once(self.et(cell).peel_refs()).is_some())
    }

    /// The body of a function that returns early what a cell has already. Blood ties a value that
    /// is taken out of the cell to both ways out, so this leaves by the end alone.
    pub fn one_look(&self, body: ExprId) -> Option<Look> {
        let thir = &self.thir;
        let ExprKind::Block { block } = &thir[self.peel(body)].kind else { return None };
        let (block, tail) = (&thir[*block], thir[*block].expr?);
        let (first, rest) = block.stmts.split_first()?;
        let StmtKind::Expr { expr, .. } = &thir[*first].kind else { return None };
        let ExprKind::If { cond, then, else_opt: None, .. } = &thir[self.peel(*expr)].kind else { return None };
        let ExprKind::Let { expr, pat } = &thir[self.peel(*cond)].kind else { return None };
        let cell = self.cell_in(*expr, &["get"])?;
        let PatKind::Variant { subpatterns, .. } = &pat.kind else { return None };
        let PatKind::Binding { var, subpattern: None, .. } = &subpatterns.first()?.pattern.kind else { return None };
        // `{ return v; }`
        let mut then = self.peel(*then);
        loop {
            then = self.peel(match &thir[then].kind {
                ExprKind::NeverToAny { source } => *source,
                ExprKind::Block { block } => match (&*thir[*block].stmts, thir[*block].expr) {
                    ([], Some(e)) => e,
                    ([only], None) => match &thir[*only].kind {
                        StmtKind::Expr { expr, .. } => *expr,
                        StmtKind::Let { .. } => return None,
                    },
                    _ => return None,
                },
                _ => break,
            });
        }
        let ExprKind::Return { value: Some(value) } = &thir[then].kind else { return None };
        let returns = thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Return { .. })).count();
        if variable(thir, *value) != Some(var.0) || returns != 1 {
            return None;
        }
        let mut end = self.peel(tail);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &thir[end].kind {
            end = self.peel(*arg);
        }
        let last = match self.lookup_call(end) {
            Some((name, args)) if matches!(name.as_str(), "Option::expect" | "Option::unwrap") => {
                self.cell_in(args[0], &["get"])?
            }
            _ if rest.is_empty() => self.cell_in(end, &["get_or_init"])?,
            _ => return None,
        };
        let place = path(thir, cell)?;
        let same = path(thir, last).as_ref() == Some(&place) && !self.is_mutable(place.0);
        same.then(|| Look { cell, stmts: rest.to_vec(), tail })
    }

    /// Run the statements if the cell is empty, and give the end.
    pub fn look_once(&mut self, look: Look, span: Span) -> R<ExprId> {
        if look.stmts.is_empty() {
            return Ok(look.tail);
        }
        let cell = self.cell_place(look.cell, span)?;
        let (lines, ()) = self.buffer(|cx| {
            let (open, held) = (cx.refills.len(), cx.held.len());
            cx.statements(&look.stmts, span)?;
            cx.close(open, held, None).map(|_| ())
        })?;
        let empty = match self.open_cells.contains(&cell) {
            true => format!("{cell} is .None"),
            false => format!("!rs.Once.is_full({cell})"),
        };
        self.push(format!("if {empty} {}", braces(&lines)));
        Ok(look.tail)
    }

    /// `let cell = OnceCell::new()`, if only the code here looks into it.
    pub fn bind_open_cell(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Binding { var, name, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let t = self.et(init);
        let Some(inner) = self.tr.once_of(t).filter(|&inner| self.tr.owns_copy(inner)) else { return Ok(false) };
        let made = self.lookup_call(init).is_some_and(|c| matches!(c.0.as_str(), "OnceCell::new" | "OnceLock::new"));
        let (mut all, mut known) = (0, 0);
        let mut look = |thir: &Thir<'tcx>| {
            for (id, e) in thir.exprs.iter_enumerated() {
                match &e.kind {
                    ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => {
                        all += usize::from(variable(thir, id) == Some(var.0));
                    }
                    ExprKind::Call { ty, args, .. } if let ty::FnDef(def, _) = *ty.kind() => {
                        let method = matches!(
                            self.std_name(def).as_str().split_once("::"),
                            Some(("OnceCell" | "OnceLock", "get" | "get_or_init" | "set"))
                        );
                        known += usize::from(method && variable(thir, args[0]) == Some(var.0));
                    }
                    // What a closure captures is no use of its own.
                    ExprKind::Closure(c) => {
                        known += c.upvars.iter().filter(|&&u| variable(thir, u) == Some(var.0)).count();
                    }
                    _ => {}
                }
            }
        };
        look(&self.thir);
        for e in &self.thir.exprs {
            if let ExprKind::Closure(c) = &e.kind {
                self.tr.each_body(c.closure_id.to_def_id(), &mut look);
            }
        }
        if !made || all != known {
            return Ok(false);
        }
        if self.tr.dropped(inner) != crate::host::Dropped::Never {
            return no(pat.span, format!("a cell that is filled once with a value that must be dropped: `{t}`"));
        }
        let shown = self.tr.ty(inner, pat.span)?;
        let cell = self.temp(name.as_str(), &format!("Option<{shown}>"), ".None");
        self.open_cells.insert(cell.clone());
        self.vars.insert(var.0, Var::Text(cell));
        Ok(true)
    }

    fn refer_type(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        self.tr.ty(Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t), span)
    }

    fn first_value(&mut self, cell: &str, clo: ExprId, span: Span) -> R<(Vec<String>, String)> {
        let clo = self.closure_of(clo)?;
        let (lines, value) = self.buffer(|cx| {
            let open = cx.refills.len();
            let value = cx.apply(&clo, Vec::new(), span)?;
            if cx.refills.len() > open {
                return no(span, "a cell filled with something that is taken out of a place");
            }
            Ok(value)
        })?;
        if lines.iter().chain([&value]).any(|l| words(l).any(|w| w == cell || w.starts_with(&format!("{cell}.")))) {
            return no(span, "a cell whose first value looks into it");
        }
        Ok((lines, value))
    }

    /// A method of a cell that is an `Option`.
    pub fn open_cell_call(
        &mut self,
        method: &str,
        cell: &str,
        args: &[ExprId],
        inner: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let shown = self.tr.ty(inner, span)?;
        let lent = self.refer_type(inner, span)?;
        Ok(match method {
            "get" => self.temp("found", &format!("Option<{lent}>"), &looked(&shown, cell)),
            "set" => {
                let value = self.val(args[0])?;
                let value = self.temp("value", &shown, &value);
                let set = self.temp("set", &format!("Result<(), {shown}>"), ".Ok(())");
                let given = self.passed(&value, inner);
                self.push(format!("if {cell} is .None {{ {cell} = .Some({given}) }} else {{ {set} = .Err({given}) }}"));
                format!("move {set}")
            }
            _ => {
                let mut lines = vec!["rs.never_set<()>()".to_owned()];
                if method != "wait" {
                    let value;
                    (lines, value) = self.first_value(cell, args[0], span)?;
                    lines.push(format!("{cell} = .Some({})", unsuffixed(&value)));
                }
                self.push(format!("if {cell} is .None {}", braces(&lines)));
                let found = self.temp("found", &lent, &format!("rs.payload<{shown}>({cell})"));
                self.fixed.insert(found.clone());
                found
            }
        })
    }

    /// The value for a box that takes no views.
    pub fn keep_value(&mut self, value: &str, inner: Ty<'tcx>, span: Span) -> R<String> {
        if !self.tr.owns_copy(inner) {
            return Ok(value.to_owned());
        }
        self.tr.boxed_kind(inner, span)?;
        let value = self.hold(value.trim_start_matches("move "), inner, "value", span)?;
        let mut calls = BTreeSet::new();
        let text = self.tr.copied(&value, inner, true, &mut calls, span)?;
        self.calls.extend(calls);
        Ok(text)
    }

    /// The value, from the copy in the place `x`.
    fn lend_value(&mut self, x: &str, inner: Ty<'tcx>, span: Span) -> R<String> {
        let mut calls = BTreeSet::new();
        let text = self.tr.copied(x, inner, false, &mut calls, span)?;
        self.calls.extend(calls);
        Ok(text)
    }

    /// `get` and the end of `get_or_init`, for a value that `held` has.
    pub fn lent_out(&mut self, held: &str, inner: Ty<'tcx>, sure: bool, span: Span) -> R<String> {
        let shown = self.tr.ty(inner, span)?;
        let kind = self.tr.boxed_kind(inner, span)?;
        let lent = self.refer_type(inner, span)?;
        if sure {
            let own = self.temp("own", &format!("view {kind}"), &self.view_held(held));
            let text = self.lend_value(&own, inner, span)?;
            let found = self.temp("found", &shown, &text);
            self.fixed.insert(found.clone());
            return Ok(found);
        }
        let value = self.copy_out(held, inner, span)?;
        Ok(self.temp("found", &format!("Option<{lent}>"), &looked(&shown, &value)))
    }

    /// The value that `held` may have, as an `Option` of it.
    pub fn copy_out(&mut self, held: &str, inner: Ty<'tcx>, span: Span) -> R<String> {
        let (shown, kind) = (self.tr.ty(inner, span)?, self.tr.boxed_kind(inner, span)?);
        let list = self.tr.container(inner).is_some_and(|(kind, _)| !matches!(kind, Kind::Option | Kind::Result));
        if list && self.beside(held).is_none() {
            // Blood lets no table with views of a name of the block out of it.
            let whole = Ty::new_option(self.tr.tcx, inner);
            let text = self.lend_value(&format!("{held}.value"), whole, span)?;
            return Ok(self.temp("lent", &format!("Option<{shown}>"), &text));
        }
        let value = self.temp("lent", &format!("Option<{shown}>"), ".None");
        let (mut lines, text) = self.buffer(|cx| {
            let own = cx.temp("own", &format!("view {kind}"), &cx.view_held(held));
            cx.lend_value(&own, inner, span)
        })?;
        lines.push(format!("{value} = .Some({text})"));
        let full = match self.beside(held) {
            Some(other) => format!("rs.Held.look_either({held}, {other}) is .Some(_)"),
            None => format!("{held}.value is .Some(_)"),
        };
        self.push(format!("if {full} {}", braces(&lines)));
        Ok(value)
    }

    /// `set` of a box that has a copy.
    pub fn set_copy(&mut self, cell: &str, value: &str, inner: Ty<'tcx>, span: Span) -> R<String> {
        let (shown, kind) = (self.tr.ty(inner, span)?, self.tr.boxed_kind(inner, span)?);
        let value = self.temp("value", &shown, value);
        let set = self.temp("set", &format!("Result<(), {shown}>"), ".Ok(())");
        let (mut lines, own) = self.buffer(|cx| cx.keep_value(&value, inner, span))?;
        lines.push(format!("rs.Once.fill<{kind}>({cell}, {own})"));
        let given = self.passed(&value, inner);
        self.push(format!("if rs.Once.is_full({cell}) {{ {set} = .Err({given}) }} else {}", braces(&lines)));
        Ok(format!("move {set}"))
    }
}

/// The `Option` of a view of what one in a place has. A view is its own.
fn looked(shown: &str, place: &str) -> String {
    if shown.starts_with("view ") { place.to_owned() } else { format!("rs.look<{shown}>({place})") }
}
