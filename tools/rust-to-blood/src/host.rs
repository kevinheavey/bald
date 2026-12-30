//! Open files, temporary files, processes and the rest of `std::env` and `std::io`.
//!
//! Dropping a file or a temporary directory does something, and Blood's owners
//! have no such code. So a variable that holds one is dropped by a call at each
//! exit of its block, and moving the value out leaves an empty one behind. The
//! `guards` module has the values that Bald's own code drops, and lists of all these.
use crate::exprs::{Cx, atom, is_literal};
use crate::guards::How;
use crate::iters::{Pipe, Src};
use crate::tr::{R, Tr, no};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::BorrowKind;
use rustc_middle::thir::{self, ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

/// Where the values are in a type whose drop does something.
#[derive(Clone, PartialEq)]
pub enum Dropped<'tcx> {
    Never,
    /// The type itself or fields of it: the path of each, and its type here.
    Fields(Vec<(String, How<'tcx>)>),
    /// Somewhere that a call after the block cannot name.
    Inside,
}

/// `Result` and `Option` methods that hand on such a value, and the ones that take it.
const HANDS_ON: [&str; 40] = [
    "BufWriter::new",
    "BufWriter::with_capacity",
    "Arc::new",
    "Arc::into_inner",
    "Arc::try_unwrap",
    "Rc::new",
    "Rc::into_inner",
    "Rc::try_unwrap",
    "bool::then_some",
    "Try::branch",
    "Result::unwrap",
    "Result::expect",
    "Result::unwrap_err",
    "Result::expect_err",
    "Result::map_err",
    "Result::ok",
    "Option::unwrap",
    "Option::expect",
    "Option::ok_or",
    "Option::ok_or_else",
    "Context::context",
    "Context::with_context",
    "mem::drop",
    "TempDir::close",
    "TempDir::keep",
    "NamedTempFile::into_temp_path",
    "TempPath::keep",
    "Mutex::into_inner",
    "Option::flatten",
    "Option::transpose",
    "Result::transpose",
    "Option::map",
    "Option::and_then",
    "Result::map",
    "Result::and_then",
    "Vec::push",
    "mem::replace",
    "slice::into_vec",
    "intrinsics::write_box_via_move",
    "boxed::box_assume_init_into_vec_unsafe",
];

/// The functions that get such a value as a `&mut` and drop nothing of it.
const LENT_TO: [&str; 24] = [
    "Option::take",
    "Option::replace",
    "Option::as_mut",
    "Option::as_deref_mut",
    "Option::get_or_insert",
    "Option::get_or_insert_with",
    "Vec::push",
    "Vec::pop",
    "Vec::remove",
    "Vec::swap_remove",
    "Vec::insert",
    "Vec::append",
    "Vec::reserve",
    "slice::iter_mut",
    "slice::first_mut",
    "slice::last_mut",
    "slice::get_mut",
    "slice::reverse",
    "slice::rotate_left",
    "slice::rotate_right",
    "slice::swap",
    "mem::swap",
    "mem::replace",
    "mem::take",
];

pub fn host_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "std::fs::File" => "rs.File",
        "tempfile::TempDir" => "rs.TempDir",
        "tempfile::NamedTempFile" => "rs.NamedTempFile",
        "tempfile::TempPath" => "rs.TempPath",
        "tempfile::PathPersistError" => "rs.PathPersistError",
        "std::io::SeekFrom" => "rs.SeekFrom",
        "std::io::Stderr" | "std::io::StderrLock" => "rs.Stderr",
        "std::io::Stdout" | "std::io::StdoutLock" => "rs.Stdout",
        "std::process::Command" => "rs.Command",
        "std::process::Output" => "rs.Output",
        "std::process::ExitStatus" => "rs.ExitStatus",
        "std::process::Stdio" => "rs.Stdio",
        "std::env::JoinPathsError" => "rs.JoinPathsError",
        "std::time::SystemTime" => "i64",
        "std::fs::FileTimes" => "rs.FileTimes",
        "std::time::SystemTimeError" => "rs.SystemTimeError",
        "std::fs::Permissions" => "u32",
        "std::fs::OpenOptions" => "rs.OpenOptions",
        _ => return None,
    })
}

/// The iterators of this module.
pub fn is_host_iterator(path: &str) -> bool {
    matches!(path, "std::env::ArgsOs" | "std::env::VarsOs" | "std::env::SplitPaths")
}

/// The types around the one that is looked at.
#[derive(Default)]
struct Around<'tcx> {
    types: Vec<Ty<'tcx>>,
    /// Whether one of them was met again.
    again: bool,
}

impl<'tcx> Tr<'tcx> {
    pub fn dropped(&self, t: Ty<'tcx>) -> Dropped<'tcx> {
        let how = self.dropped_in(t, &mut Around::default());
        if how != Dropped::Never {
            self.note_locks(t);
        }
        how
    }

    fn dropped_in(&self, t: Ty<'tcx>, around: &mut Around<'tcx>) -> Dropped<'tcx> {
        let any = |parts: Vec<Ty<'tcx>>, around: &mut Around<'tcx>| {
            if parts.into_iter().all(|t| self.dropped_in(t, around) == Dropped::Never) {
                Dropped::Never
            } else {
                Dropped::Inside
            }
        };
        // What drops the whole of an enum or a list, if anything in it is dropped.
        let whole = |parts: Vec<Ty<'tcx>>, how: How<'tcx>, around: &mut Around<'tcx>| {
            let parts: Vec<_> = parts.into_iter().map(|t| self.dropped_in(t, around)).collect();
            // Blood's lists and options of locks would have to be used up as well.
            let locks = |p: &Dropped| matches!(p, Dropped::Fields(f) if f.iter().any(|f| f.1 == How::Lock));
            if parts.contains(&Dropped::Inside) || parts.iter().any(locks) {
                Dropped::Inside
            } else if parts.iter().all(|p| *p == Dropped::Never) {
                Dropped::Never
            } else {
                Dropped::Fields(vec![(String::new(), how)])
            }
        };
        if !t.needs_drop(self.tcx, self.env()) && !self.owns_lock(t, &mut Vec::new()) {
            // An iterator over what is lent, too.
            return Dropped::Never;
        }
        match t.kind() {
            _ if self.cell_lock(t).is_some() || self.is_weak(t) => Dropped::Never,
            ty::Tuple(ts) => {
                let mut found = Vec::new();
                for (i, of) in ts.iter().enumerate() {
                    match self.dropped_in(of, around) {
                        Dropped::Never => {}
                        Dropped::Fields(parts) => {
                            found.extend(parts.into_iter().map(|(at, how)| (format!(".{i}{at}"), how)));
                        }
                        Dropped::Inside => return Dropped::Inside,
                    }
                }
                if found.is_empty() { Dropped::Never } else { Dropped::Fields(found) }
            }
            ty::Array(t, _) | ty::Slice(t) => any(vec![*t], around),
            ty::Adt(def, args) if def.did().is_local() => {
                // What only holds itself holds nothing.
                if around.types.contains(&t) {
                    around.again = true;
                    return Dropped::Never;
                }
                let outer = std::mem::take(&mut around.again);
                around.types.push(t);
                let field = |f: &ty::FieldDef| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                let mut found = Vec::new();
                if def.destructor(self.tcx).is_some() && !self.ends_unseen(*def) {
                    found.push((String::new(), How::Guard(t)));
                }
                let mut inside = false;
                if def.is_struct() {
                    for f in self.kept_fields(*def) {
                        match self.dropped_in(field(f), around) {
                            Dropped::Never => {}
                            Dropped::Fields(parts) => {
                                let name = crate::tr::field_name(f);
                                found.extend(parts.into_iter().map(|(at, how)| (format!(".{name}{at}"), how)));
                            }
                            Dropped::Inside => inside = true,
                        }
                    }
                } else {
                    match whole(def.all_fields().map(field).collect(), How::Variants(t), around) {
                        Dropped::Never => {}
                        Dropped::Fields(parts) => found.extend(parts),
                        Dropped::Inside => inside = true,
                    }
                }
                around.types.pop();
                // One that holds itself would need a function that calls itself.
                inside |= around.again && !found.is_empty();
                around.again |= outer;
                if inside {
                    Dropped::Inside
                } else if found.is_empty() {
                    Dropped::Never
                } else {
                    Dropped::Fields(found)
                }
            }
            ty::Adt(def, args) => match self.path(def.did()).as_str() {
                path @ ("std::fs::File" | "tempfile::TempDir" | "tempfile::NamedTempFile" | "tempfile::TempPath") => {
                    Dropped::Fields(vec![(String::new(), How::Host(host_type(path).unwrap()))])
                }
                _ if self.is_writer(t) => Dropped::Fields(vec![(String::new(), How::Host("rs.BufWriter"))]),
                // There is no such error on Unix.
                "tempfile::PathPersistError" => Dropped::Never,
                "std::marker::PhantomData" | "std::mem::ManuallyDrop" => Dropped::Never,
                "std::sync::Arc" | "std::rc::Rc" if self.shared_of(t).is_some() => {
                    self.dropped_in(args.type_at(0), around)
                }
                "std::sync::Mutex" if self.is_receiver_lock(t) => Dropped::Never,
                "std::sync::Mutex" if self.dropped_in(args.type_at(0), around) == Dropped::Never => {
                    Dropped::Fields(vec![(String::new(), How::Lock)])
                }
                "std::option::Option" | "std::vec::Vec" => {
                    // Blood's `replace` takes nothing with a view in it.
                    let how = if self.refers(args.type_at(0)) { How::Variants(t) } else { How::Emptied(t) };
                    whole(vec![args.type_at(0)], how, around)
                }
                "std::result::Result" => whole(args.types().collect(), How::Variants(t), around),
                _ => any(args.types().collect(), around),
            },
            _ => Dropped::Never,
        }
    }
}

/// The mark, among a function's calls, of one that makes a temporary file or directory.
const TEMPORARY: &str = "a temporary file";

impl Tr<'_> {
    /// A panic is a trap here, which drops nothing. Only the caller of
    /// `catch_unwind` could tell, so that refuses temporary files.
    pub fn check_trapped(&mut self) {
        for (span, calls) in std::mem::take(&mut self.trapped) {
            let mut seen = calls;
            loop {
                let more: Vec<String> =
                    self.fns.iter().filter(|f| seen.contains(&f.name)).flat_map(|f| f.calls.clone()).collect();
                let known = seen.len();
                seen.extend(more);
                if seen.len() == known {
                    break;
                }
            }
            if let Some(mark) =
                [TEMPORARY, crate::writers::BUFFER, crate::guards::GUARD].into_iter().find(|m| seen.contains(*m))
            {
                self.errors.push((span, format!("{mark} that a caught panic would drop")));
                let here = |f: &&crate::tr::FnOut| f.needs.contains("std.test.TrapChild") && f.calls.contains(mark);
                let names: Vec<_> = self.fns.iter().filter(here).map(|f| f.name.clone()).collect();
                self.failed.extend(names);
            }
        }
        self.fns.retain(|f| !self.failed.contains(&f.name));
        self.drop_failed();
    }

    pub fn uses(&self, service: &str) -> bool {
        self.fns.iter().any(|f| f.needs.contains(service))
    }

    /// The runtime, in which an `io::Error` holds what this package puts in errors.
    pub fn runtime(&self, text: &str) -> String {
        let mut text = text.to_owned();
        if self.uses("rs.Mode") {
            text.push_str(include_str!("../runtime/mode.blood"));
        }
        if self.uses(crate::place::PLACE) {
            text.push_str(include_str!("../runtime/place.blood"));
        }
        if self.uses(crate::libm::LIBM) {
            text.push_str(include_str!("../runtime/libm.blood"));
        }
        if self.demangles() {
            text.push_str(include_str!("../runtime/demangle.blood"));
        }
        if self.cause_name.is_empty() {
            return text;
        }
        text.replace("Link<Payload>", &format!("Link<{0}.{1}>", self.package, self.cause_name))
            .replace("cause: Payload", &format!("cause: {}.{}", self.package, self.cause_name))
    }
}

/// Whether a statement drops a value of this module.
pub fn is_drop(line: &str) -> bool {
    let Some((head, _)) = line.split_once("(mut ").or(line.split_once("(move ")) else { return false };
    line.starts_with(crate::locks::END)
        || head.ends_with(".drop")
        || head.split_once(".").map_or(head, |h| h.1).starts_with("drop_")
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The statements that drop what `name` holds, in Rust's order.
    pub fn drops(&mut self, name: &str, t: Ty<'tcx>, span: Span) -> R<Vec<String>> {
        let mut asks = crate::guards::Asks::default();
        let lines = self.tr.drop_lines(name, t, &mut asks, span)?;
        self.calls.extend(asks.0);
        self.needs.extend(asks.1);
        Ok(lines)
    }

    /// Drop a new variable at the end of the block, or at a jump out of it.
    pub fn drop_later(&mut self, name: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        let depth = self.depth();
        for line in self.drops(name, t, span)?.into_iter().rev() {
            self.refills.push((depth, line));
        }
        Ok(())
    }

    /// Refuse a body that is written out in its caller, and leaves something to be dropped after more
    /// of the caller. `given` allows the temporaries of the caller.
    pub fn none_left(&self, open: usize, given: bool, span: Span) -> R<()> {
        let late = self.refills.iter().skip(open).any(|(_, line)| {
            let of = line.split_once("(mut ").or(line.split_once("(move ")).map_or("", |r| r.1);
            let of = of.trim_end_matches(')').split('.').next().unwrap();
            is_drop(line) && !line.starts_with(crate::locks::END) && !(given && self.temporaries.contains(of))
        });
        if late {
            return no(span, "a value that is dropped before the function ends that is written out here");
        }
        Ok(())
    }

    /// The value of a place that is moved out, which leaves nothing to drop there.
    /// `e` is the use of the variable that the place is in, unless the translator made it.
    pub fn moved_out(&mut self, place: &str, t: Ty<'tcx>, e: Option<ExprId>, span: Span) -> R<Option<String>> {
        let Dropped::Fields(parts) = self.tr.dropped(t) else { return Ok(None) };
        if parts.iter().any(|p| !p.1.is_emptied()) {
            self.moved_for_good(place, t, e, span)?;
            return Ok(Some(format!("move {place}")));
        }
        self.left_empty(place, t, span).map(Some)
    }

    /// The value of a place, which has an empty one from then on.
    fn left_empty(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let Dropped::Fields(parts) = self.tr.dropped(t) else { return Ok(self.passed(place, t)) };
        if let [(at, how)] = &parts[..]
            && at.is_empty()
        {
            return Ok(match how {
                How::Host(kind) => format!("{kind}.take(mut {place})"),
                _ if self.tr.adt_is(t, "Vec") => format!("std.mem.replace(mut {place}, [])"),
                _ => format!("std.mem.replace(mut {place}, .None)"),
            });
        }
        if let ty::Tuple(ts) = t.kind() {
            let parts = ts.iter().enumerate().map(|(i, of)| self.left_empty(&format!("{place}.{i}"), of, span));
            return Ok(format!("({})", parts.collect::<R<Vec<_>>>()?.join(", ")));
        }
        let ty::Adt(def, args) = t.kind() else { return no(span, format!("moving a `{t}`")) };
        let mut fields = Vec::new();
        for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
            let of = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
            let at = format!("{place}.{}", crate::tr::field_name(field));
            fields.push((i, self.left_empty(&at, of, span)?));
        }
        self.tr.construct(t, rustc_abi::VariantIdx::from_usize(0), fields, span)
    }

    /// Refuse a body in which a value of this module gets to a place where nothing would drop it.
    /// `whole` is a function of its own, which drops its parameters.
    pub fn check_drops(&mut self, whole: bool) -> R<()> {
        let thir = self.thir.clone();
        for param in &thir.params {
            let t = self.mono(param.ty);
            let named =
                param.pat.as_ref().is_some_and(|p| matches!(p.kind, thir::PatKind::Binding { subpattern: None, .. }));
            let fine = named || whole && param.pat.as_ref().is_some_and(|p| crate::pats::irrefutable(p));
            if self.tr.dropped(t) != Dropped::Never && !(fine && matches!(self.tr.dropped(t), Dropped::Fields(_))) {
                return no(
                    param.ty_span.unwrap_or(self.span(thir.exprs.last_index().unwrap())),
                    format!("a parameter of type `{t}`, which must be dropped"),
                );
            }
        }
        for (e, expr) in thir.exprs.iter_enumerated() {
            let t = self.et(e);
            if matches!(expr.kind, ExprKind::Call { .. }) && self.tr.is_iterator(t) {
                let item = self.item_of(t);
                if self.tr.dropped(item) != Dropped::Never {
                    return no(self.span(e), format!("an iterator that makes values that must be dropped: `{item}`"));
                }
            }
        }
        let given = thir.params.iter().any(|p| self.tr.dropped(self.mono(p.ty)) != Dropped::Never);
        let left = self.values_left_out();
        if !given && !thir.exprs.indices().any(|e| !left.contains(&e) && self.tr.dropped(self.et(e)) != Dropped::Never)
        {
            return Ok(());
        }
        self.drops = true;
        self.note_uses();
        let of = |e: ExprId| self.tr.dropped(self.et(e));
        let holds = |e: ExprId| of(e) != Dropped::Never;
        // Variables hold these for as long as Rust does.
        let mut lent = HashSet::new();
        let mut kept = HashSet::new();
        let mut lists = HashSet::new();
        let mut lazy = Vec::new();
        let taken_by = |pat: &thir::Pat<'tcx>| self.takes_dropped(pat);
        // Operands come after what takes them.
        for (e, expr) in thir.exprs.iter_enumerated().rev() {
            if left.contains(&e) {
                continue;
            }
            let span = self.span(e);
            match &expr.kind {
                ExprKind::Call { fun, args, .. } => {
                    let ty::FnDef(def, _) = *self.et(*fun).kind() else { continue };
                    let name = self.std_name(def);
                    if name.ends_with("into_vec") || name.ends_with("into_vec_unsafe") {
                        lists.extend(self.vec_items(args[0], span));
                    }
                    for &a in args {
                        let fine = match of(a) {
                            Dropped::Never => true,
                            Dropped::Fields(_) if def.is_local() => true,
                            // An error that they drop would not be seen.
                            _ if self.tr.adt_is(self.et(a), "Result")
                                && matches!(self.et(a).kind(), ty::Adt(_, of) if self.tr.dropped(of.type_at(1)) != Dropped::Never) =>
                            {
                                false
                            }
                            _ => {
                                HANDS_ON.contains(&name.as_str()) || name == "Box::new" && self.tr.is_writer(self.et(a))
                            }
                        };
                        let lent = self.et(a);
                        let fine = fine
                            && (lent.ref_mutability() != Some(ty::Mutability::Mut)
                                || def.is_local()
                                || name.starts_with("Deref")
                                || name.starts_with("IndexMut")
                                || LENT_TO.contains(&name.as_str())
                                || match self.tr.dropped(lent.peel_refs()) {
                                    Dropped::Never => true,
                                    Dropped::Fields(f) => matches!(&f[0], (at, How::Host(_)) if at.is_empty()),
                                    Dropped::Inside => false,
                                });
                        if !fine {
                            return no(span, format!("`{name}` of `{}`, which must be dropped", self.et(a)));
                        }
                    }
                }
                ExprKind::Adt(adt) => {
                    let base = !matches!(adt.base, thir::AdtExprBase::None);
                    let fine = match of(e) {
                        Dropped::Never => true,
                        Dropped::Fields(_) => !base,
                        Dropped::Inside => false,
                    };
                    if !fine {
                        return no(span, "keeping a value that must be dropped here");
                    }
                }
                ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. }
                    if of(*scrutinee) != Dropped::Never => {}
                ExprKind::Match { scrutinee, arms, .. } if holds(*scrutinee) => {
                    let taken = arms.iter().any(|a| taken_by(&thir[*a].pattern));
                    let all = arms.iter().all(|a| thir[*a].guard.is_none() && self.takes_all(&thir[*a].pattern));
                    if taken && !all {
                        return no(span, "a pattern for a value that must be dropped");
                    }
                }
                ExprKind::Let { expr, .. } if !holds(*expr) => lazy.push(self.span(*expr)),
                ExprKind::Let { expr, pat } => {
                    let all = self.takes_all(pat) && self.leaves_none(pat);
                    if if taken_by(pat) { !all } else { !self.is_place(*expr) } {
                        return no(span, "a pattern for a value that must be dropped");
                    }
                }
                ExprKind::Closure(closure) if closure.upvars.iter().any(|&u| holds(u)) => {
                    return no(span, "a closure that owns a value that must be dropped");
                }
                ExprKind::Array { fields } if fields.iter().any(|&f| holds(f)) && !lists.contains(&e) => {
                    return no(span, "a list of values that must be dropped");
                }
                _ => {}
            }
        }
        for stmt in &thir.stmts {
            let thir::StmtKind::Let { pattern, initializer, else_block, .. } = &stmt.kind else { continue };
            if let (Some(_), Some(init)) = (else_block, initializer) {
                lazy.push(self.span(*init));
            }
            let t = self.mono(pattern.ty);
            let fine = match self.tr.dropped(t) {
                Dropped::Never => true,
                Dropped::Inside => false,
                Dropped::Fields(_) => {
                    let taken = self.takes_all(pattern) && self.leaves_none(pattern);
                    initializer.is_some() && (taken || else_block.is_none() && crate::pats::irrefutable(pattern))
                }
            };
            if !fine {
                return no(pattern.span, format!("a variable of type `{t}`, which must be dropped"));
            }
            // `let f = &File::open(p)?`: the variable owns the file.
            if let Some(init) = initializer {
                self.extended(*init, &mut kept);
            }
            if let Some(init) = initializer
                && let inner = self.peel(*init)
                && let ExprKind::Borrow { arg, borrow_kind } = &thir[inner].kind
                && !matches!(borrow_kind, BorrowKind::Mut { .. })
                && matches!(pattern.kind, thir::PatKind::Binding { subpattern: None, .. })
                && matches!(of(*arg), Dropped::Fields(_))
            {
                lent.insert(inner);
            }
        }
        for (e, expr) in thir.exprs.iter_enumerated() {
            let ExprKind::Borrow { arg, .. } = &expr.kind else { continue };
            if !holds(*arg) || self.is_place(*arg) {
                continue;
            }
            let span = self.span(e);
            if kept.contains(&e) && !lent.contains(&e) || lazy.iter().any(|l| l.contains(span)) {
                return no(span, "a temporary value that must be dropped here");
            }
        }
        Ok(())
    }

    /// The place of a file, temporary file or directory that a method is called on.
    pub fn owner(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let inner = self.peel(e);
        let mut arg = inner;
        while let ExprKind::Borrow { arg: of, .. } | ExprKind::Deref { arg: of } = &self.thir[arg].kind {
            arg = self.peel(*of);
        }
        let t = self.et(arg);
        if t.is_ref() || self.is_place(arg) {
            return self.place(arg);
        }
        if self.tr.dropped(t) != Dropped::Never {
            let value = self.val(arg)?;
            return self.temporary(&value, t, span);
        }
        let shown = self.tr.ty(t, span)?;
        let value = self.val(arg)?;
        let name = self.temp("opened", &shown, &value);
        Ok(name)
    }

    /// Drop the temporaries that a `let` made, as it ends, since there were `open` refills.
    pub fn end_let(&mut self, open: usize) {
        let mut kept = Vec::new();
        let mut ended = Vec::new();
        for refill in self.refills.split_off(open) {
            let of = refill.1.split_once("(mut ").or(refill.1.split_once("(move ")).map_or("", |r| r.1);
            let of = of.trim_end_matches(')');
            let of = of.split('.').next().unwrap();
            let guard = crate::locks::guard_in(&refill.1).is_some_and(|name| self.temporaries.contains(name));
            if guard || is_drop(&refill.1) && self.temporaries.contains(of) {
                ended.push(refill.1)
            } else {
                kept.push(refill)
            }
        }
        self.refills.extend(kept);
        for line in ended.into_iter().rev() {
            self.push(line);
        }
    }

    /// The bytes that are written: of a text, a list or an array.
    pub fn bytes_of(&mut self, e: ExprId) -> R<String> {
        let x = self.steady(e)?;
        let of = self.et(e).peel_refs();
        if of.is_str() || self.tr.adt_is(of, "String") {
            return Ok(format!("rs.bytes({x})"));
        }
        let whole = x.ends_with(']') && matches!(of.kind(), ty::Slice(_));
        Ok(if whole { x } else { format!("{}[..]", atom(&x)) })
    }

    /// The bytes of a name that is no reference, such as `OsString`, or is one.
    pub fn name_of(&mut self, e: ExprId) -> R<String> {
        let t = self.et(e);
        let x = if t.peel_refs().is_str() {
            self.view(e)?
        } else if self.is_place(e) || t.is_ref() {
            self.place(e)?
        } else {
            let value = self.val(e)?;
            self.hold(&value, t, "name", self.span(e))?
        };
        self.name_bytes(&x, t, self.span(e))
    }

    /// A method of `Command` that returns the same `&mut Command`: the place of the command.
    pub fn command_step(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if let Some(place) = self.options_step(name, args)? {
            return Ok(Some(place));
        }
        let Some(method) = name.strip_prefix("Command::") else { return Ok(None) };
        if !matches!(
            method,
            "arg" | "args" | "env" | "env_remove" | "env_clear" | "current_dir" | "stdin" | "stdout" | "stderr"
        ) {
            return Ok(None);
        }
        let place = self.mut_place(args[0])?;
        match method {
            "args" => {
                let pipe = self.into_pipe_any(args[1])?;
                let item = pipe.item;
                self.each(pipe, Vec::new(), None, "a", span, &mut |cx, a| {
                    let a = cx.hold(&a, item, "a", span)?;
                    let bytes = cx.name_bytes(&a, item, span)?;
                    cx.push(format!("rs.Command.arg(mut {place}, {bytes})"));
                    Ok(())
                })?;
            }
            "env_clear" => self.push(format!("rs.Command.env_clear(mut {place})")),
            "stdin" | "stdout" | "stderr" => {
                if !self.tr.adt_is(self.et(args[1]), "Stdio") {
                    return no(span, format!("`{name}` of `{}`", self.et(args[1])));
                }
                let x = self.val(args[1])?;
                self.push(format!("{place}.{method} = .Some({x})"));
            }
            _ => {
                let names = self.name_args(&args[1..], |cx, _, e| cx.name_of(e))?;
                self.push(format!("rs.Command.{method}(mut {place}, {})", names.join(", ")));
            }
        }
        Ok(Some(place))
    }

    /// `io::Error::new` and `io::Error::other` of a value.
    pub fn io_error(&mut self, kind: &str, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_dyn_error(t.peel_refs()) || t.boxed_ty().is_some() {
            return no(span, format!("an `io::Error` of `{t}`"));
        }
        let kind = if kind.starts_with('.') || self.is_path(kind) {
            kind.to_owned()
        } else {
            self.temp("kind", "rs.ErrorKind", kind)
        };
        let x = self.hold(x.trim_start_matches("move "), t, "cause", span)?;
        let debug = self.temp("shown", "str", "\"\"");
        self.show_plain("debug", &x, t, &debug, span)?;
        let (text, cause, tail) = self.error_parts(&x, t, span)?;
        Ok(format!("rs.IoError.new({kind}, move {debug}, {text}, {cause}, {tail})"))
    }

    /// `tempfile::Builder::new().prefix(..).tempdir_in(..)` and the like: what is made, the directory and the name's ends.
    fn temporary_built(
        &mut self,
        path: &str,
        method: &str,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<(&'static str, String)>> {
        let kind = match (path.strip_prefix("tempfile::Builder").and_then(|p| p.rsplit("::").next()), method) {
            (Some("tempdir" | "tempdir_in"), _) => "TempDir",
            (Some("tempfile" | "tempfile_in"), _) => "NamedTempFile",
            _ => return Ok(None),
        };
        let mut steps = Vec::new();
        let mut of = args[0];
        loop {
            while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[self.peel(of)].kind {
                of = *arg;
            }
            match self.lookup_call(of) {
                Some((name, _)) if name == "Builder::new" => break,
                Some((name, given)) if name == "Builder::prefix" || name == "Builder::suffix" => {
                    of = given[0];
                    steps.push((name == "Builder::prefix", given[1]));
                }
                _ => return no(span, "this `tempfile::Builder`"),
            }
        }
        steps.reverse();
        let mut asked: Vec<ExprId> = steps.iter().map(|s| s.1).collect();
        asked.extend(args.get(1));
        let mut texts = self.name_args(&asked, |cx, _, e| cx.name_of(e))?;
        let directory = if args.len() > 1 {
            texts.pop().unwrap()
        } else {
            self.needs.insert("std.sys.Env");
            "rs.PathBuf.view(rs.temp_dir())".into()
        };
        let part = |prefix: bool| steps.iter().rposition(|s| s.0 == prefix).map(|at| texts[at].clone());
        let (prefix, suffix) = (part(true), part(false));
        let texts = [directory, prefix.unwrap_or_else(|| "b\".tmp\"".into()), suffix.unwrap_or_else(|| "b\"\"".into())];
        Ok(Some((kind, texts.join(", "))))
    }

    pub fn host_call(&mut self, def: DefId, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let name = self.std_name(def);
        let path = self.tr.path(def);
        let of = args.first().map(|&a| self.et(a).peel_refs());
        let is = |cx: &Self, path: &str| matches!(of.map(|t| t.kind()), Some(ty::Adt(def, _)) if cx.tr.path(def.did()) == path);
        let (file, named) = (is(self, "std::fs::File"), is(self, "tempfile::NamedTempFile"));
        let (directory, only_path) = (is(self, "tempfile::TempDir"), is(self, "tempfile::TempPath"));
        let method = name.split_once("::").map_or(name.as_str(), |n| n.1).to_owned();
        if self.command_step(&name, args, span)?.is_some() {
            return Ok(Some("()".into()));
        }
        macro_rules! needs {
            ($text:expr, $($need:literal),+) => {{
                $(self.needs.insert($need);)+
                $text
            }};
        }
        if name == "mem::drop" && self.tr.dropped(self.et(args[0])) != Dropped::Never {
            self.drop_now(args[0])?;
            return Ok(Some("()".into()));
        }
        if let Some(text) = self.writer_call(&name, args, output, span)? {
            return Ok(Some(text));
        }
        if let Some(text) = self.system_call(&path, &name, args, span)? {
            return Ok(Some(text));
        }
        if let Some((kind, texts)) = self.temporary_built(&path, &method, args, span)? {
            self.calls.insert(TEMPORARY.into());
            return Ok(Some(needs!(format!("rs.{kind}.named_in({texts})"), "std.sys.Fs")));
        }
        // `fs::read(&path)` only asks for the name.
        if (file || named || directory || only_path) && !name.starts_with("fs::") {
            if name.starts_with("Deref") || name.starts_with("AsRef") {
                if file || !self.tr.is_unsized_name(output.peel_refs()) {
                    return no(span, format!("`{name}` of `{}`", of.unwrap()));
                }
                let x = self.owner(args[0])?;
                return Ok(Some(format!("rs.PathBuf.view({x}.path)")));
            }
            // `file.take(n)` is only read to its end.
            let handle = |x: &str| if named { format!("{x}.file") } else { x.to_owned() };
            return Ok(Some(match (method.as_str(), args.len()) {
                ("path", 1) if !file => {
                    let x = self.owner(args[0])?;
                    format!("rs.PathBuf.view({x}.path)")
                }
                ("as_file" | "as_file_mut", 1) if named => format!("{}.file", self.owner(args[0])?),
                ("into_temp_path", 1) if named => {
                    let x = self.val(args[0])?;
                    needs!(format!("rs.NamedTempFile.into_temp_path({x})"), "std.sys.Fs")
                }
                ("keep", 1) if directory || only_path => {
                    let kind = if directory { "TempDir" } else { "TempPath" };
                    format!("rs.{kind}.keep({})", self.val(args[0])?)
                }
                ("disable_cleanup", 2) if only_path => {
                    let x = self.mut_place(args[0])?;
                    let keep = self.val(args[1])?;
                    self.push(format!("{x}.keep = {keep}"));
                    "()".into()
                }
                ("close", 1) if directory => {
                    let x = self.val(args[0])?;
                    needs!(format!("rs.TempDir.close({x})"), "std.sys.Fs")
                }
                ("metadata", 1) if file => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.metadata({x})"), "std.sys.Fs")
                }
                ("try_clone", 1) if file => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.try_clone({x})"), "std.os.Libc")
                }
                ("lock", 1) if file => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.lock({x})"), "std.sys.Fs")
                }
                ("set_len", 2) if file => {
                    let x = self.owner(args[0])?;
                    let n = self.val(args[1])?;
                    needs!(format!("rs.File.set_len({x}, {n})"), "std.sys.Fs")
                }
                ("seek", 2) => {
                    let x = self.owner(args[0])?;
                    let to = self.val(args[1])?;
                    needs!(format!("rs.File.seek({}, {to})", handle(&x)), "std.os.Libc")
                }
                ("rewind", 1) => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.rewind({})", handle(&x)), "std.os.Libc")
                }
                ("stream_position", 1) => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.seek({}, .Current(0))", handle(&x)), "std.os.Libc")
                }
                ("read_to_end" | "read_to_string", 2) => {
                    let x = self.owner(args[0])?;
                    let into = self.mut_place(args[1])?;
                    needs!(format!("rs.File.{method}({}, mut {into}, std.u64.MAX)", handle(&x)), "std.sys.Fs")
                }
                ("read_exact", 2) => {
                    let x = self.owner(args[0])?;
                    let into = self.mut_place(args[1])?;
                    let into = if into.ends_with(']') { into } else { format!("{into}[..]") };
                    needs!(format!("rs.File.read_exact({}, mut {into})", handle(&x)), "std.sys.Fs")
                }
                ("write_all", 2) => {
                    let x = self.owner(args[0])?;
                    let bytes = self.bytes_of(args[1])?;
                    needs!(format!("rs.File.write_all({}, {bytes})", handle(&x)), "std.sys.Fs")
                }
                ("write_fmt", 2) => {
                    let x = self.owner(args[0])?;
                    let text = self.format_text(args[1])?;
                    needs!(format!("rs.File.write_all({}, rs.bytes({text}))", handle(&x)), "std.sys.Fs")
                }
                ("flush", 1) => {
                    self.owner(args[0])?;
                    ".Ok(())".into()
                }
                ("write_all_at", 3) if file => {
                    let x = self.owner(args[0])?;
                    let bytes = self.bytes_of(args[1])?;
                    let at = self.val(args[2])?;
                    needs!(format!("rs.File.write_all_at({x}, {bytes}, {at})"), "std.sys.Fs")
                }
                ("read_exact_at", 3) if file => {
                    let x = self.owner(args[0])?;
                    let into = self.mut_place(args[1])?;
                    let at = self.val(args[2])?;
                    let into = if into.ends_with(']') { into } else { format!("{into}[..]") };
                    needs!(format!("rs.File.read_exact_at({x}, mut {into}, {at})"), "std.sys.Fs")
                }
                _ if file => match self.more_of_a_file(&method, args)? {
                    Some(text) => text,
                    None => return no(span, format!("`{name}` of `{}`", of.unwrap())),
                },
                _ => return no(span, format!("`{name}` of `{}`", of.unwrap())),
            }));
        }
        if let Some(text) = self.time_call(&name, args, output, span)? {
            return Ok(Some(text));
        }
        Ok(Some(match name.as_str() {
            "Read::read_to_end" | "Read::read_to_string" => {
                // The file, or a `&File`, of `file.take(n)`.
                let mut taken = self.peel(args[0]);
                while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[taken].kind {
                    taken = self.peel(*arg);
                }
                let Some((inner, parts)) = self.lookup_call(taken) else { return Ok(None) };
                let source = parts.first().map(|&p| self.et(p).peel_refs());
                if inner != "Read::take" || !source.is_some_and(|t| self.tr.ty(t, span).is_ok_and(|t| t == "rs.File")) {
                    return no(span, format!("`{name}` of this"));
                }
                if self.tr.dropped(self.et(parts[0])) != Dropped::Never {
                    return no(span, "`take` of an owned file");
                }
                let x = self.owner(parts[0])?;
                let limit = self.val(parts[1])?;
                let limit = self.hold(&limit, self.tr.tcx.types.u64, "limit", span)?;
                let into = self.mut_place(args[1])?;
                let method = name.trim_start_matches("Read::");
                needs!(format!("rs.File.{method}({x}, mut {into}, {limit})"), "std.sys.Fs")
            }
            "File::open" | "File::create" | "File::create_new" => {
                let p = self.name_of(args[0])?;
                needs!(format!("rs.{name}({p})").replace("::", "."), "std.sys.Fs")
            }
            "tempdir" | "dir::tempdir" | "TempDir::new" if path.starts_with("tempfile::") => {
                self.calls.insert(TEMPORARY.into());
                needs!("rs.TempDir.new()".into(), "std.sys.Fs", "std.sys.Env")
            }
            "tempdir_in" | "dir::tempdir_in" | "TempDir::new_in" | "NamedTempFile::new_in"
                if path.starts_with("tempfile::") =>
            {
                let p = self.name_of(args[0])?;
                self.calls.insert(TEMPORARY.into());
                let kind = if name.starts_with("Named") { "NamedTempFile" } else { "TempDir" };
                needs!(format!("rs.{kind}.new_in({p})"), "std.sys.Fs")
            }
            "file::tempfile" | "tempfile" if path.starts_with("tempfile::") => {
                needs!("rs.unnamed_file()".into(), "std.sys.Fs", "std.sys.Env")
            }
            "NamedTempFile::new" => {
                self.calls.insert(TEMPORARY.into());
                needs!("rs.NamedTempFile.new()".into(), "std.sys.Fs", "std.sys.Env")
            }
            "Metadata::modified" => format!("rs.Metadata.modified({})", self.steady(args[0])?),
            "Metadata::permissions" => format!("{}.mode", atom(&self.steady(args[0])?)),
            "PermissionsExt::mode" => self.place(args[0])?,
            "DirEntry::metadata" => {
                needs!(format!("rs.DirEntry.metadata({})", self.steady(args[0])?), "std.sys.Fs")
            }
            "Path::canonicalize" | "fs::canonicalize" => {
                let p = self.name_of(args[0])?;
                needs!(format!("rs.Path.canonicalize({p})"), "std.sys.Fs")
            }
            "fs::rename" | "fs::symlink" => {
                let names = self.name_args(args, |cx, _, e| cx.name_of(e))?;
                needs!(format!("rs.{method}({})", names.join(", ")), "std.sys.Fs")
            }
            "env::current_exe" => needs!("rs.current_exe()".into(), "std.sys.Process"),
            "env::join_paths" => {
                let pipe = self.into_pipe_any(args[0])?;
                let item = pipe.item;
                let parts = self.temp("parts", "Vec<Vec<u8>>", "[]");
                self.each(pipe, Vec::new(), None, "part", span, &mut |cx, x| {
                    let x = cx.hold(&x, item, "part", span)?;
                    let bytes = cx.name_bytes(&x, item, span)?;
                    cx.push(format!("{parts}.push(std.slice.to_vec({bytes}))"));
                    Ok(())
                })?;
                format!("rs.join_paths({parts})")
            }
            "SystemTime::now" => needs!("std.sys.Clock.wall().ns".into(), "std.sys.Clock"),
            "stdio::stderr" | "Stderr::lock" | "stdio::stdout" | "Stdout::lock" => {
                if let Some(&a) = args.first() {
                    self.view(a)?;
                }
                format!("rs.{} {{}}", if name.contains("err") { "Stderr" } else { "Stdout" })
            }
            "Write::write_all" | "Write::write_fmt" | "Write::flush"
                if let Some(stream) = of.and_then(|t| self.tr.ty(t, span).ok()).filter(|t| t.starts_with("rs.Std")) =>
            {
                self.view(args[0])?;
                if method == "flush" {
                    return Ok(Some(".Ok(())".into()));
                }
                let bytes = match method.as_str() {
                    "write_all" => self.bytes_of(args[1])?,
                    _ => format!("rs.bytes({})", self.format_text(args[1])?),
                };
                needs!(format!("{stream}.write_all({bytes})"), "std.sys.Stdio")
            }
            // Nothing is dropped, as in Rust.
            "process::exit" => {
                let code = self.val(args[0])?;
                needs!(format!("rs.exit<{}>({code})", self.never), "std.sys.Process")
            }
            "Command::new" => {
                let mut program = self.peel(args[0]);
                while let Some((_, of)) = self.lookup_call(program)
                    && let Some(&of) = of.first()
                {
                    program = self.borrowed_arg(of);
                }
                if self.lookup_call(program).is_some_and(|(name, _)| name == "env::current_exe") {
                    return no(span, "running this program again, whose arguments are not Rust's test harness's");
                }
                format!("rs.Command.new({})", self.name_of(args[0])?)
            }
            "Command::output" | "Command::status" => {
                let c = self.mut_place(args[0])?;
                needs!(format!("rs.Command.{method}({c})"), "std.sys.Process", "std.sys.Env")
            }
            "Stdio::null" => "rs.Stdio.Null".into(),
            "Stdio::inherit" => "rs.Stdio.Inherit".into(),
            "Stdio::piped" => "rs.Stdio.Piped".into(),
            "ExitStatus::success" | "ExitStatus::code" | "ExitStatusExt::signal" => {
                format!("rs.ExitStatus.{method}({})", self.place(args[0])?)
            }
            "Error::new" | "Error::other" if self.tr.is_io_error(output) => {
                let texts = self.operands(args, |cx, _, e| cx.val(e))?;
                let kind = if method == "new" { &*texts[0] } else { ".Other" };
                let t = self.et(*args.last().unwrap());
                self.io_error(kind, texts.last().unwrap(), t, span)?
            }
            "Error::get_ref" if of.is_some_and(|t| self.tr.is_io_error(t)) => {
                self.tr.cause();
                format!("rs.IoError.get_ref({})", self.steady(args[0])?)
            }
            _ => return Ok(None),
        }))
    }

    /// Whether `{:?}` of this type is a function of the runtime here.
    pub fn shows_as_host(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, _) = t.kind() else { return false };
        let path = self.tr.path(def.did());
        matches!(
            path.as_str(),
            "std::process::ExitStatus"
                | "std::process::Output"
                | "std::process::Command"
                | "std::env::JoinPathsError"
                | "std::fs::File"
                | "std::fs::Metadata"
                | "std::env::VarError"
                | "std::time::SystemTimeError"
        )
    }

    /// Give an operand a variable that is dropped, if a later one may leave the
    /// function. The later ones get variables too: the call takes this one last.
    pub fn keep_operand(
        &mut self,
        es: &[ExprId],
        i: usize,
        kept: &mut bool,
        texts: &mut [String],
        leaving: &mut Vec<(String, Ty<'tcx>)>,
    ) -> R<()> {
        let (t, span) = (self.et(es[i]), self.span(es[i]));
        let dropped = self.tr.dropped(t);
        let later = es[i + 1..].iter().any(|&e| self.effects(e));
        if dropped == Dropped::Never {
            let plain =
                is_literal(&texts[i]) || self.is_function(es[i]) || t.ref_mutability().is_some_and(|m| m.is_mut());
            if *kept && !plain && self.effects(es[i]) {
                let shown = self.tr.ty(t, span)?;
                let name = self.temp("next", &shown, &texts[i]);
                texts[i] = self.passed(&name, t);
            }
            return Ok(());
        }
        if !later && !(*kept && self.effects(es[i])) {
            return Ok(());
        }
        if dropped == Dropped::Inside {
            return no(span, format!("a `{t}` beside an operand that may leave"));
        }
        *kept = true;
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("first", &shown, &texts[i]);
        self.drop_later(&name, t, span)?;
        texts[i] = if matches!(&dropped, Dropped::Fields(f) if f.iter().any(|p| !p.1.is_emptied())) {
            // It stays until all the operands are there.
            leaving.push((name.clone(), t));
            format!("move {name}")
        } else {
            self.moved_out(&name, t, None, span)?.unwrap()
        };
        Ok(())
    }

    /// Drop a value that nothing keeps, now.
    pub fn drop_now(&mut self, e: ExprId) -> R<()> {
        let (t, span) = (self.et(e), self.span(e));
        if self.tr.dropped(t) == Dropped::Inside {
            return no(span, format!("dropping a `{t}`"));
        }
        let shown = self.tr.ty(t, span)?;
        let value = self.val(e)?;
        let name = self.temp("dropped", &shown, &value);
        for line in self.drops(&name, t, span)? {
            self.push(line);
        }
        Ok(())
    }

    /// `args_os`, `vars_os` and `split_paths`
    pub fn host_items(&mut self, name: &str, args: &[ExprId], item: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let call = match name {
            "env::args_os" => "rs.args_os()".to_owned(),
            "env::vars_os" => "rs.vars_os()".to_owned(),
            _ => format!("rs.split_paths({})", self.name_of(args[0])?),
        };
        if name != "env::split_paths" {
            self.needs.insert("std.sys.Env");
        }
        let shown = self.tr.ty(item, span)?;
        let vec = self.temp("found", &format!("Vec<{shown}>"), &call);
        Ok(Pipe { src: Src::Owned { vec }, stages: Vec::new(), item, from: item, live: false })
    }
}
