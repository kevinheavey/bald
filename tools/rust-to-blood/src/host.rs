//! Open files, temporary files, processes and the rest of `std::env` and `std::io`.
//!
//! Dropping a file or a temporary directory does something, and Blood's owners
//! have no such code. So a variable that holds one is dropped by a call at each
//! exit of its block, and moving the value out leaves an empty one behind. A value
//! that no variable can hold this way, such as a list of open files, is refused.
use crate::exprs::{Cx, atom, is_literal};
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
pub enum Dropped {
    Never,
    /// The type itself or fields of it: the path of each, and its type here.
    Fields(Vec<(String, &'static str)>),
    /// Somewhere that a call after the block cannot name.
    Inside,
}

/// `Result` and `Option` methods that hand on such a value, and the ones that take it.
const HANDS_ON: [&str; 16] = [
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
    "Mutex::into_inner",
];

pub fn host_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "std::fs::File" => "rs.File",
        "tempfile::TempDir" => "rs.TempDir",
        "tempfile::NamedTempFile" => "rs.NamedTempFile",
        "std::io::SeekFrom" => "rs.SeekFrom",
        "std::io::Stderr" | "std::io::StderrLock" => "rs.Stderr",
        "std::process::Command" => "rs.Command",
        "std::process::Output" => "rs.Output",
        "std::process::ExitStatus" => "rs.ExitStatus",
        "std::process::Stdio" => "rs.Stdio",
        "std::env::JoinPathsError" => "rs.JoinPathsError",
        "std::time::SystemTime" => "i64",
        "std::fs::Permissions" => "u32",
        _ => return None,
    })
}

/// The iterators of this module.
pub fn is_host_iterator(path: &str) -> bool {
    matches!(path, "std::env::ArgsOs" | "std::env::VarsOs" | "std::env::SplitPaths")
}

impl<'tcx> Tr<'tcx> {
    pub fn dropped(&self, t: Ty<'tcx>) -> Dropped {
        self.dropped_in(t, &mut Vec::new())
    }

    fn dropped_in(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> Dropped {
        let any = |parts: Vec<Ty<'tcx>>, seen: &mut Vec<Ty<'tcx>>| {
            if parts.into_iter().all(|t| self.dropped_in(t, seen) == Dropped::Never) {
                Dropped::Never
            } else {
                Dropped::Inside
            }
        };
        match t.kind() {
            ty::Tuple(ts) => any(ts.iter().collect(), seen),
            ty::Array(t, _) | ty::Slice(t) => any(vec![*t], seen),
            ty::Adt(def, args) if def.did().is_local() => {
                // What only holds itself holds nothing.
                if seen.contains(&t) {
                    return Dropped::Never;
                }
                seen.push(t);
                let mut found = Vec::new();
                for field in def.all_fields() {
                    let of = self.tcx.normalize_erasing_regions(self.env(), field.ty(self.tcx, args));
                    match self.dropped_in(of, seen) {
                        Dropped::Never => {}
                        Dropped::Fields(parts) if def.is_struct() => {
                            let name = crate::tr::field_name(field);
                            found.extend(parts.into_iter().map(|(at, kind)| (format!(".{name}{at}"), kind)));
                        }
                        _ => return Dropped::Inside,
                    }
                }
                seen.pop();
                if found.is_empty() { Dropped::Never } else { Dropped::Fields(found) }
            }
            ty::Adt(def, args) => match self.path(def.did()).as_str() {
                path @ ("std::fs::File" | "tempfile::TempDir" | "tempfile::NamedTempFile") => {
                    Dropped::Fields(vec![(String::new(), host_type(path).unwrap())])
                }
                "std::marker::PhantomData" => Dropped::Never,
                // These only borrow the items that their types name.
                "std::slice::Iter" | "std::slice::Chunks" | "std::slice::Windows" => Dropped::Never,
                "std::sync::Mutex" if self.dropped_in(args.type_at(0), seen) == Dropped::Never => {
                    Dropped::Fields(vec![(String::new(), crate::locks::LOCK)])
                }
                _ => any(args.types().collect(), seen),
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
            if seen.contains(TEMPORARY) {
                self.errors.push((span, "a temporary file that a caught panic would drop".into()));
                let here =
                    |f: &&crate::tr::FnOut| f.needs.contains("std.test.TrapChild") && f.calls.contains(TEMPORARY);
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
        if self.cause_name.is_empty() {
            return text.to_owned();
        }
        text.replace("Link<Payload>", &format!("Link<{0}.{1}>", self.package, self.cause_name))
            .replace("cause: Payload", &format!("cause: {}.{}", self.package, self.cause_name))
    }
}

/// Whether a statement drops a value of this module.
pub fn is_drop(line: &str) -> bool {
    ["rs.File.drop(", "rs.TempDir.drop(", "rs.NamedTempFile.drop(", crate::locks::END]
        .iter()
        .any(|d| line.starts_with(d))
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The statements that drop what `name` holds, in Rust's order.
    pub fn drops(&mut self, name: &str, t: Ty<'tcx>) -> Vec<String> {
        let Dropped::Fields(parts) = self.tr.dropped(t) else { return Vec::new() };
        if parts.iter().any(|p| p.1 != crate::locks::LOCK) {
            self.needs.insert("std.sys.Fs");
        }
        let end = |(at, kind): (String, &str)| match kind {
            crate::locks::LOCK => crate::locks::end(&format!("{name}{at}")),
            _ => format!("{kind}.drop(mut {name}{at})"),
        };
        parts.into_iter().map(end).collect()
    }

    /// Drop a new variable at the end of the block, or at a jump out of it.
    pub fn drop_later(&mut self, name: &str, t: Ty<'tcx>) {
        let depth = self.depth();
        for line in self.drops(name, t).into_iter().rev() {
            self.refills.push((depth, line));
        }
    }

    /// The value of a place that is moved out, which leaves nothing to drop there.
    pub fn moved_out(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Dropped::Fields(parts) = self.tr.dropped(t) else { return Ok(None) };
        if parts.iter().all(|p| p.1 == crate::locks::LOCK) {
            for (at, _) in &parts {
                self.release(&format!("{place}{at}"), span)?;
            }
            return Ok(Some(format!("move {place}")));
        }
        if let [(at, kind)] = &parts[..]
            && at.is_empty()
        {
            return Ok(Some(format!("{kind}.take(mut {place})")));
        }
        let ty::Adt(def, args) = t.kind() else { return no(span, format!("moving a `{t}`")) };
        let mut fields = Vec::new();
        for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
            let of = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
            let at = format!("{place}.{}", crate::tr::field_name(field));
            let text = match self.moved_out(&at, of, span)? {
                Some(text) => text,
                None => self.passed(&at, of),
            };
            fields.push((i, text));
        }
        self.tr.construct(t, rustc_abi::VariantIdx::from_usize(0), fields, span).map(Some)
    }

    /// Refuse a body in which a value of this module gets to a place where nothing would drop it.
    /// `whole` is a function of its own, which drops its parameters.
    pub fn check_drops(&mut self, whole: bool) -> R<()> {
        let thir = self.thir.clone();
        for param in &thir.params {
            let t = self.mono(param.ty);
            let named =
                param.pat.as_ref().is_some_and(|p| matches!(p.kind, thir::PatKind::Binding { subpattern: None, .. }));
            if self.tr.dropped(t) != Dropped::Never
                && !(whole && named && matches!(self.tr.dropped(t), Dropped::Fields(_)))
            {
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
        if !thir.exprs.indices().any(|e| self.tr.dropped(self.et(e)) != Dropped::Never) {
            return Ok(());
        }
        self.drops = true;
        let of = |e: ExprId| self.tr.dropped(self.et(e));
        let holds = |e: ExprId| of(e) != Dropped::Never;
        let mut lent = HashSet::new();
        let mut lazy = Vec::new();
        let taken_by = |pat: &thir::Pat<'tcx>| {
            let mut found = false;
            pat.walk(|p| {
                if let thir::PatKind::Binding { mode, ty, .. } = &p.kind {
                    found |= mode.0 == rustc_ast::ByRef::No && self.tr.dropped(self.mono(*ty)) != Dropped::Never;
                }
                true
            });
            found
        };
        for (e, expr) in thir.exprs.iter_enumerated() {
            let span = self.span(e);
            match &expr.kind {
                ExprKind::Call { fun, args, .. } => {
                    let ty::FnDef(def, _) = *self.et(*fun).kind() else { continue };
                    let name = self.std_name(def);
                    for (i, &a) in args.iter().enumerate() {
                        if let ExprKind::Borrow { arg, .. } = &thir[self.peel(a)].kind
                            && i == 0
                            && !def.is_local()
                            && matches!(of(*arg), Dropped::Fields(f) if f[0].0.is_empty())
                        {
                            lent.insert(self.peel(a));
                        }
                        let fine = match of(a) {
                            Dropped::Never => true,
                            Dropped::Fields(_) if def.is_local() => true,
                            _ => HANDS_ON.contains(&name.as_str()),
                        };
                        if !fine {
                            return no(span, format!("`{name}` of `{}`, which must be dropped", self.et(a)));
                        }
                    }
                }
                ExprKind::Adt(adt) => {
                    let std = self.tr.adt_is(self.et(e), "Option") || self.tr.adt_is(self.et(e), "Result");
                    let base = !matches!(adt.base, thir::AdtExprBase::None);
                    let fine = match of(e) {
                        Dropped::Never => true,
                        Dropped::Fields(_) => !base,
                        Dropped::Inside => std,
                    };
                    if !fine {
                        return no(span, "keeping a value that must be dropped here");
                    }
                }
                ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. }
                    if of(*scrutinee) != Dropped::Never => {}
                ExprKind::Match { scrutinee, arms, .. } if holds(*scrutinee) => {
                    if !self.is_place(*scrutinee) || arms.iter().any(|a| taken_by(&thir[*a].pattern)) {
                        return no(span, "a pattern for a value that must be dropped");
                    }
                }
                ExprKind::Let { expr, pat } if holds(*expr) => {
                    if !self.is_place(*expr) || taken_by(pat) {
                        return no(span, "a pattern for a value that must be dropped");
                    }
                }
                ExprKind::Assign { lhs, .. } if holds(*lhs) => {
                    return no(span, "assigning to a value that must be dropped");
                }
                ExprKind::Field { lhs, .. } if holds(*lhs) && !self.is_place(*lhs) => {
                    return no(span, "a field of a temporary value that must be dropped");
                }
                ExprKind::Closure(closure) if closure.upvars.iter().any(|&u| holds(u)) => {
                    return no(span, "a closure that owns a value that must be dropped");
                }
                ExprKind::Array { fields } | ExprKind::Tuple { fields } if fields.iter().any(|&f| holds(f)) => {
                    return no(span, "a list of values that must be dropped");
                }
                // What these make for themselves is dropped before the next step.
                ExprKind::If { cond, .. } => lazy.push(self.span(*cond)),
                ExprKind::LogicalOp { lhs, rhs, .. } => lazy.extend([self.span(*lhs), self.span(*rhs)]),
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
                    let named = matches!(pattern.kind, thir::PatKind::Binding { subpattern: None, .. });
                    initializer.is_some()
                        && else_block.is_none()
                        && (named || matches!(pattern.kind, thir::PatKind::Wild))
                }
            };
            if !fine {
                return no(pattern.span, format!("a variable of type `{t}`, which must be dropped"));
            }
            // `let f = &File::open(p)?`: the variable owns the file.
            if let Some(init) = initializer
                && let inner = self.peel(*init)
                && let ExprKind::Borrow { arg, .. } = &thir[inner].kind
                && matches!(pattern.kind, thir::PatKind::Binding { subpattern: None, .. })
                && matches!(of(*arg), Dropped::Fields(_))
            {
                lent.insert(inner);
            }
        }
        for (e, expr) in thir.exprs.iter_enumerated() {
            let ExprKind::Borrow { arg, borrow_kind } = &expr.kind else { continue };
            if !holds(*arg) || self.is_place(*arg) {
                continue;
            }
            let span = self.span(e);
            let mutable = matches!(borrow_kind, BorrowKind::Mut { .. });
            let bound = thir
                .stmts
                .iter()
                .any(|s| matches!(&s.kind, thir::StmtKind::Let { initializer: Some(i), .. } if self.peel(*i) == e));
            if !lent.contains(&e) || mutable && bound || lazy.iter().any(|l| l.contains(span)) {
                return no(span, "a temporary value that must be dropped here");
            }
        }
        Ok(())
    }

    /// The place of a file, temporary file or directory that a method is called on.
    fn owner(&mut self, e: ExprId) -> R<String> {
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
        let shown = self.tr.ty(t, span)?;
        let value = self.val(arg)?;
        let name = self.temp("opened", &shown, &value);
        if self.tr.dropped(t) != Dropped::Never {
            self.drop_later(&name, t);
            self.temporaries.insert(name.clone());
        }
        Ok(name)
    }

    /// Drop the temporaries that a `let` made, as it ends, since there were `open` refills.
    pub fn end_let(&mut self, open: usize) {
        let mut kept = Vec::new();
        let mut ended = Vec::new();
        for refill in self.refills.split_off(open) {
            let of = refill.1.split_once("(mut ").map_or("", |r| r.1).trim_end_matches(')');
            let of = of.split('.').next().unwrap();
            if is_drop(&refill.1) && self.temporaries.contains(of) { ended.push(refill.1) } else { kept.push(refill) }
        }
        self.refills.extend(kept);
        for line in ended.into_iter().rev() {
            self.push(line);
        }
    }

    /// The bytes that are written: of a text, a list or an array.
    fn bytes_of(&mut self, e: ExprId) -> R<String> {
        let x = self.steady(e)?;
        let of = self.et(e).peel_refs();
        if of.is_str() || self.tr.adt_is(of, "String") {
            return Ok(format!("rs.bytes({x})"));
        }
        let whole = x.ends_with(']') && matches!(of.kind(), ty::Slice(_));
        Ok(if whole { x } else { format!("{}[..]", atom(&x)) })
    }

    /// The bytes of a name that is no reference, such as `OsString`, or is one.
    fn name_of(&mut self, e: ExprId) -> R<String> {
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

    pub fn host_call(&mut self, def: DefId, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let name = self.std_name(def);
        let path = self.tr.path(def);
        let of = args.first().map(|&a| self.et(a).peel_refs());
        let is = |cx: &Self, path: &str| matches!(of.map(|t| t.kind()), Some(ty::Adt(def, _)) if cx.tr.path(def.did()) == path);
        let (file, named) = (is(self, "std::fs::File"), is(self, "tempfile::NamedTempFile"));
        let directory = is(self, "tempfile::TempDir");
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
        if file || named || directory {
            if name.starts_with("Deref") || name.starts_with("AsRef") {
                if !directory && !named || !self.tr.is_unsized_name(output.peel_refs()) {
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
                ("close", 1) if directory => {
                    let x = self.val(args[0])?;
                    needs!(format!("rs.TempDir.close({x})"), "std.sys.Fs")
                }
                ("metadata", 1) if file => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.metadata({x})"), "std.sys.Fs")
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
                ("stream_position", 1) => {
                    let x = self.owner(args[0])?;
                    needs!(format!("rs.File.seek({}, .Current(0))", handle(&x)), "std.os.Libc")
                }
                ("read_to_end", 2) => {
                    let x = self.owner(args[0])?;
                    let into = self.mut_place(args[1])?;
                    needs!(format!("rs.File.read_to_end({}, mut {into}, std.u64.MAX)", handle(&x)), "std.sys.Fs")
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
                _ => return no(span, format!("`{name}` of `{}`", of.unwrap())),
            }));
        }
        Ok(Some(match name.as_str() {
            "Read::read_to_end" => {
                // The file, or a `&File`, of `file.take(n)`.
                let mut taken = self.peel(args[0]);
                while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[taken].kind {
                    taken = self.peel(*arg);
                }
                let Some((inner, parts)) = self.lookup_call(taken) else { return Ok(None) };
                let source = parts.first().map(|&p| self.et(p).peel_refs());
                if inner != "Read::take" || !source.is_some_and(|t| self.tr.ty(t, span).is_ok_and(|t| t == "rs.File")) {
                    return no(span, "`read_to_end` of this");
                }
                if self.tr.dropped(self.et(parts[0])) != Dropped::Never {
                    return no(span, "`take` of an owned file");
                }
                let x = self.owner(parts[0])?;
                let limit = self.val(parts[1])?;
                let limit = self.hold(&limit, self.tr.tcx.types.u64, "limit", span)?;
                let into = self.mut_place(args[1])?;
                needs!(format!("rs.File.read_to_end({x}, mut {into}, {limit})"), "std.sys.Fs")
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
            "stdio::stderr" | "Stderr::lock" => {
                if let Some(&a) = args.first() {
                    self.view(a)?;
                }
                "rs.Stderr {}".into()
            }
            "Write::write_all" | "Write::write_fmt" | "Write::flush"
                if is(self, "std::io::Stderr") || is(self, "std::io::StderrLock") =>
            {
                self.view(args[0])?;
                if method == "flush" {
                    return Ok(Some(".Ok(())".into()));
                }
                let bytes = match method.as_str() {
                    "write_all" => self.bytes_of(args[1])?,
                    _ => format!("rs.bytes({})", self.format_text(args[1])?),
                };
                needs!(format!("rs.Stderr.write_all({bytes})"), "std.sys.Stdio")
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
            "std::process::ExitStatus" | "std::process::Output" | "std::env::JoinPathsError" | "std::fs::File"
        )
    }

    /// Give an operand a variable that is dropped, if a later one may leave the
    /// function. The later ones get variables too: the call takes this one last.
    pub fn keep_operand(&mut self, es: &[ExprId], i: usize, kept: &mut bool, texts: &mut [String]) -> R<()> {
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
        self.drop_later(&name, t);
        texts[i] = self.moved_out(&name, t, span)?.unwrap();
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
        for line in self.drops(&name, t) {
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
