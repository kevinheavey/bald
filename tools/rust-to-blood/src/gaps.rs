//! Guards that take statements, nested patterns on a lookup, `{:x?}`, and
//! functions of `std` that no other module has.
use crate::exprs::{Cx, Target, Var, atom, braces, is_literal, split_slice};
use crate::host::Dropped;
use crate::iters::{Pipe, Src};
use crate::models::generic_first;
use crate::pats::{arm, binds, deref, irrefutable, option_item};
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::{self, ArmId, ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// Whether `name` is a word of `line`.
pub fn mentions(line: &str, name: &str) -> bool {
    line.split(|c: char| !c.is_alphanumeric() && c != '_').any(|word| word == name)
}

/// Code of a loop that has one turn, where going on is leaving. The `continue`s of loops inside stay.
pub fn single_turn_only(line: &str) -> String {
    // Whether each open brace is a loop's and where its statement starts, and the start of the one at hand.
    let (mut open, mut start) = (Vec::new(), 0);
    let (mut quoted, mut escaped) = (false, false);
    let mut out = String::new();
    let mut done = 0;
    for (i, c) in line.char_indices() {
        if quoted {
            quoted = escaped || c != '"';
            escaped = !escaped && c == '\\';
            continue;
        }
        match c {
            '"' => quoted = true,
            '{' => {
                let head = line[start..i].trim();
                let own = head.starts_with("for ") || head.starts_with("while ") || head.ends_with("loop");
                open.push((own, start));
                start = i + 1;
            }
            '}' => {
                // A `match` can be a part of the head of a loop.
                let whole = line[i + 1..].starts_with('\n');
                start = open.pop().filter(|_| !whole).map_or(i + 1, |(_, start)| start);
            }
            '\n' => start = i + 1,
            'c' if !open.iter().any(|o| o.0) && line[i..].starts_with("continue") => {
                let part = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
                if !part(line[..i].chars().last()) && !part(line[i + 8..].chars().next()) {
                    out.push_str(&line[done..i]);
                    out.push_str("break");
                    done = i + 8;
                }
            }
            _ => {}
        }
    }
    out.push_str(&line[done..]);
    out
}

/// A test for a few chars that are written out. It captures nothing, so what it finds can be returned.
pub fn one_of(list: &str) -> Option<String> {
    let chars: Vec<_> = list.strip_prefix('[')?.strip_suffix(']')?.split(", ").map(unsuffixed).collect();
    let known = chars.len() <= 4 && chars.iter().all(|c| c.parse::<u32>().is_ok());
    let tests: Vec<_> = chars.iter().map(|c| format!("c == {c}")).collect();
    known.then(|| format!("{{ (c: u32) -> bool => {} }}", tests.join(" || ")))
}

/// Whether a text takes a part of a list, which Blood does in no guard.
fn takes_part(text: &str) -> bool {
    text.split('[').skip(1).any(|t| t.split(']').next().is_some_and(|index| index.contains("..")))
}

/// Whether an expression can leave the function or change something, which a guard must not.
fn acts(text: &str) -> bool {
    // Every other part is outside of the quotes.
    let text = text.replace("\\\\", "").replace("\\\"", "");
    text.split('"').step_by(2).any(|code| code.contains('?') || mentions(code, "mut") || mentions(code, "move"))
}

/// A value with `?`. Blood reads `??` as another operator.
pub fn asked(text: &str) -> String {
    if text.ends_with('?') { format!("({text})?") } else { format!("{}?", atom(text)) }
}

/// Text that is lent, as a value. A part of a text already has the type of one in Blood.
pub fn owned_text(x: &str) -> String {
    let part = x.ends_with(']') && split_slice(x).is_some();
    format!("{}.{}()", atom(x), if part { "clone" } else { "to_owned" })
}

/// Byte literals without the `[..]` that makes a slice of each.
pub fn whole_literals(line: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find("\"[..]") {
        let end = at + 1;
        out.push_str(&rest[..end]);
        // Inside a text the quote has a backslash.
        let quoted = rest[..at].ends_with('\\') && !rest[..at].ends_with("\\\\");
        rest = &rest[if quoted { end } else { end + 4 }..];
    }
    out + rest
}

/// `if c { return x }` before the result as `if c { x } else { .. }`. After a `return` of what refers to
/// one argument Blood lets nothing change another one that the result may refer to.
pub fn return_in_else(lines: &mut Vec<String>) {
    let [.., choice, last] = &lines[..] else { return };
    let given = choice.strip_prefix("if ").and_then(|rest| rest.strip_suffix("\n}"));
    let Some((cond, value)) = given.and_then(|rest| rest.rsplit_once(" {\nreturn ")) else { return };
    // The branch is the first one, and not in another.
    let first = !cond.contains("} else") && cond.matches('{').count() == cond.matches('}').count();
    if !first || value.contains('\n') || last.contains('\n') || last.starts_with("return ") {
        return;
    }
    let whole = format!("if {cond} {{\n{value}\n}} else {{\n{last}\n}}");
    lines.truncate(lines.len() - 2);
    lines.push(whole);
}

/// A function gives back a literal, but no part of one.
pub fn given_back(lines: &mut [String]) {
    let Some(last) = lines.last_mut() else { return };
    if ["for ", "while "].iter().any(|v| last.starts_with(v)) {
        return;
    }
    let whole = |line: &str| {
        let value = line.trim_start().rsplit(" => ").next().unwrap();
        let lent = line.strip_suffix("[..]").filter(|_| value.starts_with("b\""));
        lent.unwrap_or(line).to_owned()
    };
    // Literals of different lengths alone are one type only as slices.
    let other = |line: &str| {
        let value = line.trim_start().rsplit_once(" => ").map_or("b\"", |l| l.1);
        !["b\"", "{", "return", "rs.panic", "break", "continue"].iter().any(|v| value.starts_with(v))
    };
    let bare = |line: &str| {
        let line = line.trim_start();
        !line.is_empty() && !["b\"", "}", "let ", "return", "break", "rs."].iter().any(|v| line.starts_with(v))
    };
    let mut rest = last.lines().skip(1);
    let choice = last.split_once(" = ").is_some_and(|l| l.1.starts_with("match ") || l.1.starts_with("if "));
    let said = !last.starts_with("let ")
        || !last.contains('\n')
        || last.contains(": [u8] = ") && choice
        || if last.contains(" => ") { rest.any(other) } else { rest.any(bare) };
    if said && last.contains("\"[..]") {
        *last = last.split('\n').map(whole).collect::<Vec<_>>().join("\n");
    }
}

/// Whether no surrogate lies between two chars that are written out.
pub fn same_side(low: &str, high: &str) -> bool {
    let known = |c: &str| unsuffixed(c).parse::<u32>().ok();
    matches!((known(low), known(high)), (Some(a), Some(b)) if b < 0xD800 || a > 0xDFFF)
}

impl<'tcx> Cx<'_, 'tcx> {
    // Guards

    /// Whether Blood's `match` has no form for a guard here: Blood wants a pure
    /// expression, and a value cannot move into an arm whose guard is a call.
    pub fn wants_steps(&mut self, scrutinee: ExprId, arms: &[ArmId], moves: bool) -> bool {
        let thir = self.thir.clone();
        let chained = moves && !self.effects(scrutinee) && self.is_place(self.peel(scrutinee));
        if chained
            && arms.iter().any(|&a| thir[a].guard.is_some_and(|g| self.calls_in(g) || self.narrows(g)))
            && arms
                .iter()
                .any(|&a| self.moves(&thir[a].pattern) && (thir[a].guard.is_some() || !irrefutable(&thir[a].pattern)))
        {
            return true;
        }
        let t = self.et(scrutinee);
        let lists = t.is_ref() && (t.peel_refs().is_slice() || t.peel_refs().is_array()) && self.effects(scrutinee);
        arms.iter().any(|&a| {
            let Some(guard) = thir[a].guard else { return false };
            if self.effects(scrutinee) && self.narrows(guard) {
                return true;
            }
            // Blood compares no lists in a guard.
            if lists && irrefutable(&thir[a].pattern) && self.calls_in(guard) {
                return true;
            }
            alternatives(&thir[a].pattern).into_iter().any(|pat| {
                let steps = self.trial(|cx| {
                    let (pat, t) = deref(pat, t);
                    cx.pattern(pat, t)?;
                    let (lines, text) = cx.buffer(|cx| cx.cond(guard))?;
                    if text.is_some() && cx.gives_function(guard) {
                        return Ok(true);
                    }
                    let steps = text.is_none_or(|text| acts(&text) || cx.acts_in(guard, &text) || takes_part(&text));
                    Ok(steps || !lines.is_empty())
                });
                steps.unwrap_or(false)
            })
        })
    }

    /// A `match` as tests one after the other, in a loop that the first arm that fits leaves.
    pub fn stepped_match(
        &mut self,
        e: ExprId,
        scrutinee: ExprId,
        arms: &[ArmId],
        moves: bool,
        discard: bool,
    ) -> R<String> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let t = self.et(e);
        let value = !discard && !t.is_unit() && !t.is_never();
        let shown = if value { Some(self.tr.ty(t, span)?) } else { None };
        let of = self.et(scrutinee);
        if of.ref_mutability() == Some(ty::Mutability::Mut) {
            return no(span, "a guard that takes statements, on a `&mut`");
        }
        if self.tr.dropped(of) != crate::host::Dropped::Never && (moves || !self.is_place(self.peel(scrutinee))) {
            return no(span, "a guard that takes statements, on a value that is dropped by a call");
        }
        let text = if moves { self.val(scrutinee)? } else { self.place(scrutinee)? };
        let place = text.trim_start_matches("move ").to_owned();
        // An arm can change what a copied binding was read from.
        let place = if self.is_path(&place) && !of.is_ref() && !self.tr.is_copy(of) {
            place
        } else {
            let shown = self.tr.ty(of, span)?;
            self.temp("subject", &shown, &text)
        };
        let chosen = self.one_turn(shown.as_deref(), t, |cx| {
            for &a in arms {
                let arm = &thir[a];
                for pat in alternatives(&arm.pattern) {
                    let vars = cx.vars.clone();
                    let done = cx.stepped_arm(pat, arm, &place, of, value);
                    cx.vars = vars;
                    if done? {
                        return Ok(());
                    }
                }
            }
            // Rust has shown that some arm fits.
            let last = format!("rs.panic<{}>(\"unreachable\")", shown.as_deref().unwrap_or("()"));
            cx.finish_turn(vec![last], value);
            Ok(())
        })?;
        Ok(chosen.unwrap_or_else(|| if discard { String::new() } else { "()".into() }))
    }

    /// A loop that `f` leaves with a value of type `shown`, if there is one.
    pub fn one_turn(
        &mut self,
        shown: Option<&str>,
        t: Ty<'tcx>,
        f: impl Fn(&mut Cx<'_, 'tcx>) -> R<()>,
    ) -> R<Option<String>> {
        let Some(shown) = shown else {
            let target = self.made_target();
            let text = self.enclosed("loop", vec![target], None, None, f)?;
            self.push(text);
            return Ok(None);
        };
        let target = self.made_target();
        let mut through = false;
        self.trial(|cx| {
            cx.enclosed("loop", vec![target], None, Some(shown), |cx| {
                f(cx)?;
                through = !cx.loops.last().unwrap().through.is_empty();
                Ok(())
            })
        })?;
        let value = if through {
            // `break` out of a loop with values takes one, and a jump to a loop outside has none.
            let kept = self.temp("kept", &format!("Option<{shown}>"), ".None");
            let text = self.enclosed("loop", vec![target], None, None, |cx| {
                cx.loops.last_mut().unwrap().kept = Some((kept.clone(), shown.to_owned()));
                f(cx)
            })?;
            self.push(text);
            format!("rs.taken(move {kept})")
        } else {
            self.enclosed("loop", vec![target], None, Some(shown), f)?
        };
        let name = self.temp("chosen", shown, &value);
        Ok(Some(if self.tr.is_copy(t) { name } else { format!("move {name}") }))
    }

    /// One arm; whether nothing can follow it.
    fn stepped_arm(
        &mut self,
        pat: &Pat<'tcx>,
        arm: &thir::Arm<'tcx>,
        place: &str,
        of: Ty<'tcx>,
        value: bool,
    ) -> R<bool> {
        let (pat, of) = deref(pat, of);
        let moves = self.moves(pat);
        if arm.guard.is_none() && irrefutable(pat) {
            self.bind(pat, &if moves { format!("move {place}") } else { place.to_owned() }, of)?;
            let lines = self.body(arm.body, !value)?;
            self.finish_turn(lines, value);
            return Ok(true);
        }
        let found = if moves { None } else { self.found_in_option(pat, place, of, arm.span)? };
        let (test, starts) = match found {
            Some(found) => found,
            None => {
                let test = self.test_place(pat, place, of, arm.span)?;
                // The guard sees what a `mut` binding is copied from.
                (test, self.copies(arm.span)?)
            }
        };
        let (lines, ()) = self.buffer(|cx| {
            if !moves {
                cx.out.extend(starts);
                let mut parts = Vec::new();
                if let Some(guard) = arm.guard {
                    cx.conjuncts(guard, &mut parts);
                }
                return cx.steps(&parts, arm.body, value);
            }
            let Some(guard) = arm.guard else { return cx.moved_arm(pat, arm, place, of, value) };
            let vars = cx.vars.clone();
            let test = match cx.cond(guard)? {
                Some(text) => text,
                None if cx.has_let(guard) => return no(arm.span, "`if let` in the guard of an arm that moves"),
                None => cx.val(guard)?,
            };
            cx.vars = vars;
            let (lines, ()) = cx.buffer(|cx| cx.moved_arm(pat, arm, place, of, value))?;
            cx.push(format!("if {test} {}", braces(&lines)));
            Ok(())
        })?;
        if test == "true" {
            self.out.extend(lines);
        } else {
            self.push(format!("if {test} {}", braces(&lines)));
        }
        Ok(false)
    }

    /// The body of an arm that has been chosen, and that takes its bindings out of `place`.
    fn moved_arm(&mut self, pat: &Pat<'tcx>, arm_: &thir::Arm<'tcx>, place: &str, of: Ty<'tcx>, value: bool) -> R<()> {
        if irrefutable(pat) {
            self.bind(pat, &format!("move {place}"), of)?;
            let lines = self.body(arm_.body, !value)?;
            self.finish_turn(lines, value);
            return Ok(());
        }
        let tested = self.pattern(pat, of)?;
        let names = tested.names();
        let starts = self.changeable(&tested.binds, arm_.span)?;
        let (rest, ()) = self.buffer(|cx| {
            let lines = cx.body(arm_.body, !value)?;
            cx.finish_turn(lines, value);
            Ok(())
        })?;
        if starts.is_empty() && !names.iter().any(|name| rest.iter().any(|line| mentions(line, name))) {
            self.out.extend(rest);
            return Ok(());
        }
        let mut lines = starts;
        lines.extend(rest);
        let shown = if tested.conds.is_empty() {
            tested.text
        } else {
            format!("{} if {}", tested.text, tested.conds.join(" && "))
        };
        let (other, ()) = self.buffer(|cx| {
            let shown = if value { cx.tr.ty(cx.et(arm_.body), arm_.span)? } else { "()".into() };
            cx.finish_turn(vec![format!("rs.panic<{shown}>(\"unreachable\")")], value);
            Ok(())
        })?;
        let other = arm("_", other, false);
        self.push(format!("match move {place} {{\n{}\n{other}\n}}", arm(&shown, lines, false)));
        Ok(())
    }

    fn has_let(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::LogicalOp { lhs, rhs, .. } => self.has_let(*lhs) || self.has_let(*rhs),
            ExprKind::Let { .. } => true,
            _ => false,
        }
    }

    /// Whether the value in a variable or a part of one matches. The names of the pattern hold where it does.
    fn test_place(&mut self, pat: &Pat<'tcx>, place: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if let PatKind::Binding { var, subpattern: None, mode, .. } = &pat.kind
            && !mode.1.is_mut()
        {
            self.vars.insert(var.0, Var::Text(place.to_owned()));
            return Ok("true".into());
        }
        if irrefutable(pat) {
            if self.moves(pat) {
                return no(span, "a guard that takes statements, on this pattern");
            }
            self.bind(pat, place, t)?;
            return Ok("true".into());
        }
        let (mut conds, tested) = if matches!(pat.kind, PatKind::Variant { .. }) {
            let mut tested = self.pattern(pat, t)?;
            (
                vec![format!("{} is {}", atom(place), tested.text), std::mem::take(&mut tested.conds).join(" && ")],
                tested,
            )
        } else {
            let mut tested = crate::pats::Tested::default();
            let conds = self.probe(pat, place, t, &mut tested)?;
            self.keep(&tested);
            (conds, tested)
        };
        if !self.moves(pat) {
            for (var, name, t, mutable) in tested.binds {
                if mutable {
                    self.pending_copies.push((var, name, t));
                }
            }
        }
        conds.retain(|c| !c.is_empty());
        Ok(if conds.is_empty() { "true".into() } else { conds.join(" && ") })
    }

    // Views that Blood tracks more coarsely than Rust

    /// An empty slice that lives for ever.
    pub fn no_bytes(&mut self) -> String {
        if let Some(name) = self.tables.get("no bytes") {
            return name.clone();
        }
        let name = self.fresh("no_bytes");
        self.tops.push(format!("let {name}: [u8] = b\"\""));
        self.tables.insert("no bytes".into(), name.clone());
        name
    }

    /// Whether this is `[][..]` of bytes.
    pub fn all_of_no_bytes(&self, e: ExprId) -> bool {
        let of = match &self.thir[self.peel(e)].kind {
            ExprKind::Deref { arg } => self.peel(*arg),
            _ => self.peel(e),
        };
        let ExprKind::Call { args, .. } = &self.thir[of].kind else { return false };
        matches!(args[..], [list, range] if self.tr.adt_is(self.et(range), "RangeFull") && self.is_no_bytes(list))
    }

    /// An operand that is one of several literals of bytes, whose type Blood takes from the first.
    pub fn of_any_length(&mut self, e: ExprId, text: String) -> R<String> {
        let t = self.et(e);
        if !text.starts_with("if ") && !text.starts_with("match ")
            || !t.is_ref()
            || t.peel_refs().builtin_index() != Some(self.tr.tcx.types.u8)
            || !text.lines().any(|line| line.trim_start().starts_with("b\"") || line.contains("=> b\""))
        {
            return Ok(text);
        }
        let shown = self.tr.ty(t, self.span(e))?;
        Ok(self.temp("part", &shown, &text))
    }

    /// Whether this is `&[]` of bytes.
    pub fn is_no_bytes(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, borrow_kind: rustc_middle::mir::BorrowKind::Shared } => {
                match &self.thir[self.peel(*arg)].kind {
                    ExprKind::Deref { arg } => self.is_no_bytes(*arg),
                    ExprKind::Literal { lit, .. } => {
                        matches!(&lit.node, rustc_ast::LitKind::ByteStr(b, _) if b.as_byte_str().is_empty())
                    }
                    ExprKind::Array { fields } => {
                        fields.is_empty() && self.et(*arg).builtin_index() == Some(self.tr.tcx.types.u8)
                    }
                    _ => false,
                }
            }
            ExprKind::Literal { lit, .. } => {
                matches!(&lit.node, rustc_ast::LitKind::ByteStr(b, _) if b.as_byte_str().is_empty())
            }
            _ => false,
        }
    }

    /// `captured` for the body of a function. Text that it made and returns a view of is kept outside of its loop.
    pub fn with_ahead(
        &mut self,
        breaks: Vec<crate::exprs::Target>,
        shown: Option<String>,
        f: impl FnOnce(&mut Self) -> R<Option<String>>,
    ) -> R<String> {
        let turns = |cx: &Self, from: usize| cx.loops[from..].iter().any(|l| l.continues.is_some());
        if self.ahead.as_ref().is_some_and(|a| !turns(self, a.0)) {
            return self.captured(breaks, shown, f);
        }
        let outer = self.ahead.replace((self.loops.len(), Vec::new()));
        let outer_lists = self.ahead_lists.take();
        let made = self.buffer(|cx| cx.captured(breaks, shown, f));
        let ahead = std::mem::replace(&mut self.ahead, outer).unwrap().1;
        let lists = std::mem::replace(&mut self.ahead_lists, outer_lists);
        let (mut lines, mut value) = made?;
        self.out.extend(ahead);
        if let Some((name, types)) = lists {
            // Blood takes views of two variables in one value for views of either, so the lists share one.
            if let [shown] = &types[..] {
                for line in &mut lines {
                    *line = line.replace(&format!("{name}.0"), &name);
                }
                value = value.replace(&format!("{name}.0"), &name);
                self.push(format!("let {name}: {shown} = []"));
            } else {
                let empty = vec!["[]"; types.len()].join(", ");
                self.push(format!("let {name}: ({}) = ({empty})", types.join(", ")));
            }
        }
        self.out.extend(lines);
        Ok(value)
    }

    /// `str::from_utf8`, in a variable that lives as long as the views of the text.
    pub fn checked_text(&mut self, shown: &str, none: &str, text: &str) -> String {
        let name = match &self.ahead {
            Some((from, _)) if !self.loops[*from..].iter().any(|l| l.continues.is_some()) => self.fresh("checked"),
            _ => return self.temp("checked", shown, text),
        };
        self.ahead.as_mut().unwrap().1.push(format!("let {name}: {shown} = {none}"));
        self.push(format!("{name} = {text}"));
        name
    }

    /// An empty list to be filled, which lives as long as the views of it in the result of a function.
    pub fn new_list(&mut self, base: &str, shown: &str) -> String {
        let Some((from, _)) = &self.ahead else { return self.temp(base, shown, "[]") };
        if self.loops[*from..].iter().any(|l| l.continues.is_some()) {
            return self.temp(base, shown, "[]");
        }
        let (name, mut types) = self.ahead_lists.take().unwrap_or_else(|| (self.fresh(base), Vec::new()));
        let list = format!("{name}.{}", types.len());
        types.push(shown.to_owned());
        self.ahead_lists = Some((name, types));
        list
    }

    /// The value of an arm may view a text that was made in it: Blood needs the variable before the `match`.
    pub fn checked_before(&mut self, lines: &mut [String], value: &str) {
        let used = lines.join("\n");
        for line in lines {
            let Some((name, rest)) = line.strip_prefix("let ").and_then(|l| l.split_once(": ")) else { continue };
            let Some((shown, text)) = rest.split_once(" = ") else { continue };
            let none = match shown {
                "Option<str>" => ".None",
                "str" => "\"\"",
                "Result<str, rs.Utf8Error>" if used.contains(&format!("rs.utf8_view({name})")) => {
                    self.push(format!("let {name}: {shown} = .Ok(\"\")"));
                    *line = format!("{name} = {text}");
                    continue;
                }
                _ => continue,
            };
            if name.starts_with("checked") && (value == name || value.contains(&format!("({name})"))) {
                self.push(format!("let {name}: {shown} = {none}"));
                *line = format!("{name} = {text}");
            }
        }
    }

    /// Whether an `Index` is written by hand, and the place that it names if naming it is all that it does.
    pub fn own_index(&mut self, fun: ExprId, args: &[ExprId], mutable: bool, span: Span) -> R<Option<Option<String>>> {
        let ty::FnDef(def, generic) = *self.et(fun).kind() else { return Ok(None) };
        let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
        let Some(local) = def.as_local() else { return Ok(None) };
        let (thir, body) = crate::exprs::thir_of(self.tr, local)?;
        if !self.only_names(&thir, body) {
            return Ok(Some(None));
        }
        self.expand_call(def, generic, args, span, |cx, body| if mutable { cx.mut_place(body) } else { cx.place(body) })
            .map(|place| Some(Some(place)))
    }

    /// The type of a list that a call has just made, seen through references.
    pub fn made_list(&self, mut e: ExprId) -> Option<Ty<'tcx>> {
        loop {
            e = self.peel(e);
            e = match &self.thir[e].kind {
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::Call { args, .. } if self.lent_from(e) != self.uncoerced(e) => args[0],
                ExprKind::Call { .. } => {
                    return Some(self.et(e)).filter(|t| self.tr.adt_is(*t, "Vec") || t.boxed_ty().is_some());
                }
                _ => return None,
            }
        }
    }

    /// Whether an expression is a reference to a part of something, without statements before it.
    fn only_names(&self, thir: &thir::Thir<'_>, mut e: ExprId) -> bool {
        loop {
            e = match &thir[e].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => *lhs,
                ExprKind::Block { block } if thir[*block].stmts.is_empty() && thir[*block].expr.is_some() => {
                    thir[*block].expr.unwrap()
                }
                ExprKind::Call { ty, args, .. } if matches!(ty.kind(), ty::FnDef(def, _) if self.tr.path(*def).starts_with("std::ops::Index")) => {
                    args[0]
                }
                ExprKind::VarRef { .. } => return true,
                _ => return false,
            }
        }
    }

    /// `list.each_ref().map(f)`: `f` on each item, where it is.
    pub fn map_each_ref(&mut self, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some((name, of)) = self.lookup_call(args[0]) else { return Ok(None) };
        let (ty::Array(item, n), ty::Array(to, _)) = (self.et(args[0]).kind(), t.kind()) else { return Ok(None) };
        let (item, to) = (*item, *to);
        let Some(n) = n.try_to_target_usize(self.tr.tcx).filter(|&n| n <= 64 && name == "array::each_ref") else {
            return Ok(None);
        };
        let xs = self.steady(of[0])?;
        let clo = self.closure_of(args[1])?;
        let mut list = Vec::new();
        for i in 0..n {
            let text = self.apply(&clo, vec![(format!("{xs}[{i}]"), item)], span)?;
            let held = self.hold(&text, to, "x", span)?;
            list.push(self.passed(&held, to));
        }
        Ok(Some(format!("[{}]", list.join(", "))))
    }

    /// A field that is moved out of a box, as the last use of the box: Blood takes the whole value out.
    pub fn taken_from_box(&self, e: ExprId, text: &str) -> Option<String> {
        let ExprKind::Field { lhs, .. } = &self.thir[e].kind else { return None };
        let ExprKind::Deref { arg } = &self.thir[self.peel(*lhs)].kind else { return None };
        let ExprKind::VarRef { id } = &self.thir[self.peel(*arg)].kind else { return None };
        let (boxed, field) = text.split_once(".view().")?;
        let fits = !self.tr.is_copy(self.et(e))
            && self.et(*arg).boxed_ty().is_some_and(|t| self.tr.dropped(t) == Dropped::Never)
            && !self.is_view(boxed)
            && !self.is_used_after(id.0, self.span(e));
        (fits && self.is_path(boxed) && self.is_path(field)).then(|| format!("std.Box.take(mut {boxed}).{field}"))
    }

    /// Arrays of different lengths as the values of arms are slices only when they are said to be.
    pub fn say_slice(&mut self, lines: &mut Vec<String>, body: ExprId) {
        let t = self.et(body);
        if t.is_ref()
            && t.peel_refs().is_slice()
            && let Some(last) = lines.last_mut()
            && (self.is_path(last) || last.starts_with("b\""))
            && (last.starts_with("b\"")
                || matches!(self.thir[self.peel(body)].kind, ExprKind::PointerCoercion { .. })
                || self.views.contains(last.as_str())
                || self.tr.constant_types.contains_key(last.as_str()))
        {
            last.push_str("[..]");
        }
        // An array of literals lives as long as what the whole expression is kept in.
        let mut list = self.uncoerced(body);
        while let ExprKind::Call { fun, args, .. } = &self.thir[list].kind
            && matches!(self.et(*fun).kind(), ty::FnDef(def, _) if self.tr.path(*def) == "std::ops::Index::index")
        {
            list = self.uncoerced(args[0]);
        }
        if let ExprKind::Array { fields } = &self.thir[list].kind
            && fields.iter().all(|&f| matches!(self.thir[self.uncoerced(f)].kind, ExprKind::Literal { .. }))
            && let [.., made, last] = &lines[..]
            && let Some((name, _)) = made.strip_prefix("let ").and_then(|l| l.split_once(": "))
            && last.strip_prefix(name).is_some_and(|rest| rest.starts_with('['))
        {
            let made = lines.remove(lines.len() - 2);
            self.push(made);
        }
    }

    /// The place of an `Option` in `place.as_ref()`, if it is in a view. Blood lets what an arm finds there
    /// outlive the arm, but not what it finds in the `Option` that `as_ref` makes. In a variable it is the other way round.
    pub fn lent_option(&self, e: ExprId) -> Option<ExprId> {
        let ExprKind::Call { fun, args, .. } = &self.thir[self.peel(e)].kind else { return None };
        let ty::FnDef(def, _) = *self.et(*fun).kind() else { return None };
        let of = *args.first().filter(|_| self.std_name(def) == "Option::as_ref")?;
        let place = self.borrowed_arg(of);
        let var = crate::order::root(&self.thir, place).filter(|_| self.is_place(place))?;
        // A cell is looked at in its place, see `part_with_cell`.
        let cell = || self.tr.has_boxed_once(self.et(place));
        self.var_text(var).is_some_and(|name| self.is_view(&name) || self.is_param(&name) || cell()).then_some(of)
    }

    /// A `view Vec` for a parameter or part of a tuple of type `[T]`, which Blood doesn't make of it by itself.
    /// A `deref` to a slice may give one.
    pub fn whole_list(&self, text: String, t: Ty<'tcx>) -> String {
        let slice = t.is_ref() && t.peel_refs().is_slice();
        let deref = text.ends_with(')') && text.split('(').next().is_some_and(|name| name.ends_with(".deref"));
        if slice && (deref || self.views.contains(&text)) { format!("{text}[..]") } else { text }
    }

    pub fn uncoerced(&self, e: ExprId) -> ExprId {
        match &self.thir[self.referent(e)].kind {
            ExprKind::PointerCoercion { source, .. } => self.uncoerced(*source),
            _ => self.referent(e),
        }
    }

    /// Whether a call lends a list with references of this function's own, and returns references.
    /// Blood takes those for the list's, whatever the lifetimes say, so they could not leave this function.
    pub fn lends_literal(&self, sig: &ty::FnSig<'tcx>, args: &[ExprId]) -> bool {
        let output = sig.output();
        (output.is_ref() || self.tr.holds_view(output))
            && args.iter().zip(sig.inputs()).any(|(&arg, t)| {
                let list = t.is_ref().then(|| t.peel_refs().builtin_index()).flatten();
                list.is_some_and(|item| item.is_ref() || self.tr.holds_view(item))
                    && self.et(self.uncoerced(arg)).is_array()
                    && matches!(
                        self.thir[self.uncoerced(arg)].kind,
                        ExprKind::Array { .. } | ExprKind::VarRef { .. } | ExprKind::NamedConst { .. }
                    )
            })
    }

    /// `map.get_mut(k)`: the condition under which there is a value, and its place.
    pub fn map_value(&mut self, args: &[ExprId], span: Span) -> R<(String, String)> {
        let map = self.et(args[0]).peel_refs();
        let ty::Adt(_, kinds) = map.kind() else { return no(span, "a `&mut` into this map") };
        let (key, value) = (kinds.type_at(0), kinds.type_at(1));
        let lent_key = self.tr.refers(key);
        // A copy of it is as good if nothing in it moves.
        let copied = !value.needs_drop(self.tr.tcx, self.tr.env());
        if self.tr.refers(value) || lent_key && !self.tr.has_empty(value) && !copied {
            return no(span, format!("a `&mut` to a value in `{map}`"));
        }
        let texts = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        let place = self.settled_place(&texts[0])?;
        let sought = self.sought_key(texts[1].clone(), self.et(args[1]), key, false, span)?;
        if lent_key {
            // Blood takes no value out by a key with references in it, so an empty one replaces it.
            let (key_type, shown) = (self.tr.ty(key, span)?, self.tr.ty(value, span)?);
            let name = self.temp("key", &key_type, &sought);
            let empty =
                if copied && !self.tr.is_copy(value) { self.zero(value, span)? } else { self.default_of(value, span)? };
            let there = self.temp("there", "bool", &format!("std.Map.contains({place}, {name})"));
            let taken = if copied {
                format!("std.Map.get_cloned({place}, {name}) ?? {empty}")
            } else {
                let taken = format!("std.Map.replace(mut {place}, {name}.clone(), {empty}) ?? {empty}");
                format!("if {there} {{ {taken} }} else {{ {empty} }}")
            };
            let found = self.temp("value", &shown, &taken);
            let given = self.passed(&found, value);
            let back = format!("if {there} {{ std.Map.insert(mut {place}, {name}.clone(), {given}) }}");
            self.found_in.insert(back.clone(), vec![place]);
            self.refills.push((self.loops.len(), back));
            return Ok((there, found));
        }
        let at = format!("std.Map.index_of_opt({place}, {}) ?? std.u64.MAX", unsuffixed(&sought));
        let at = self.temp("at", "u64", &at);
        self.fixed.insert(at.clone());
        let values = self.fresh("values");
        self.push(format!("let {values} = std.Map.values_view_mut(mut {place})"));
        Ok((format!("{at} < {values}.len()"), format!("{values}[{at}]")))
    }

    pub fn looks_in_tree(&self, e: ExprId) -> bool {
        self.lookup_call(e).is_some_and(|(name, _)| name == "BTreeMap::get_mut")
    }

    /// The same for a tree, which lends no value to be changed: it is taken out, and put back.
    pub fn tree_value(&mut self, args: &[ExprId], span: Span) -> R<(String, String)> {
        let map = self.et(args[0]).peel_refs();
        let ty::Adt(_, kinds) = map.kind() else { return no(span, "a `&mut` into this map") };
        let (key, value) = (kinds.type_at(0), kinds.type_at(1));
        // Of two paths that are equal but not the same, the map keeps its own.
        if self.tr.refers(key) || self.tr.refers(value) || key.walk().any(|a| self.is_name(a)) {
            return no(span, format!("a `&mut` to a value in `{map}`"));
        }
        self.no_array_key(map, "a `&mut` to a value", span)?;
        let texts = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        let place = self.settled_place(&texts[0])?;
        let sought = self.sought_key(texts[1].clone(), self.et(args[1]), key, true, span)?;
        let (key_type, shown) = (self.tr.kept(key, span)?, self.tr.kept(value, span)?);
        let name = self.temp("key", &key_type, &unsuffixed(&sought));
        let taken = self.temp("taken", &format!("Vec<{shown}>"), "[]");
        let v = self.fresh("v");
        self.push(format!("if std.BTreeMap.remove(mut {place}, {name}) is .Some({v}) {{ {taken}.push(move {v}) }}"));
        let given = if self.tr.is_copy(key) { name } else { format!("{name}.clone()") };
        let back = format!("for {v} in move {taken} {{ std.BTreeMap.insert(mut {place}, {given}, move {v}) }}");
        self.found_in.insert(back.clone(), vec![place]);
        self.refills.push((self.loops.len(), back));
        Ok((format!("{taken}.len() > 0"), format!("{taken}[0]")))
    }

    /// A function's body that ends in `map.get_mut(k)`, with only that to return.
    pub fn whole_lookup(&mut self, body: ExprId, span: Span) -> R<Option<(String, String)>> {
        let thir = self.thir.clone();
        let mut last = self.peel(body);
        let mut blocks = Vec::new();
        while let ExprKind::Block { block } = &thir[last].kind
            && let Some(e) = thir[*block].expr
        {
            blocks.push(*block);
            last = self.peel(e);
        }
        let of_map = self.lookup_call(last).is_some_and(|(name, _)| name == "HashMap::get_mut");
        if !of_map || crate::exprs::has_return(&thir) {
            return Ok(None);
        }
        let open = self.refills.len();
        for block in blocks {
            self.statements(&thir[block].stmts, thir[block].span)?;
        }
        let found = self.mut_lookup(last)?;
        if self.refills.len() != open {
            return no(span, "a lookup in a map while a value is taken out");
        }
        Ok(found)
    }

    // `Some(Some(x))` on a lookup

    /// Whether a pattern looks into what `first_mut` and its kind find.
    pub fn nested_lookup(&self, pat: &Pat<'tcx>, e: ExprId) -> bool {
        self.is_mut_lookup(e)
            && matches!(&pat.kind, PatKind::Variant { subpatterns, .. }
                if subpatterns.first().is_some_and(|s| !irrefutable(deref(&s.pattern, option_item(self.et(e))).0)))
    }

    /// `if let Some(Some(x)) = v.first_mut()`, with nothing to do if it doesn't match.
    pub fn take_nested(
        &mut self,
        pat: &Pat<'tcx>,
        e: ExprId,
        yes: impl FnOnce(&mut Self) -> R<Vec<String>>,
    ) -> R<String> {
        let PatKind::Variant { subpatterns, .. } = &pat.kind else { unreachable!() };
        let (cond, place) = self.mut_lookup(e)?.unwrap();
        let place = self.settled_place(&place)?;
        let t = option_item(self.et(e)).peel_refs();
        let vars = self.vars.clone();
        let (shown, conds, back, lets, changed) = self.taking(&subpatterns[0].pattern, &place, t)?;
        let shown = if conds.is_empty() { shown } else { format!("{shown} if {}", conds.join(" && ")) };
        let lines = self.taken_arm(back, lets, changed, false, None, yes)?;
        self.vars = vars;
        let rest = self.fresh("rest");
        let other = if self.tr.is_copy(t) && self.tr.refers(t) {
            arm("_", Vec::new(), false)
        } else {
            arm(&rest, vec![format!("{place} = {}", self.passed(&rest, t))], false)
        };
        let head = if self.tr.is_copy(t) {
            place
        } else if self.tr.adt_is(t, "Option") {
            format!("std.mem.replace(mut {place}, .None)")
        } else {
            // Blood takes only an element out of a list that leaves another in its place.
            return no(self.span(e), "this pattern on an element of a list");
        };
        Ok(format!("if {cond} {{\nmatch {head} {{\n{}\n{other}\n}}\n}}", arm(&shown, lines, false)))
    }

    // `{:x?}`

    /// What sets the names of helpers for `{:x?}` apart.
    pub fn hex_mark(&self) -> &'static str {
        match self.hex {
            None => "",
            Some(false) => "_hex",
            Some(true) => "_upper_hex",
        }
    }

    /// `{:x?}` of an integer inside a value. `None` if the type shows none itself.
    pub fn hex_line(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<Option<String>> {
        let Some(upper) = self.hex else { return Ok(None) };
        let digits = match t.kind() {
            ty::Uint(_) if self.is_wide(t) => format!("rs.U128.digits({x}, 16, {upper})"),
            ty::Int(_) | ty::Uint(_) => {
                let Some(name) = self.int_name(t) else { return no(span, format!("`{{:x?}}` of `{t}`")) };
                // It shows the bits.
                let unsigned = name.replace('i', "u");
                let bits = if unsigned == name { x.to_owned() } else { format!("{}.to_{unsigned}()", atom(x)) };
                let bits = if unsigned == "u64" { bits } else { format!("{}.to_u64()", atom(&bits)) };
                format!("rs.digits({bits}, 16, {upper})")
            }
            ty::Bool | ty::Str | ty::Char | ty::Tuple(_) | ty::Slice(_) | ty::Array(..) => return Ok(None),
            ty::Adt(def, _) if def.did().is_local() && !self.by_hand(t) => return Ok(None),
            ty::Adt(..)
                if ["String", "Vec", "Box", "Option", "Result", "NonZero", "Range"]
                    .iter()
                    .any(|name| self.tr.adt_is(t, name)) =>
            {
                return Ok(None);
            }
            _ => return no(span, format!("`{{:x?}}` of `{t}`")),
        };
        Ok(Some(format!("rs.push_hex(mut {out}, {digits}, {alternate})")))
    }

    // Functions

    /// `name(args)` for arguments that are at hand, as a function passed by its name gets them.
    pub fn gap_item(
        &mut self,
        name: &str,
        args: &[(String, Ty<'tcx>)],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let Some((x, t)) = args.first() else { return Ok(None) };
        let result = self.tr.adt_is(*t, "Result");
        if name == "Path::new" || name == "OsStr::new" {
            return self.name_bytes(x, *t, span).map(Some);
        }
        if name == "Error::msg" && self.tr.is_anyhow(output) {
            return self.message_error(x, *t, span).map(Some);
        }
        if name == "CStr::to_bytes" {
            return Ok(Some(x.clone()));
        }
        let good = match name {
            "Option::unwrap_or_default" => ("Some", "v"),
            "Result::unwrap_or_default" | "Result::ok" => ("Ok", "v"),
            "Result::err" => ("Err", "v"),
            _ => return Ok(None),
        };
        let bad = match (result, good.0) {
            (false, _) => ("None", ""),
            (_, "Err") => ("Ok", "_"),
            _ => ("Err", "_"),
        };
        let subject = self.passed(x, *t);
        let default = name.ends_with("default");
        let item = if default { output } else { generic_first(output) };
        let text = self.fork(
            &subject,
            good,
            |cx, v| {
                let v = cx.passed(v, item);
                Ok(if default { v } else { format!(".Some({v})") })
            },
            bad,
            |cx, _| if default { cx.default_of(output, span) } else { Ok(".None".into()) },
        )?;
        let shown = self.tr.ty(output, span)?;
        Ok(Some(self.kept("found", &shown, &text, output)))
    }

    /// `a..=b` in a variable, which iteration may have used up.
    fn inclusive_contains(&mut self, args: &[ExprId], span: Span) -> R<Option<String>> {
        let range = self.borrowed_arg(args[0]);
        if !self.is_place(range) {
            return Ok(None);
        }
        let of = self.et(args[1]).peel_refs();
        if self.int_name(of).is_none() && !self.is_wide(of) {
            return no(span, format!("`RangeInclusive::contains` of `{of}`"));
        }
        let range = self.place(range)?;
        let x = self.view(args[1])?;
        let x = self.hold(&x, of, "x", span)?;
        let x = if is_literal(&x) { unsuffixed(&x) } else { x };
        Ok(Some(format!(
            "({x} >= {range}.start && (if {range}.open {{ {x} <= {range}.end }} else {{ {x} < {range}.end }}))"
        )))
    }

    pub fn gap_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        macro_rules! texts {
            () => {
                self.operands(args, |cx, _, e| cx.val(e))?
            };
        }
        Ok(Some(match name {
            "RangeInclusive::contains" => return self.inclusive_contains(args, span),
            "ControlFlow::is_break" | "ControlFlow::is_continue" => {
                let x = self.steady(args[0])?;
                format!("{} is .{}(_)", atom(&x), if name.ends_with("break") { "Break" } else { "Continue" })
            }
            "ControlFlow::continue_value" | "ControlFlow::break_value" => {
                let (good, bad) =
                    if name.starts_with("ControlFlow::c") { ("Continue", "Break") } else { ("Break", "Continue") };
                let text = self.val(args[0])?;
                let item = crate::models::generic_first(output);
                let text = self.fork(
                    &text,
                    (good, "v"),
                    |cx, v| Ok(format!(".Some({})", cx.passed(v, item))),
                    (bad, "_"),
                    |_, _| Ok(".None".into()),
                )?;
                let shown = self.tr.ty(output, span)?;
                self.kept("found", &shown, &text, output)
            }
            "str::split_at_checked" | "slice::split_at_checked" => {
                let texts = texts!();
                let of = self.et(args[0]);
                let shown = self.tr.ty(of, span)?;
                let x = if self.is_path(&texts[0]) && !texts[0].contains('.') {
                    texts[0].clone()
                } else {
                    self.temp("whole", &shown, &texts[0])
                };
                let at = if is_literal(&texts[1]) { unsuffixed(&texts[1]) } else { self.temp("at", "u64", &texts[1]) };
                let test = if name.starts_with("str") {
                    format!("rs.is_boundary({x}, {at})")
                } else {
                    format!("{at} <= {x}.len()")
                };
                let shown = self.tr.ty(output, span)?;
                let parts = format!("({x}[0..{at}], {x}[{at}..{x}.len()])");
                self.temp("parts", &shown, &format!("if {test} {{ .Some({parts}) }} else {{ .None }}"))
            }
            "raw::from_ref" if output.peel_refs().builtin_index().is_some_and(|t| self.tr.is_copy(t)) => {
                let shown = self.tr.ty(output, span)?;
                let x = texts!().remove(0);
                self.temp("one", &shown, &format!("[{x}]"))
            }
            "raw::from_ref"
                if output.peel_refs().builtin_index().is_some_and(|t| t.is_freeze(self.tr.tcx, self.tr.env())) =>
            {
                let t = output.peel_refs().builtin_index().unwrap();
                let shown = self.tr.ty(output, span)?;
                let x = self.view(args[0])?;
                let x = self.hold(&x, self.et(args[0]), "one", span)?;
                let same = match self.remade(&x, t, span)? {
                    Some(same) => same,
                    // Blood has no slice of one value elsewhere, and nobody can tell a copy from it.
                    None if matches!(self.tr.dropped(t), Dropped::Never) => {
                        self.cloneable(t, span)?;
                        self.clone_text(&x, t, span)?
                    }
                    None => return no(span, format!("a slice of one `{t}`")),
                };
                self.temp("one", &shown, &format!("[{same}]"))
            }
            "Vec::try_reserve" | "Vec::try_reserve_exact" => {
                let item = generic_first(self.et(args[0]).peel_refs());
                let env = self.tr.env().as_query_input(item);
                let Ok(layout) = self.tr.tcx.layout_of(env) else { return no(span, "a type without a size") };
                let list = self.mut_place(args[0])?;
                let more = unsuffixed(&self.val(args[1])?);
                let shown = self.tr.ty(output, span)?;
                self.temp("room", &shown, &format!("rs.try_reserve(mut {list}, {more}, {})", layout.size.bytes()))
            }
            "str::make_ascii_uppercase" | "str::make_ascii_lowercase" => {
                let place = self.mut_place(args[0])?;
                if place.contains("..") || !self.is_path(&place) {
                    return no(span, format!("`{name}` of a part of a text"));
                }
                let to = if name.ends_with("uppercase") { "upper" } else { "lower" };
                self.push(format!("{place} = std.text.ascii_{to}_str({place})"));
                "()".into()
            }
            // Blood takes the result of a view for a view.
            "str::to_ascii_uppercase" | "str::to_ascii_lowercase" => {
                let x = texts!().remove(0);
                let x = if x.starts_with('"') { x } else { owned_text(&x) };
                format!("std.text.ascii_{}_str({x})", if name.ends_with("uppercase") { "upper" } else { "lower" })
            }
            "slice::to_ascii_uppercase" | "slice::to_ascii_lowercase" => {
                let to = if name.ends_with("uppercase") { "upper" } else { "lower" };
                format!("rs.{to}_bytes({})", texts!()[0])
            }
            "Utf8Error::valid_up_to" => format!("{}.valid", atom(&texts!()[0])),
            "slice::trim_ascii" => format!("rs.trim_ascii_start(rs.trim_ascii_end({}))", texts!()[0]),
            "slice::trim_ascii_start" => format!("rs.trim_ascii_start({})", texts!()[0]),
            "slice::trim_ascii_end" => format!("rs.trim_ascii_end({})", texts!()[0]),
            "str::is_char_boundary" => {
                let texts = texts!();
                format!("rs.is_boundary({}, {})", texts[0], texts[1])
            }
            "Duration::as_secs_f64" => format!("rs.as_secs_f64({})", texts!()[0]),
            "int::rem_euclid" if output.kind() == &ty::Int(ty::IntTy::I128) => {
                let texts = texts!();
                format!("rs.I128.rem_euclid({}, {})", texts[0], texts[1])
            }
            "int::div_ceil" if output.kind() == &ty::Uint(ty::UintTy::U128) => {
                let texts = texts!();
                format!("rs.U128.div_ceil({}, {})", texts[0], texts[1])
            }
            "hint::cold_path" => "()".into(),
            "hint::select_unpredictable" => {
                let texts = texts!();
                let cond = self.temp("first", "bool", &texts[0]);
                // Both values are made, whichever is taken.
                let a = self.hold(&texts[1], output, "a", span)?;
                let b = self.hold(&texts[2], output, "b", span)?;
                let shown = self.tr.ty(output, span)?;
                let (a, b) = (self.passed(&a, output), self.passed(&b, output));
                self.kept("selected", &shown, &format!("if {cond} {{ {a} }} else {{ {b} }}"), output)
            }
            "CStr::from_bytes_until_nul" => {
                let texts = texts!();
                let shown = self.tr.ty(output, span)?;
                self.temp("found", &shown, &format!("rs.until_nul({})", texts[0]))
            }
            "CStr::to_bytes" | "CStr::count_bytes" => {
                let x = self.val(args[0])?;
                if name.ends_with("to_bytes") { x } else { format!("{}.len()", atom(&x)) }
            }
            _ => return Ok(None),
        }))
    }

    /// Iterators over what a function finds.
    pub fn gap_pipe(&mut self, name: &str, args: &[ExprId], item: Ty<'tcx>) -> R<Option<Pipe<'tcx>>> {
        let src = match name {
            "char::to_uppercase" | "char::to_lowercase" => {
                let (c, to) = (self.val(args[0])?, name.trim_start_matches("char::to_").trim_end_matches("case"));
                Src::Owned { vec: self.temp(to, "Vec<u32>", &format!("rs.to_{to}case({c})")) }
            }
            _ => match self.outside_source(name, args)? {
                Some(src) => src,
                None => return Ok(None),
            },
        };
        let live = matches!(src, Src::Local { .. });
        Ok(Some(Pipe { src, stages: Vec::new(), item, from: item, live }))
    }
}

/// The patterns that an arm stands for: Blood wants names in only one at a time.
fn alternatives<'a, 'tcx>(pat: &'a Pat<'tcx>) -> Vec<&'a Pat<'tcx>> {
    match &pat.kind {
        PatKind::Or { pats } if binds(pat) => pats.iter().collect(),
        _ => vec![pat],
    }
}

/// Loops over a list of `&mut`, which Blood doesn't have.
impl<'tcx> Cx<'_, 'tcx> {
    /// `for place in [&mut a, &mut b] { body }`, with the body written out for each of them.
    pub fn loop_over_places(
        &mut self,
        list: ExprId,
        pat: &Pat<'tcx>,
        body: ExprId,
        scopes: &[Target],
        span: Span,
    ) -> R<bool> {
        let (mut list, mut numbered) = (self.peel(list), false);
        while let Some((name, args)) = self.lookup_call(list)
            && matches!(name.as_str(), "IntoIterator::into_iter" | "Iterator::enumerate")
            && !(numbered && name == "Iterator::enumerate")
        {
            numbered |= name == "Iterator::enumerate";
            list = self.peel(args[0]);
        }
        let thir = self.thir.clone();
        let ExprKind::Array { fields } = &thir[list].kind else { return Ok(false) };
        let lent = |t: Ty<'tcx>| t.ref_mutability() == Some(ty::Mutability::Mut);
        let item = self.et(list).builtin_index().unwrap();
        if !lent(item) && !matches!(item.kind(), ty::Tuple(ts) if ts.iter().any(lent)) {
            return Ok(false);
        }
        let there = thir[body].span;
        let jumps = thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Break { label, .. } | ExprKind::Continue { label } => {
                there.contains(e.span) && scopes.contains(&Target::Scope(*label))
            }
            _ => false,
        });
        if jumps {
            return no(span, "a jump in a loop over a list of `&mut`");
        }
        let (count, inner) = match &pat.kind {
            PatKind::Leaf { subpatterns } if numbered && subpatterns.len() == 2 => {
                (Some(&subpatterns[0].pattern), &subpatterns[1].pattern)
            }
            _ if numbered => return no(span, "a pattern for a numbered `&mut`"),
            _ => (None, pat),
        };
        // Rust makes the whole list first.
        let vars = self.vars.clone();
        let mut turns = Vec::new();
        for (i, &field) in fields.iter().enumerate() {
            self.vars = vars.clone();
            if let Some(count) = count {
                self.bind(count, &format!("{i}u64"), self.tr.tcx.types.usize)?;
            }
            self.bind_expr(inner, field)?;
            turns.push(self.vars.clone());
        }
        for turn in turns {
            self.vars = turn;
            let lines = self.body(body, true)?;
            self.out.extend(lines);
        }
        self.vars = vars;
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::{acts, one_of, same_side, single_turn_only};

    #[test]
    fn only_the_turn_itself_ends() {
        let cases = [
            ("if a {\ncontinue\n}", "if a {\nbreak\n}"),
            ("for x in y {\ncontinue\n}\ncontinue", "for x in y {\ncontinue\n}\nbreak"),
            (
                "let a = loop { if b { continue }\n}\nif c { continue }",
                "let a = loop { if b { continue }\n}\nif c { break }",
            ),
            ("if a == \"for {\" {\ncontinue\n}", "if a == \"for {\" {\nbreak\n}"),
            ("for x in match y { _ => z } {\ncontinue\n}", "for x in match y { _ => z } {\ncontinue\n}"),
            ("print(\"continue\")\ndiscontinue(continued)", "print(\"continue\")\ndiscontinue(continued)"),
        ];
        for (from, to) in cases {
            assert_eq!(single_turn_only(from), to);
        }
    }

    #[test]
    fn texts_are_read_as_code() {
        assert!(acts("f(x)? == 1") && acts("f(mut x)") && acts("g(\"\\\"\", move x)"));
        assert!(!acts("x == \"mut ? move\"") && !acts("immutable(x)"));
        assert_eq!(one_of("[47u32, 45u32]").unwrap(), "{ (c: u32) -> bool => c == 47 || c == 45 }");
        assert!(one_of("[x]").is_none() && one_of("set").is_none());
        assert!(same_side("0u32", "55295") && same_side("57344", "1114111"));
        assert!(!same_side("0", "57344") && !same_side("lo", "65"));
    }
}

/// Whether a view is chosen by a `match` on an enum of the crate with an arm like `.One(x) => x`. With a type
/// at the variable, Blood takes `x` for a borrow of the arm's own variable.
pub fn lends_payload(t: &str, value: &str) -> bool {
    t.strip_prefix("view ").is_some_and(|of| of != "str")
        && value.starts_with("match ")
        && value.lines().any(|line| {
            line.trim().split_once(" => ").is_some_and(|(pat, body)| {
                let own = ![".Some(", ".Ok(", ".Err("].iter().any(|k| pat.starts_with(k));
                own && pat.starts_with('.')
                    && pat.split_once('(').is_some_and(|(_, x)| x.strip_suffix(')') == Some(body))
            })
        })
}
