//! Loops over structs whose views are needed after the turn. Blood ties those to the variable
//! of a `for x in list`, but not to one that a turn takes from `list[i]`.

use crate::exprs::Cx;
use crate::gaps::mentions;
use rustc_middle::ty::{self, Mutability, Ty};

/// How many more braces a line opens than it closes.
pub fn opened(line: &str) -> i64 {
    // Every other part is outside of the quotes.
    let line = line.replace("\\\\", "").replace("\\\"", "");
    line.split('"').step_by(2).map(|code| code.matches('{').count() as i64 - code.matches('}').count() as i64).sum()
}

/// The line that ends the block that line `at` opens.
pub fn end_of(lines: &[String], at: usize) -> Option<usize> {
    let mut depth = 0i64;
    for (n, line) in lines.iter().enumerate().skip(at) {
        depth += opened(line);
        if depth <= 0 {
            return Some(n);
        }
    }
    None
}

/// Whether a list gets `name` as a view, by itself or through another name.
fn gathered(lines: &[String], name: &str) -> bool {
    lines.iter().enumerate().any(|(n, line)| {
        let line = line.trim();
        let added = line.contains(".insert(mut ") && line.ends_with(&format!(", {name})"));
        if added || [format!(".push({name})"), format!(".push({name}.clone())")].iter().any(|end| line.ends_with(end)) {
            return true;
        }
        let other = line.strip_prefix("let ").and_then(|l| l.split_once(": "));
        let other = other.filter(|(_, rest)| {
            let part = rest.split_once(&format!(" = {name}")).map(|(_, part)| part);
            // Views of texts are the other way around: those last only from a `for x in list`.
            let kept = rest.starts_with(['v', '[']) && !rest.starts_with("view str");
            kept && part.is_some_and(|p| p.is_empty() || p.starts_with(['.', '[']))
        });
        other.is_some_and(|(other, _)| gathered(&lines[n + 1..], other))
    })
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Reads a list that a function is lent by its own name, not by a struct that holds it, where another
    /// field of the struct changes later: Blood ties what is found by the struct to all of that.
    pub fn read_lent(&self, own: &mut [String]) {
        let lines: Vec<&str> = own.iter().flat_map(|l| l.lines()).map(str::trim).collect();
        let mut read: Vec<(String, String)> = Vec::new();
        for (at, line) in lines.iter().enumerate() {
            let Some((name, rest)) = line.strip_prefix("let ").and_then(|l| l.split_once(": ")) else { continue };
            let Some((shown, value)) = rest.split_once(" = ") else { continue };
            let Some(fields) = value.strip_prefix(&format!("{shown} {{ ")).and_then(|v| v.strip_suffix(" }")) else {
                continue;
            };
            let after = &lines[at + 1..];
            let whole = |l: &&str| l.contains(&format!("mut {name}")) || l.starts_with(&format!("{name} = "));
            let set = |field: &str| after.iter().any(|l| l.starts_with(&format!("{name}.{field} = ")));
            if after.iter().any(whole) {
                continue;
            }
            let fields: Vec<(&str, &str)> = fields.split(", ").filter_map(|f| f.split_once(": ")).collect();
            if !fields.iter().any(|(field, _)| set(field)) {
                continue;
            }
            let seen =
                after.iter().filter_map(|l| l.strip_prefix("let ")?.strip_suffix(&format!(": view {shown} = {name}")));
            let names: Vec<&str> = seen.chain([name]).collect();
            for (field, value) in fields {
                let list = self.params.iter().any(|(p, t)| p == value && t.is_ref() && t.peel_refs().is_slice());
                if list && self.fixed.contains(value) && !set(field) {
                    read.extend(names.iter().map(|n| (format!("{n}.{field}"), value.to_owned())));
                }
            }
        }
        // The same characters in a text must stay.
        let quoted = |place: &str| own.iter().flat_map(|l| l.lines()).any(|l| l.contains('"') && l.contains(place));
        read.retain(|(place, _)| !quoted(place));
        for (place, value) in read {
            for line in own.iter_mut() {
                let mut out = String::new();
                let mut rest = line.as_str();
                while let Some(at) = rest.find(&place) {
                    let end = at + place.len();
                    let part = |c: char| c.is_alphanumeric() || c == '_';
                    let inside = rest[..at].ends_with(|c| part(c) || c == '.') || rest[end..].starts_with(part);
                    out += &rest[..at];
                    out += if inside { &place } else { &value };
                    rest = &rest[end..];
                }
                *line = out + rest;
            }
        }
    }

    /// Owns the text that a `find` in a list of an item of a list gave: Blood ties a view of that to the
    /// loop. Where the text can leave the function, it must stay a view.
    pub fn keep_found_text(&mut self, found: &str) {
        let first = format!("let {found}: Option<view str> = .None");
        let Some(start) = self.out.iter().rposition(|l| *l == first) else { return };
        if self.output().is_some_and(|t| self.tr.refers(t)) {
            return;
        }
        let kept = format!("{found} = .Some(");
        let lines: Vec<&str> = self.out[start..].iter().flat_map(|l| l.lines()).map(str::trim).collect();
        let given = lines.iter().find_map(|l| l.strip_prefix(&kept)?.strip_suffix(')'));
        let nested = given.is_some_and(|given| {
            let owner = lines.iter().find_map(|l| l.strip_prefix(&format!("for {given} in "))?.strip_suffix(" {"));
            let owner = owner.and_then(|o| o.split_once('.')).map(|(owner, _)| format!("let {owner}: view "));
            owner.is_some_and(|owner| lines.iter().any(|l| l.starts_with(&owner)))
        });
        if let (true, Some(given)) = (nested, given.map(str::to_owned)) {
            self.out[start] = format!("let {found}: Option<str> = .None");
            for line in &mut self.out[start + 1..] {
                *line = line.replace(&format!("{kept}{given})"), &format!("{kept}{given}.clone())"));
            }
        }
    }

    /// Note that `name` is an item of a loop over a list of structs.
    pub fn note_turn(&mut self, name: &str, t: Ty<'tcx>, shown: String) {
        let of = t.peel_refs();
        if t.is_ref() && !self.tr.is_copy(of) && self.tr.names_local(of) {
            let ty::Adt(def, args) = of.kind() else { return };
            let arrays =
                def.non_enum_variant().fields.iter().filter(|f| f.ty(self.tr.tcx, args).skip_norm_wip().is_array());
            let arrays = arrays.map(|f| format!("{name}.{} ", crate::tr::field_name(f))).collect();
            self.turns.insert(name.to_owned(), (shown, arrays));
        }
    }

    /// Count through the lists where Blood needs that.
    pub fn count_turns(&mut self, own: &mut Vec<String>) {
        if self.turns.is_empty() {
            return;
        }
        let mut lines: Vec<String> = own.iter().flat_map(|l| l.split('\n')).map(str::to_owned).collect();
        // What the caller lends to change, with views in it that are not of texts alone.
        let texts = |t: Ty<'tcx>| {
            self.tr.adt_is(t, "Vec") && crate::models::generic_first(t).is_ref() && {
                crate::models::generic_first(t).peel_refs().is_str()
            }
        };
        let lent: Vec<String> = (self.params.iter())
            .filter(|(_, t)| t.ref_mutability() == Some(Mutability::Mut) && self.tr.holds_view(t.peel_refs()))
            .filter(|(_, t)| !texts(t.peel_refs()))
            .map(|(name, _)| name.clone())
            .collect();
        let head = |line: &str| {
            let (name, list) = line.trim().strip_prefix("for ")?.strip_suffix(" {")?.split_once(" in ")?;
            Some((name.to_owned(), list.to_owned()))
        };
        let mut wanted: Vec<(usize, String, String)> = Vec::new();
        // From the inside out: a list in an item is as good as the item.
        for at in (0..lines.len()).rev() {
            let Some((name, list)) = head(&lines[at]) else { continue };
            if !self.turns.contains_key(&name) || !self.is_path(&list) {
                continue;
            }
            let Some(end) = end_of(&lines, at) else { continue };
            let body = &lines[at + 1..end];
            let beside = |line: &String| {
                mentions(line, &name) && lent.iter().any(|p| line.contains(&format!("mut {p}")) && mentions(line, p))
            };
            let inner = |(n, _, inside): &(usize, String, String)| {
                (at..end).contains(n) && inside.split(['.', '[']).next() == Some(&name)
            };
            // It ties a copy of an array too, if an item's is compared with it.
            let compared = |line: &String| {
                let parts = &self.turns[&name].1;
                parts.iter().any(|p| [format!("{p}!= "), format!("{p}== ")].iter().any(|p| line.contains(p)))
            };
            // Nor can a list be filtered while something from its items is kept.
            let filtered = lines[end..].iter().any(|l| l.trim_start().starts_with(&format!("{list}.retain(")));
            // An owned copy in a list is no view of the item.
            let copied = self.copied_items.contains(&name).then(|| format!("{name}.clone()"));
            let kept = body.iter().filter(|l| copied.as_ref().is_none_or(|c| !l.contains(c.as_str()))).cloned();
            if filtered
                || gathered(&kept.collect::<Vec<_>>(), &name)
                || body.iter().any(compared)
                || body.iter().any(beside)
                || wanted.iter().any(inner)
            {
                wanted.push((at, name, list));
            }
        }
        if wanted.is_empty() {
            return;
        }
        for (at, name, list) in wanted {
            let i = self.fresh("i");
            let shown = self.turns[&name].0.trim_start_matches("view ");
            lines[at] = format!("for {i} in 0..{list}.len() {{\nlet {name}: view {shown} = {list}[{i}]");
        }
        *own = lines;
    }
}
