//! Numbers that the closure of a search reads, in a function that is given a closure itself.
//! If such a number is declared in a branch or a loop, Blood takes it that a later call of the
//! function's own closure reads it before it is set.

use crate::exprs::{Clo, Cx, Var};
use crate::gaps::mentions;
use crate::turns::{end_of, opened};

/// The searches in lists that Blood has a closure for.
const SEARCHES: [&str; 2] = ["std.slice.partition_point(", "rs.binary_search("];

impl Cx<'_, '_> {
    /// Declare those numbers where the function starts.
    pub fn declare_searched(&self, own: &mut Vec<String>) {
        let given = self.vars.values().any(|v| matches!(v, Var::Closure(Clo::Param { .. })));
        if !given || !own.iter().any(|l| SEARCHES.iter().any(|s| l.contains(s))) {
            return;
        }
        let mut lines: Vec<String> = own.iter().flat_map(|l| l.split('\n')).map(str::to_owned).collect();
        let mut read: Vec<String> = Vec::new();
        for (at, line) in lines.iter().enumerate() {
            let Some(start) = SEARCHES.iter().find_map(|s| line.find(s)) else { continue };
            let Some(closure) = line[start..].find("{ (") else { continue };
            read.push(line[start + closure..].to_owned());
            if line.ends_with('{') {
                read.extend(lines[at + 1..=end_of(&lines, at).unwrap_or(at)].iter().cloned());
            }
        }
        let mut depth = 0i64;
        let mut first = Vec::new();
        for at in 0..lines.len() {
            let inside = depth > 0;
            depth += opened(&lines[at]);
            let Some((name, rest)) = lines[at].trim_start().strip_prefix("let ").and_then(|l| l.split_once(": "))
            else {
                continue;
            };
            let Some((shown, value)) = rest.split_once(" = ") else { continue };
            let number = matches!(shown, "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64");
            let again = format!("let {name}: ");
            if inside
                && number
                && read.iter().any(|l| mentions(l, name) && !l.trim_start().starts_with(&again))
                && lines.iter().filter(|l| l.trim_start().starts_with(&again)).count() == 1
                && !read.iter().any(|l| l.trim_start().starts_with(&again))
            {
                first.push(format!("let {name}: {shown} = 0"));
                lines[at] = format!("{name} = {value}");
            }
        }
        if !first.is_empty() {
            first.extend(lines);
            *own = first;
        }
    }
}

impl Cx<'_, '_> {
    /// Open the values of a map for a change only after the last line that reads another field of the struct
    /// that has the map: Blood takes the open values for all of the struct. Until then they are only read.
    pub fn open_values_late(&mut self, own: &mut Vec<String>) {
        const OPEN: &str = " = std.Map.values_view_mut(mut ";
        if !own.iter().any(|l| l.contains(OPEN)) {
            return;
        }
        let mut lines: Vec<String> = own.iter().flat_map(|l| l.split('\n')).map(str::to_owned).collect();
        let mut at = 0;
        while at < lines.len() {
            let open = lines[at].clone();
            at += 1;
            let Some((values, place)) = open.trim().strip_prefix("let ").and_then(|l| l.split_once(OPEN)) else {
                continue;
            };
            let place = place.trim_end_matches(')');
            let Some((whole, _)) = place.split_once('.') else { continue };
            // The lines of the same block, and where each of the statements in it ends.
            let (mut depth, mut end, mut last) = (0, at, None);
            for (n, line) in lines.iter().enumerate().skip(at) {
                depth += opened(line);
                if depth < 0 {
                    break;
                }
                if mentions(line, whole) {
                    last = Some(n);
                }
                if depth == 0 && last.is_some_and(|last| last >= end) {
                    end = n + 1;
                }
            }
            if last.is_none_or(|last| last >= end) {
                continue;
            }
            let (count, item) = (format!("{values}.len()"), format!(" in {values}["));
            let reads = |l: &String| {
                let rest = l.replace(&count, "");
                !mentions(&rest, values) || rest.trim_start().starts_with("for ") && rest.contains(&item)
            };
            let changes = |l: &String| l.contains(&format!("mut {whole}")) || l.trim_start().starts_with(whole);
            if !lines[at..end].iter().all(reads) || lines[at..end].iter().any(changes) {
                continue;
            }
            let values = values.to_owned();
            lines[at - 1] = open.replace("values_view_mut(mut ", "values_view(");
            let seen = self.fresh("seen");
            for line in &mut lines[at - 1..end] {
                *line = line.replace(&format!("let {values} = "), &format!("let {seen} = "));
                *line = line.replace(&count, &format!("{seen}.len()")).replace(&item, &format!(" in {seen}["));
            }
            lines.insert(end, open);
        }
        *own = lines;
    }
}
