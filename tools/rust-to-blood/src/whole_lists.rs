//! `for x in list` for an iterator over a list of tuples that one loop reads from start to end.
//!
//! An iterator in a variable is an index and an end. Where only one loop uses them, that loop
//! reads like the one in Rust, and Blood sees that the items are views of the list.
use crate::exprs::is_name;
use crate::gaps::{mentions, single_turn_only};
use crate::turns::end_of;

/// The loops of a function whose index nothing else uses.
pub fn plain_loops(own: &mut Vec<String>) {
    if !own.iter().any(|l| l.contains(": u64 = 0")) {
        return;
    }
    let mut lines: Vec<String> = own.iter().flat_map(|l| l.split('\n')).map(str::to_owned).collect();
    let mut changed = false;
    let mut start = 0;
    while start + 1 < lines.len() {
        if let Some((first, item, list)) = plain_loop(&lines, start) {
            lines.splice(first..first + 6, [format!("for {item} in {list} {{")]);
            lines.drain(start..start + 2);
            changed = true;
        } else {
            start += 1;
        }
    }
    if changed {
        *own = lines;
    }
}

/// Where the loop starts that goes with the index at `start`, and the names of its item and list.
fn plain_loop(lines: &[String], start: usize) -> Option<(usize, String, String)> {
    let at = lines[start].trim().strip_prefix("let ")?.strip_suffix(": u64 = 0").filter(|at| is_name(at))?;
    let (end, list) = lines[start + 1].trim().strip_prefix("let ")?.split_once(": u64 = ")?;
    let list = list.strip_suffix(".len()").filter(|list| list.split('.').all(is_name))?;
    let uses = |name: &str| lines.iter().filter(|l| mentions(l, name)).count();
    // The `let`, the test, the item and the step. The name is no other variable's in this function.
    if uses(at) != 4 || uses(end) != 2 {
        return None;
    }
    let test = lines.iter().position(|l| l.trim() == format!("if {at} >= {end} {{"))?;
    let part = |n: usize| lines.get(test + n).map(|l| l.trim());
    if test < start + 3 || lines[test - 1].trim() != "loop {" || part(1) != Some("break") || part(2) != Some("}") {
        return None;
    }
    let (item, of) = part(3)?.strip_prefix("let ")?.split_once(": ")?;
    // The variable of a `for` has no type. For anything else than a tuple, Blood needs the one written here.
    if !of.starts_with("view (")
        || of.split_once(" = ")?.1 != format!("{list}[{at}]")
        || part(4)? != format!("{at} += 1")
    {
        return None;
    }
    // Without the type, an item of numbers alone is no view to make a copy from.
    if lines[test..].iter().any(|l| l.contains(&format!("{item}.to_owned()"))) {
        return None;
    }
    // Any block around the loop that the index is outside of has one turn.
    let first = test - 1;
    let root = list.split('.').next()?;
    for n in start + 2..first {
        let line = lines[n].trim();
        if line.contains(&format!("mut {root}"))
            || line.contains(&format!("move {root}"))
            || line.starts_with(&format!("{root} = "))
        {
            return None;
        }
        if !line.ends_with('{') {
            continue;
        }
        let close = end_of(lines, n)?;
        if close < first {
            continue;
        }
        let body = &lines[n + 1..close];
        let last = body.last()?.trim();
        let once = line.ends_with("loop {")
            && ["break", "return"].iter().any(|k| last.split(' ').next() == Some(k))
            && single_turn_only(&body.join("\n")) == body.join("\n");
        if !once && !line.starts_with("if ") && line != "} else {" {
            return None;
        }
    }
    Some((first, item.to_owned(), list.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::plain_loops;

    const HEAD: &str = "let at: u64 = 0\nlet end: u64 = xs.len()";
    const LOOP: &str = "loop {\nif at >= end {\nbreak\n}\nlet x: view (str, u64) = xs[at]\nat += 1\nuse(x)\n}";

    fn made(text: &str) -> String {
        let mut lines = vec![text.to_owned()];
        plain_loops(&mut lines);
        lines.join("\n")
    }

    #[test]
    fn only_a_loop_that_starts_once_goes_over_the_list() {
        let plain = "for x in xs {\nuse(x)\n}";
        assert_eq!(made(&format!("{HEAD}\n{LOOP}")), plain);
        let once = |last: &str| format!("{HEAD}\nlet y = loop {{\n{LOOP}\n{last}\n}}");
        assert_eq!(made(&once("break 1")), format!("let y = loop {{\n{plain}\nbreak 1\n}}"));
        for same in [
            once("next()"),
            format!("{HEAD}\nfor y in ys {{\n{LOOP}\n}}"),
            format!("{HEAD}\n{LOOP}\nuse(at)"),
            format!("{HEAD}\nchange(mut xs)\n{LOOP}"),
            format!("{HEAD}\n{}", LOOP.replace("view (str, u64)", "Section")),
            format!("{HEAD}\n{}", LOOP.replace("use(x)", "use(x.to_owned())")),
        ] {
            assert_eq!(made(&same), same);
        }
    }
}
