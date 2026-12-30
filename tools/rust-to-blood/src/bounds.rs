//! Where the index of a `&mut v[i]` in a variable is checked.
//!
//! The variable is only a name for the place, and Blood checks the index when that is used. Rust
//! does where the reference is made. So the check is written there, unless the next line does it.
use crate::exprs::{Cx, bracket, is_literal, split_slice};
use crate::tr::R;
use rustc_middle::thir::{self, ExprId, PatKind};
use rustc_middle::ty::{self, Ty};

/// Items of lists that are not checked yet, as `(list, index)`.
pub type Unchecked = Vec<(String, String)>;

impl<'tcx> Cx<'_, 'tcx> {
    /// Note that a place has an index in it.
    pub fn note_index(&mut self, of: Ty<'tcx>, index: &str) {
        // rustc has checked a number for an array.
        self.indexes |= !(matches!(of.peel_refs().kind(), ty::Array(..)) && is_literal(index));
    }

    /// The place that `f` finds, and whether its indices are to be checked.
    pub fn with_indices(&mut self, f: impl FnOnce(&mut Self) -> R<String>) -> R<(String, bool)> {
        let outer = std::mem::take(&mut self.indexes);
        let place = f(self);
        let own = std::mem::replace(&mut self.indexes, outer);
        self.indexes |= own;
        Ok((place?, own))
    }

    /// Have the indices checked of the place that `pat` stands for. `whole` is that of a `_`.
    pub fn check_bound(&mut self, pat: &thir::Pat<'tcx>, whole: &str) {
        let mut found = None;
        pat.walk_always(|p| {
            if let (None, PatKind::Binding { var, .. }) = (&found, &p.kind) {
                found = Some(self.var_text(var.0));
            }
        });
        match found {
            Some(Some(text)) => self.check_indices(&text),
            // Something else than a place.
            Some(None) => {}
            None => self.check_indices(whole),
        }
    }

    /// The place of a `&mut` inside a value, or for a closure, with its indices found and checked.
    pub fn lent_item(&mut self, e: ExprId) -> R<String> {
        let (place, indexed) = self.with_indices(|cx| cx.mut_place(e))?;
        if !indexed { Ok(place) } else { self.checked_item(&place) }
    }

    pub fn checked_item(&mut self, place: &str) -> R<String> {
        let place = self.settled_place(place)?;
        self.check_indices(&place);
        self.check_now();
        Ok(place)
    }

    /// Check the range at the end of a place that nothing uses.
    pub fn check_end(&mut self, place: &str) {
        if let Some((list, low, high)) = split_slice(place) {
            let low = if low.is_empty() { "0".into() } else { low };
            let high = if high.is_empty() { format!("{list}.len()") } else { high };
            self.push(format!("rs.check_range({low}, {high}, {list}.len())"));
        }
    }

    pub fn check_indices(&mut self, place: &str) {
        self.check_now();
        let mut from = 0;
        while let Some(open) = place[from..].find('[').map(|at| at + from) {
            let close = bracket(place, open);
            let index = &place[open + 1..close];
            if !index.is_empty() && !index.contains("..") {
                self.unchecked.push((place[..open].to_owned(), index.to_owned()));
            }
            from = close;
        }
    }

    /// Write the checks before the next line, but for those that it makes itself.
    pub fn check_before(&mut self, line: &str) {
        let line = line.lines().next().unwrap_or("").trim_end_matches('{');
        if self.unchecked.last().is_some_and(|(of, index)| reaches(line, &format!("{of}[{index}]"))) {
            self.unchecked.clear();
        }
        self.check_now();
    }

    pub fn check_now(&mut self) {
        for (of, index) in std::mem::take(&mut self.unchecked) {
            self.out.push(format!("rs.check_index({index}, {of}.len())"));
        }
    }
}

/// Whether a line begins by reading or changing `item`, before it calls anything.
fn reaches(line: &str, item: &str) -> bool {
    let Some(at) = line.find(item) else { return false };
    let (before, after) = (&line[..at], &line[at + item.len()..]);
    let calls = after.matches('(').count();
    let whole = !before.ends_with(|c: char| c.is_alphanumeric() || "_.".contains(c));
    whole
        && !before.contains([')', '{', '|'])
        && !before.contains("&&")
        && (calls == 0 || calls == 1 && after.starts_with('.') && !after.contains(" = "))
}
