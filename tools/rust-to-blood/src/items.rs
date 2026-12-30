//! `&mut v[i]`, which Rust checks where it is made. In Blood such a reference is the text of the place,
//! which is checked only where it is read or changed.
use crate::exprs::{Cx, Var, bracket, is_literal, split_slice};
use crate::pats::is_mut_ref;
use crate::tr::R;
use rustc_middle::thir::{ExprId, Pat, PatKind};

impl<'tcx> Cx<'_, 'tcx> {
    /// The place of a `&mut` that may never be used, with its indexes checked.
    pub fn lent_item(&mut self, e: ExprId) -> R<String> {
        self.lent_items.clear();
        let place = self.mut_place(e)?;
        match self.lent_items.is_empty() {
            true => Ok(place),
            false => self.checked_item(&place),
        }
    }

    /// The same for the place that a pattern without parts bound to `init`.
    pub fn check_lent(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<()> {
        let Some(place) = self.lent_items.pop() else { return Ok(()) };
        self.lent_items.clear();
        if !is_mut_ref(self.et(init)) {
            return Ok(());
        }
        let place = match &pat.kind {
            PatKind::Wild => {
                let place = self.checked_item(&place)?;
                if let Some((list, low, high)) = split_slice(&place) {
                    let low = if low.is_empty() { "0".into() } else { low };
                    let high = if high.is_empty() { format!("{list}.len()") } else { high };
                    self.push(format!("rs.check_range({low}, {high}, {list}.len())"));
                }
                return Ok(());
            }
            PatKind::Binding { var, subpattern: None, .. } => match self.vars.get(&var.0) {
                Some(Var::Text(text)) => text.clone(),
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        self.checked_item(&place).map(|_| ())
    }

    /// Checks the indexes in a place, and gives it with each index worked out.
    pub fn checked_item(&mut self, place: &str) -> R<String> {
        let place = self.settled_place(place)?;
        let mut from = 0;
        while let Some(open) = place[from..].find('[').map(|at| from + at) {
            let close = bracket(&place, open);
            let (list, index) = (&place[..open], &place[open + 1..close]);
            // A range is checked where it is taken.
            if !index.contains("..") && (is_literal(index) || crate::exprs::is_name(index)) {
                self.push(format!("rs.check_index({index}, {list}.len())"));
            }
            from = close;
        }
        Ok(place)
    }
}
