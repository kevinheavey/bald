//! Identify the rows by their language, independently of state IDs, class
//! numbers, their ordering, and pattern spellings. A match only selects
//! the stronger proof. The checker recomputes transitions on the actual
//! constants in the generated crate.
use super::automaton::Tables;
use std::collections::{BTreeMap, BTreeSet};

impl Tables {
    pub fn alphabet(&self) -> Option<BTreeMap<&'static str, String>> {
        let at = |s: u8, b: u8| {
            let k = self.classes[usize::from(b)];
            self.transitions.get(usize::from(s) + usize::from(k)).copied()
        };
        let start = |b| at(self.accept, b);
        let last = start(0xc2)?;
        let pair = start(0xe1)?;
        let e0 = start(0xe0)?;
        let ed = start(0xed)?;
        let triple = start(0xf1)?;
        let f0 = start(0xf0)?;
        let f4 = start(0xf4)?;
        let all = [last, pair, e0, ed, triple, f0, f4, self.accept, self.reject];
        if BTreeSet::from(all).len() != all.len() {
            return None;
        }
        for b in 0..=255 {
            let (target, value) = match b {
                0..=0x7f => (self.accept, b),
                0xc2..=0xdf => (last, b - 0xc0),
                0xe0 => (e0, 0),
                0xed => (ed, 13),
                0xe1..=0xef => (pair, b - 0xe0),
                0xf0 => (f0, 0),
                0xf4 => (f4, 4),
                0xf1..=0xf3 => (triple, b - 0xf0),
                _ => (self.reject, 0),
            };
            let mask = 255u32.checked_shr(self.classes[usize::from(b)].into())?;
            if start(b)? != target || target != self.reject && (u32::from(b) & mask) != u32::from(value) {
                return None;
            }
            for (s, range, next) in [
                (last, 128..192, self.accept),
                (pair, 128..192, last),
                (e0, 160..192, last),
                (ed, 128..160, last),
                (triple, 128..192, pair),
                (f0, 144..192, pair),
                (f4, 128..144, pair),
            ] {
                if at(s, b)? != if range.contains(&b) { next } else { self.reject } {
                    return None;
                }
            }
        }
        Some(BTreeMap::from([
            ("last", last.to_string()),
            ("pair", pair.to_string()),
            ("e0", e0.to_string()),
            ("ed", ed.to_string()),
            ("triple", triple.to_string()),
            ("f0", f0.to_string()),
            ("f4", f4.to_string()),
        ]))
    }
}
