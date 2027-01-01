//! Produce an inductive set of partial code points for a byte-class DFA.
//! This is a certificate generator. The stock type checker recomputes
//! closure against both compiled constants, independently of this search.
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeSet, VecDeque};

pub(super) struct Tables {
    pub classes: [u8; 256],
    pub transitions: Vec<u8>,
    pub accept: u8,
    pub reject: u8,
}

pub(super) type Window = (u8, u32, u32);

impl Tables {
    pub fn windows(&self) -> Result<Vec<Window>> {
        ensure!(self.accept != self.reject, "indistinguishable final states");
        ensure!(self.classes.iter().all(|&k| k < 32), "byte class outside u32 shift");
        let mut todo = VecDeque::from([(self.accept, 0u32)]);
        let mut live = BTreeSet::new();
        while let Some((state, prefix)) = todo.pop_front() {
            ensure!(prefix < 1 << 26, "prefix overflows the accumulator");
            for (b, &k) in (0u32..).zip(&self.classes) {
                let offset = usize::from(state) + usize::from(k);
                let &target = self.transitions.get(offset).context("incomplete byte transition table")?;
                if target == self.reject {
                    continue;
                }
                let next = if state == self.accept { (255 >> k) & b } else { (prefix << 6) | (b & 63) };
                if target == self.accept {
                    ensure!(char::from_u32(next).is_some(), "transition accepts a non-scalar U+{next:X}");
                } else if live.insert((target, next)) {
                    // Bound the search for unrelated automata. This limit
                    // is never used as an assumption in the proof.
                    ensure!(live.len() <= 65536, "too many partial scalars");
                    todo.push_back((target, next));
                }
            }
        }
        let mut result: Vec<Window> = Vec::new();
        for (s, cp) in live {
            if let Some((prev, _, last)) = result.last_mut()
                && s == *prev
                && cp == *last + 1
            {
                *last = cp;
            } else {
                ensure!(result.len() < 64, "fragmented partial scalars");
                result.push((s, cp, cp));
            }
        }
        // The proof transports whole intervals. For a continuation it
        // suffices to bound the two end points in a *single* target range.
        for &(state, lo, hi) in &result {
            for (b, &k) in (0u32..).zip(&self.classes) {
                let target = self.transitions[usize::from(state) + usize::from(k)];
                let low = lo * 64 + (b & 63);
                let high = hi * 64 + (b & 63);
                if target == self.accept {
                    ensure!(
                        high < 0xD800 || (0xE000..=0x10FFFF).contains(&low) && high <= 0x10FFFF,
                        "accepted interval crosses a scalar boundary"
                    );
                } else if target != self.reject {
                    ensure!(
                        result.iter().any(|&(s, a, z)| s == target && a <= low && high <= z),
                        "partial scalar interval not closed"
                    );
                }
            }
        }
        Ok(result)
    }
}
