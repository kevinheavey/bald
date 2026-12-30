//! A value that a `&mut` in a variable stands for is put back at the end of its block. If its old
//! place is used before that, Rust has ended the borrow, and with it all that were made from it:
//! the value is put back there and then.
use crate::exprs::Cx;

/// Where a refill was kept, and the refills of the same `&mut`.
#[derive(Clone)]
pub struct Kept {
    nest: Vec<u32>,
    group: Vec<String>,
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| w.starts_with(|c: char| !c.is_ascii_digit()))
}

/// The variables that a refill takes its value from.
fn sources(line: &str) -> Vec<String> {
    let line = line.split_once("{ ").filter(|_| line.starts_with("if ")).map_or(line, |l| l.1);
    let value = match line.strip_prefix("std.slice.copy_from(mut ").and_then(|l| l.split_once(", ")) {
        Some((_, value)) => value,
        None => line.split_once(" = ").map_or("", |l| l.1),
    };
    words(value).map(str::to_owned).collect()
}

impl Cx<'_, '_> {
    /// These buffers without those that always run.
    fn turns_of(&self, nest: &[u32]) -> Vec<u32> {
        nest.iter().copied().filter(|n| !self.straight.contains(n)).collect()
    }

    /// Remember where the refills from `from` on were kept. They belong to one pattern.
    pub fn keep_group(&mut self, from: usize) {
        let group: Vec<_> = self.refills[from..].iter().map(|r| r.1.clone()).filter(|l| !l.is_empty()).collect();
        for line in &group {
            self.kept.insert(line.clone(), Kept { nest: self.turns_of(&self.nest), group: group.clone() });
        }
    }

    /// The refills of the group, if this is reached whenever what comes after it in its block is.
    fn group_here(&self, at: usize) -> Option<Vec<usize>> {
        let (depth, line) = &self.refills[at];
        if *depth != self.loops.len() || line.is_empty() {
            return None;
        }
        let in_arm = |level: usize| self.nest.get(level..).is_some_and(|more| self.turns_of(more).is_empty());
        if self.arm_taken.is_some_and(|(arm, level)| arm == at && in_arm(level)) {
            return Some(vec![at]);
        }
        let kept = self.kept.get(line).filter(|k| k.nest == self.turns_of(&self.nest))?;
        Some((0..self.refills.len()).filter(|&i| kept.group.contains(&self.refills[i].1)).collect())
    }

    /// Put back what the refill `at` holds, and before that what was taken out of that in turn.
    pub fn release(&mut self, at: usize) -> bool {
        let Some(mut found) = self.group_here(at) else { return false };
        let mut from: Vec<String> = found.iter().flat_map(|&i| sources(&self.refills[i].1)).collect();
        for i in at + 1..self.refills.len() {
            let line = &self.refills[i].1;
            if found.contains(&i) || !words(line).any(|w| from.iter().any(|f| f == w)) {
                continue;
            }
            let Some(more) = self.group_here(i) else { return false };
            from.extend(more.iter().flat_map(|&i| sources(&self.refills[i].1)));
            found.extend(more);
        }
        found.sort_unstable();
        found.dedup();
        for i in found.into_iter().rev() {
            let line = std::mem::take(&mut self.refills[i].1);
            self.push(line);
        }
        true
    }
}
