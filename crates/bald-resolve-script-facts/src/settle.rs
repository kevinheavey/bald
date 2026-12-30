//! Which providers to look at again. A script in a group can hold thousands of
//! them, and the group can read thousands of members: looking at every
//! provider after every member takes their product.
use super::Key;
use super::facts::Operand;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub struct Settling {
    /// Providers that wait for an operand.
    pending: FxHashSet<usize>,
    /// The names that decide whether a pending provider is ready.
    watchers: FxHashMap<Key, Vec<usize>>,
    /// Pending providers to check: new ones, or with a name that changed.
    touched: Vec<usize>,
    /// The providers in groups, by name.
    grouped: FxHashMap<Key, Vec<usize>>,
    /// Providers in groups whose name became active, or moved, until a
    /// later pass has looked at them.
    placed: Vec<usize>,
}
impl Settling {
    pub fn group(&mut self, key: Key, index: usize) {
        self.grouped.entry(key).or_default().push(index);
    }
    pub fn wait(&mut self, index: usize, operands: &[Operand], names: &FxHashMap<Vec<u8>, Key>) {
        if !self.pending.insert(index) {
            return;
        }
        self.touched.push(index);
        for operand in operands {
            self.watchers.entry(operand.key).or_default().push(index);
            if let Some(guard) = &operand.guard {
                let mut read = Vec::new();
                guard.symbol_refs(&mut read);
                for key in read.iter().filter_map(|&name| names.get(name)) {
                    self.watchers.entry(*key).or_default().push(index);
                }
            }
        }
    }
    /// The definition of `key` changed.
    #[inline]
    pub fn touch(&mut self, key: Key) {
        if !self.pending.is_empty()
            && let Some(waiting) = self.watchers.get(&key)
        {
            self.touched.extend(waiting);
        }
    }
    /// The pending providers to check, in script order.
    pub fn touched(&mut self) -> Vec<usize> {
        let mut touched = std::mem::take(&mut self.touched);
        touched.sort_unstable();
        touched.dedup();
        touched.retain(|index| self.pending.contains(index));
        touched
    }
    pub fn settle(&mut self, index: usize) {
        self.pending.remove(&index);
    }
    pub fn activated(&mut self, key: Key) {
        self.touch(key);
        if let Some(grouped) = self.grouped.get(&key) {
            self.placed.extend(grouped);
        }
    }
    /// Take the placed providers whose pass is over, in script order.
    pub fn passed(&mut self, over: impl Fn(usize) -> bool) -> Vec<usize> {
        let mut passed: Vec<_> = self.placed.extract_if(.., |index| over(*index)).collect();
        passed.sort_unstable();
        passed.dedup();
        passed
    }
}
