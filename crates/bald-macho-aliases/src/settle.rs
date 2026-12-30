//! What aliases stand for, whatever their order: one can come before the
//! alias that it stands for. Chains can be tens of thousands long.

/// What names stand for so far.
pub trait Meanings<K> {
    /// Let the alias stand for what `real` does. Returns false if that is not
    /// known yet.
    fn follow(&mut self, alias: K, real: K) -> bool;
}

/// Aliases that wait for the meaning of a name.
pub trait Waiting<K> {
    fn wait(&mut self, real: K, alias: usize);
    /// Move those that wait for this name to the end of the queue.
    fn resume(&mut self, name: K, queue: &mut Vec<usize>);
}

/// Go through aliases, each a name and its alias, in the order of `queue`. In
/// the end those still wait whose chain leads to no meaning.
pub fn settle<K: Copy, M: Meanings<K>, W: Waiting<K>>(
    aliases: &[(K, K)],
    mut queue: Vec<usize>,
    meanings: &mut M,
    waiting: &mut W,
) {
    let mut next = 0;
    while next < queue.len() {
        let index = queue[next];
        next += 1;
        let (real, alias) = aliases[index];
        if meanings.follow(alias, real) {
            waiting.resume(alias, &mut queue);
        } else {
            waiting.wait(real, index);
        }
    }
}
