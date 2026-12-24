//! Gives the names of a shard their numbers.

/// The symbols of a shard, file by file.
pub trait Symbols {
    /// Go to a file. Its symbols are at these places, or it has none to number.
    fn enter(&mut self, file: usize) -> (usize, usize);
    /// The length and the confirming hash of a symbol's name, unless the name
    /// has a key, which gives it its number.
    fn identity(&self, at: usize) -> Option<(u64, u32)>;
    fn number(&mut self, at: usize, local: u32);
}

/// The names of the shard without a key, by hash and length.
pub trait Numbers {
    /// The number of a name. A new one follows the `keyed` names and those
    /// `added` before it, and is counted there.
    fn find_or_add(&mut self, confirm: u64, len: u32, keyed: u32, added: &mut u32) -> u32;
}

/// Number the names without a key in the order of their first symbols.
/// Returns how many there are.
#[inline(always)]
pub fn number_names<S: Symbols, N: Numbers>(symbols: &mut S, numbers: &mut N, files: usize, keyed: u32) -> u32 {
    let mut added = 0;
    for file in 0..files {
        let (start, end) = symbols.enter(file);
        for at in start..end {
            number_name(symbols, numbers, at, keyed, &mut added);
        }
    }
    added
}

#[inline(always)]
fn number_name<S: Symbols, N: Numbers>(symbols: &mut S, numbers: &mut N, at: usize, keyed: u32, added: &mut u32) {
    if let Some((confirm, len)) = symbols.identity(at) {
        let local = numbers.find_or_add(confirm, len, keyed, added);
        symbols.number(at, local);
    }
}
