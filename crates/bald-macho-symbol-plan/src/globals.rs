//! What becomes of the table of definitions between the choice of each name's
//! definition and the aliases.

/// The definition of each name.
pub trait Globals<N> {
    fn contains(&self, name: N) -> bool;
    /// Whether the name is a number that no slide moves.
    fn is_number(&self, name: N) -> bool;
    /// Give the name the address of the image.
    fn put_header(&mut self, name: N);
    fn remove(&mut self, name: N);
}

/// The names that objects define only weakly.
pub trait Weak<N> {
    fn contains(&self, name: N) -> bool;
    /// Take out a name. Returns whether it was there.
    fn remove(&mut self, name: N) -> bool;
}

/// Take out the weak definitions of names that the command makes aliases. An
/// alias replaces them just as a strong definition does.
pub fn displace<N: Copy, G: Globals<N>, W: Weak<N>, I: Iterator<Item = N>>(globals: &mut G, weak: &mut W, aliases: I) {
    for name in aliases {
        if weak.remove(name) {
            globals.remove(name);
        }
    }
}

/// Define the names of the image itself. Returns one that an object defines
/// other than weakly, if there is any.
pub fn define_headers<N: Copy, G: Globals<N>, W: Weak<N>, I: Iterator<Item = N>>(
    globals: &mut G,
    weak: &W,
    names: I,
) -> Option<N> {
    for name in names {
        if globals.contains(name) && !weak.contains(name) {
            return Some(name);
        }
        globals.put_header(name);
    }
    None
}

/// Take out the numbers among `names` that nothing kept refers to.
pub fn drop_numbers<N: Copy, G: Globals<N>, U: Fn(N) -> bool, I: Iterator<Item = N>>(
    globals: &mut G,
    names: I,
    used: U,
) {
    for name in names {
        if globals.is_number(name) && !used(name) {
            globals.remove(name);
        }
    }
}
