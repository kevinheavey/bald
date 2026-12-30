//! The order in which names are searched in libraries. As with Apple's
//! linkers, those of the command line come first, and then the public ones
//! that these only pass on. What only objects ask for follows in the same way.

use rustc_hash::{FxHashMap, FxHashSet};

/// What libraries pass on, by install name.
#[derive(Default)]
pub struct Search<'a> {
    pub lists: FxHashMap<&'a str, &'a [String]>,
    /// Names in lists under which a library with another install name was
    /// found.
    pub aliases: FxHashMap<&'a str, &'a str>,
    /// The libraries that the search has already.
    pub seen: FxHashSet<&'a str>,
}

impl<'a> Search<'a> {
    /// The libraries that others pass on, in the order of the search. That goes
    /// level by level from the first `level`. The search has all named
    /// libraries already. In each level, the libraries that pass on others come
    /// by install name, and what each one passes on in the order of its list.
    /// ld-1167 does this. ld64-955 goes by install name alone, which gives
    /// another library for many names of AppKit.
    pub fn order(&mut self, mut level: Vec<&'a str>) -> Vec<&'a str> {
        let mut order = Vec::new();
        while !level.is_empty() {
            level.sort_unstable();
            let mut next = Vec::new();
            for library in level {
                for name in self.lists.get(library).copied().unwrap_or_default() {
                    let name = self.aliases.get(name.as_str()).copied().unwrap_or(name);
                    if self.seen.insert(name) {
                        next.push(name);
                    }
                }
            }
            order.extend_from_slice(&next);
            level = next;
        }
        order
    }
}

/// All `count` libraries in the order of the search. `canonical` has the
/// library that each input became a part of, and `search` the inputs in their
/// order. A library has the place of the first of its inputs there.
pub fn all(count: usize, canonical: &[usize], search: &[usize]) -> Vec<usize> {
    let mut left = vec![true; count];
    let mut order = Vec::with_capacity(count);
    for &input in search {
        let library = canonical[input];
        if left[library] {
            left[library] = false;
            order.push(library);
        }
    }
    for (library, &left) in left.iter().enumerate() {
        if left {
            order.push(library);
        }
    }
    order
}

#[test]
fn each_library_has_one_place() {
    // Inputs 1 and 4 are one library, and nothing says where input 2 comes.
    assert_eq!(all(4, &[0, 1, 2, 3, 1], &[0, 3, 1, 4]), [0, 3, 1, 2]);
}
