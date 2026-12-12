//! The CLI audit's format-specific contracts: GNU MinGW output modes, Mach-O
//! output kinds and relocatable Wasm memory limits, each against the rules
//! of the linker that format's users know.

pub mod macho;
pub mod mingw;
pub mod wasm;

/// Index sequences of `k` distinct items out of `n`, in the order Python's
/// `itertools.permutations` yields them.
pub fn permutations(n: usize, k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![vec![]];
    }
    let mut result = Vec::new();
    for shorter in permutations(n, k - 1) {
        for next in (0..n).filter(|index| !shorter.contains(index)) {
            result.push([shorter.clone(), vec![next]].concat());
        }
    }
    result.sort();
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permutations_follow_itertools_order() {
        assert_eq!(permutations(3, 2), [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]);
        assert_eq!(permutations(4, 3).len(), 24);
        assert_eq!(permutations(4, 3)[1], [0, 1, 3]);
    }
}
