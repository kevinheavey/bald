//! The lists of numbers that `extract` and `ordered::extract` read, from the
//! names of the files.

/// The numbers of names, without those that no archive member defines.
#[inline]
pub fn numbers<N, I: Iterator<Item = N>, F: Fn(N) -> Option<usize>>(names: I, number: F) -> Vec<usize> {
    let mut numbers = Vec::new();
    for name in names {
        if let Some(number) = number(name) {
            numbers.push(number);
        }
    }
    numbers
}

/// Put the numbers of each list behind those in `to`.
pub fn join<'a, I: Iterator<Item = &'a [usize]>>(to: &mut Vec<usize>, lists: I) {
    for list in lists {
        to.extend_from_slice(list);
    }
}

/// The first member that defines a name, or none if a library before its
/// archive has it.
#[inline]
pub fn shown(definer: usize, hidden: bool) -> usize {
    if hidden { usize::MAX } else { definer }
}

/// The places of files when the last `count` of them come first, before the
/// `eager` ones, from their places when these come first.
pub fn members_first(files: &[usize], eager: usize, count: usize) -> Vec<usize> {
    let mut places = Vec::with_capacity(files.len());
    for &file in files {
        places.push(if file < eager { file + count } else { file - eager });
    }
    places
}
