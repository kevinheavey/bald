//! Interleave eager reads with registration and recursive loading of lazy names.
use crate::{Known, Names, Walk};

/// The files of a link, by number: the archive members and then the others.
pub struct Line<'a> {
    /// The member that loads each name, or `usize::MAX`.
    pub definers: &'a [usize],
    pub defined: &'a [Vec<usize>],
    pub undefined: &'a [Vec<usize>],
    /// The files in the order in which to come to them, each once.
    pub order: &'a [usize],
    /// Whether to read a file as soon as it comes. The names of others are only
    /// registered then.
    pub eager: &'a [bool],
}

/// Names that are registered one by one, as the command line lists them.
struct Listed<'a> {
    known: Known<'a>,
    registered: Vec<bool>,
    wanted: Vec<bool>,
}

impl Listed<'_> {
    fn register(&mut self, id: usize) -> Option<usize> {
        self.registered[id] = true;
        if self.wanted[id] { self.known.pull(id) } else { None }
    }
}

impl Names for Listed<'_> {
    fn define(&mut self, names: impl IntoIterator<Item = usize>) {
        self.known.define(names);
    }

    fn refer(&mut self, id: usize) -> Option<usize> {
        self.wanted[id] = true;
        if self.registered[id] { self.known.pull(id) } else { None }
    }
}

/// The files to load, in the order in which definitions are published: an
/// input before the members its references fetch, as ld64 and ld64.lld
/// resolve them, so the first weak copy in this order is the one they keep.
/// `loaded` gets each file at once, and the name that it is loaded for.
pub fn extract(line: &Line<'_>, roots: &[usize], loaded: impl FnMut(usize, Option<usize>)) -> Vec<usize> {
    let count = line.definers.len();
    let mut names = Listed {
        known: Known::new(line.definers, line.eager.to_vec()),
        registered: vec![false; count],
        wanted: vec![false; count],
    };
    for &id in roots {
        names.wanted[id] = true;
    }
    let mut walk = Walk {
        undefined: line.undefined,
        defined: |file: usize| line.defined[file].iter().copied(),
        loaded,
        names,
        stack: Vec::new(),
        read: 0,
        ordered: Vec::new(),
    };
    for &file in line.order {
        if line.eager[file] {
            walk.load(file, None);
            walk.follow();
            continue;
        }
        // Register each archive-index name before advancing to the next.
        for &id in &line.defined[file] {
            if line.definers[id] != file {
                continue;
            }
            if let Some(member) = walk.names.register(id) {
                walk.load(member, Some(id));
                walk.follow();
            }
        }
    }
    let mut files = vec![0; walk.ordered.len()];
    for file in walk.ordered {
        files[file.read] = file.member;
    }
    files
}

#[cfg(test)]
mod tests {
    use super::{Line, extract};

    /// What each file defines and refers to.
    type File = (Vec<usize>, Vec<usize>);

    /// Members come first in `files`, and `eager` says which files to read as soon as they come.
    fn read(files: &[File], eager: &[bool], order: &[usize], definers: &[usize]) -> Vec<usize> {
        let (defined, undefined): (Vec<_>, Vec<_>) = files.iter().cloned().unzip();
        let mut loaded = Vec::new();
        let line = Line { definers, defined: &defined, undefined: &undefined, order, eager };
        let files = extract(&line, &[], |file, _| loaded.push(file));
        assert_eq!(files, loaded);
        files
    }

    #[test]
    fn a_later_eager_definition_does_not_suppress_an_earlier_archive_read() {
        let files = [(vec![0], vec![]), (vec![], vec![0]), (vec![0], vec![])];
        let eager = [false, true, true];
        assert_eq!(read(&files, &eager, &[1, 0, 2], &[0]), [1, 0, 2]);
        assert_eq!(read(&files, &eager, &[0, 1, 2], &[0]), [1, 0, 2]);
        // An earlier eager definition keeps the member lazy.
        assert_eq!(read(&files, &eager, &[2, 0, 1], &[0]), [2, 1]);
    }

    #[test]
    fn forced_objc_metadata_loads_even_without_an_external_definition() {
        let files = [(vec![], vec![0]), (vec![0], vec![])];
        assert_eq!(read(&files, &[true, false], &[0, 1], &[1]), [0, 1]);
    }

    #[test]
    fn a_reference_does_not_load_a_member_that_is_read_anyway() {
        let files = [(vec![0], vec![]), (vec![], vec![0])];
        assert_eq!(read(&files, &[true, true], &[1, 0], &[0]), [1, 0]);
    }
}
