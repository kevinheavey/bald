//! Which library keeps an archive's member from being loaded for a name.

use crate::Places;
use bald_macho_driver_selection::shadow;
use bald_macho_dylib::MachoDylib;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// The position of the first library that exports each name.
struct Exporters<'a>(FxHashMap<&'a [u8], usize>);

impl<'a> shadow::Firsts<&'a [u8]> for Exporters<'a> {
    #[inline]
    fn enter(&mut self, name: &'a [u8], input: usize) {
        let first = self.0.entry(name).or_insert(input);
        *first = (*first).min(input);
    }
}

/// The parsed libraries.
#[derive(Clone, Copy)]
pub struct Libraries<'a> {
    /// The inputs, then the public libraries that they pass on.
    pub dylibs: &'a [MachoDylib],
    /// The further exports of each input.
    pub shared: &'a [Vec<Arc<MachoDylib>>],
    /// The first input that passes on each library after the inputs.
    pub implicit_parents: &'a [usize],
    /// The further inputs that pass on a library, after its index.
    pub other_parents: &'a [(usize, usize)],
    pub previous: &'a [bald_macho_types::PreviousDylib],
}

/// The place of the first library that exports each name. Names borrow from the
/// parse, so mapping a large umbrella such as libSystem copies none of its
/// exports.
///
/// Apple's linkers search a public library that an input only passes on after
/// the whole command line, or the whole round of what objects ask for. So it
/// keeps only an archive of a later round from defining a name.
pub fn first_exporters<'a>(libraries: &Libraries<'a>, places: &Places) -> FxHashMap<&'a [u8], usize> {
    let Libraries { dylibs, shared: further, implicit_parents, other_parents, previous } = *libraries;
    let inputs = places.inputs.len();
    let mut later: Vec<(usize, &MachoDylib)> = Vec::new();
    if places.ends.len() > 1 {
        let end = |parent: usize| places.ends[places.round(parent)];
        let implicit = dylibs[inputs..].iter().zip(implicit_parents);
        later.extend(implicit.map(|(library, &parent)| (end(parent), library)));
        // What a member of an archive asks for can be known already.
        let known = other_parents.iter().filter(|&&(index, _)| index < inputs && places.round(index) > 1);
        later.extend(known.map(|&(index, parent)| (end(parent), &dylibs[index])));
    }
    let exports = dylibs[..inputs].iter().chain(later.iter().map(|&(_, library)| library));
    let exports = exports.map(|dylib| dylib.exports.len()).sum();
    let mut first = Exporters(FxHashMap::with_capacity_and_hasher(exports, Default::default()));
    // The position each shared library's exports were entered at.
    let mut entered: FxHashMap<*const MachoDylib, usize> = FxHashMap::default();
    for (index, dylib) in dylibs[..inputs].iter().enumerate() {
        let place = places.inputs[index];
        let weak: FxHashSet<&[u8]> = dylib.weak_exports.iter().map(Vec::as_slice).collect();
        let shared = (further.get(index).into_iter().flatten()).filter(|library| {
            shadow::again(entered.entry(Arc::as_ptr(library)).or_insert(usize::MAX), !weak.is_empty(), place)
        });
        let names = dylib.exports.iter().chain(shared.flat_map(|library| &library.exports));
        shadow::enter(&mut first, names.map(Vec::as_slice), |name| weak.contains(name), place);
    }
    // An input's file has these names for another library.
    for edge in previous {
        let weak: FxHashSet<&[u8]> = dylibs[edge.provider].weak_exports.iter().map(Vec::as_slice).collect();
        shadow::enter(
            &mut first,
            edge.symbols.iter().map(Vec::as_slice),
            |name| weak.contains(name),
            places.inputs[edge.parent],
        );
    }
    for (place, library) in later {
        let weak: FxHashSet<&[u8]> = library.weak_exports.iter().map(Vec::as_slice).collect();
        shadow::enter(&mut first, library.exports.iter().map(Vec::as_slice), |name| weak.contains(name), place);
    }
    first.0
}
