//! The order of the libraries in the search for names.

use crate::Places;
use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_plan::search::Search;
use rustc_hash::FxHashMap;

/// What libraries pass on, by install name.
#[derive(Clone, Default)]
pub struct Passed {
    /// A library, and those that it lists.
    pub lists: Vec<(String, Vec<String>)>,
    /// Names in lists under which a library with another install name was
    /// found.
    pub aliases: Vec<(String, String)>,
    /// Older homes of names in the file of a library that others pass on.
    pub homes: Vec<(String, Vec<String>)>,
}

impl Passed {
    /// Keep the list of a library. The reader of Apple's stubs sorts it.
    pub fn list(&mut self, library: &str, mut passed: Vec<String>, stub: bool) {
        if !passed.is_empty() {
            if stub {
                passed.sort_unstable();
            }
            self.lists.push((library.to_owned(), passed));
        }
    }
}

/// The libraries by install name, in the order in which names are searched in
/// them. `rounds` has those that the command names, and then those that objects
/// ask for in each round. What a round passes on comes before the next one. If
/// the command's own objects ask for a library, that is known from the start,
/// and it doesn't count as only passed on.
fn order<'a>(rounds: Vec<Vec<&'a str>>, passed: &'a [Passed]) -> Vec<&'a str> {
    let seen = rounds.iter().take(2).flatten().copied().collect();
    let mut search = Search { seen, ..Default::default() };
    let mut homes: FxHashMap<&str, &[String]> = FxHashMap::default();
    for passed in passed {
        for (library, list) in &passed.lists {
            search.lists.entry(library).or_insert(list);
        }
        homes.extend(passed.homes.iter().map(|(library, homes)| (library.as_str(), homes.as_slice())));
        search.aliases.extend(passed.aliases.iter().map(|(name, library)| (name.as_str(), library.as_str())));
    }
    let mut order = Vec::new();
    for round in rounds {
        search.seen.extend(&round);
        order.extend_from_slice(&round);
        for library in search.order(round) {
            order.push(library);
            // Its file has these names for other libraries.
            order.extend(homes.get(library).into_iter().copied().flatten().map(String::as_str));
        }
    }
    order
}

/// The indices of all libraries, in the order in which names are searched in
/// them. If there are none, that is their own order.
pub fn indices(dylibs: &[MachoDylib], places: &Places, passed: &[Passed]) -> Vec<usize> {
    let inputs = places.inputs.len();
    // Rounds after the second are those of archive members.
    if dylibs.len() == inputs && places.ends.len() <= 2 {
        return Vec::new();
    }
    let mut rounds = vec![Vec::new(); places.ends.len()];
    for (index, library) in dylibs[..inputs].iter().enumerate() {
        rounds[places.round(index)].push(library.install_name.as_str());
    }
    let mut indices: FxHashMap<&str, usize> = FxHashMap::default();
    for (index, library) in dylibs.iter().enumerate() {
        indices.entry(&library.install_name).or_insert(index);
    }
    let search: Vec<usize> = order(rounds, passed).into_iter().filter_map(|name| indices.get(name).copied()).collect();
    if search.is_sorted() { Vec::new() } else { search }
}

#[test]
fn levels_come_before_names() {
    let list = |lists: &[(&str, &[&str])]| {
        let mut passed = Passed::default();
        for (library, list) in lists {
            passed.list(library, list.iter().map(|&name| name.to_owned()).collect(), false);
        }
        passed
    };
    // W is a level further away than Y, whatever its name.
    let nested = list(&[("A", &["W", "Y"]), ("W", &["X"])]);
    assert_eq!(order(vec![vec!["A"], vec![]], std::slice::from_ref(&nested)), ["A", "W", "Y", "X"]);
    // The order of the command line doesn't matter.
    let two = [list(&[("B", &["X"])]), list(&[("A", &["Y"])])];
    assert_eq!(order(vec![vec!["B", "A"], vec![]], &two), ["B", "A", "Y", "X"]);
    // A library of the command line is searched before all of these.
    assert_eq!(order(vec![vec!["A", "Y"], vec![]], &two), ["A", "Y"]);
    // What objects ask for comes after all that the command brings in.
    assert_eq!(order(vec![vec!["B"], vec!["A"]], &two), ["B", "X", "A", "Y"]);
    assert_eq!(order(vec![vec!["B"], vec!["A", "X"]], &two), ["B", "A", "X", "Y"]);
    // A member of an archive can ask for what B passes on already.
    assert_eq!(order(vec![vec!["B"], vec!["Z"], vec!["A", "X"]], &two), ["B", "X", "Z", "A", "X", "Y"]);
    // Lists can go round in a circle.
    let circle = list(&[("A", &["X"]), ("X", &["A", "Y"]), ("Y", &["X"])]);
    assert_eq!(order(vec![vec!["A"], vec![]], &[circle]), ["A", "X", "Y"]);
}
