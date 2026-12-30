//! Enums with a value in them that has a cell, which a pattern refers to.
use std::sync::{Arc, OnceLock};
#[derive(Clone)]
struct Library {
    name: String,
    names: OnceLock<Vec<String>>,
    machine: u16,
}
impl Library {
    fn new(name: &str, machine: u16) -> Self {
        Library { name: name.to_owned(), names: OnceLock::new(), machine }
    }
    fn names(&self) -> &[String] {
        self.names.get_or_init(|| self.name.split(',').map(str::to_owned).collect())
    }
}
struct Deferred {
    text: String,
    done: OnceLock<Result<Vec<u8>, String>>,
}
enum Input<'a> {
    Text(&'a str),
    Library(Box<Library>),
    Later(Arc<Deferred>, u32),
    Pair { count: usize, library: Library },
    Nothing,
}
fn machine(inputs: &[Input<'_>]) -> Option<u16> {
    inputs.iter().find_map(|input| match input {
        Input::Library(library) => Some(library.machine),
        Input::Pair { library, .. } => Some(library.machine),
        _ => None,
    })
}
fn count(input: &Input<'_>) -> usize {
    match input {
        Input::Text(text) => text.len(),
        Input::Library(library) if library.machine == 0 => 1000,
        Input::Library(library) => library.names().len(),
        Input::Later(data, extra) => {
            let bytes = data.done.get_or_init(|| {
                if data.text.is_empty() { Err("empty".to_owned()) } else { Ok(data.text.as_bytes().to_vec()) }
            });
            bytes.as_ref().map_or(0, |b| b.len()) + *extra as usize
        }
        Input::Pair { count, library } => count + library.names().len(),
        Input::Nothing => 0,
    }
}
fn filled(input: &Input<'_>) -> bool {
    if let Input::Library(library) = input
        && library.names.get().is_some()
    {
        return true;
    }
    let Input::Later(data, _) = input else {
        return matches!(input, Input::Pair { library, count: 1.. } if library.name.len() == 5);
    };
    data.done.get().is_some()
}
fn first<'a>(input: &'a Input<'_>) -> Option<&'a String> {
    match input {
        Input::Library(library) => library.names().first(),
        Input::Pair { library, count: 2 } => library.names().last(),
        _ => None,
    }
}
fn names(input: Input<'_>) -> String {
    match input {
        Input::Library(library) => library.name,
        Input::Pair { library, .. } => library.name,
        Input::Text(text) => text.to_owned(),
        Input::Later(..) | Input::Nothing => String::new(),
    }
}
#[test]
fn a_cell_in_an_enum() {
    let inputs = vec![
        Input::Text("four"),
        Input::Library(Box::new(Library::new("a,b", 7))),
        Input::Later(Arc::new(Deferred { text: "xyz".to_owned(), done: OnceLock::new() }), 3),
        Input::Later(Arc::new(Deferred { text: String::new(), done: OnceLock::new() }), 1),
        Input::Pair { count: 2, library: Library::new("c,d,e", 9) },
        Input::Library(Box::new(Library::new("z", 0))),
        Input::Nothing,
    ];
    assert_eq!(machine(&inputs), Some(7));
    assert_eq!(machine(&inputs[4..]), Some(9));
    assert_eq!(inputs.iter().filter(|i| filled(i)).count(), 1);
    let counts: Vec<_> = inputs.iter().map(count).collect();
    assert_eq!(counts, [4, 2, 6, 1, 5, 1000, 0]);
    let full: Vec<_> = inputs.iter().map(filled).collect();
    assert_eq!(full, [false, true, true, true, true, false, false]);
    let firsts: Vec<_> = inputs.iter().map(|i| first(i).cloned().unwrap_or_default()).collect();
    assert_eq!(firsts, ["", "a", "", "", "e", "z", ""]);
    let all: Vec<_> = inputs.into_iter().map(names).collect();
    assert_eq!(all, ["four", "a,b", "", "", "c,d,e", "z", ""]);
}
#[derive(Clone)]
enum Kept<'a> {
    Names { from: &'a str, library: Library },
    Boxed(Box<Library>, u8),
    None,
}
#[test]
fn a_clone_of_such_an_enum() {
    let kept = vec![
        Kept::Names { from: "x", library: Library::new("a,b", 1) },
        Kept::Boxed(Box::new(Library::new("c", 2)), 8),
        Kept::None,
    ];
    let names = |kept: &Kept<'_>| match kept {
        Kept::Names { from, library } => from.len() + library.names().len(),
        Kept::Boxed(library, n) => library.names().len() + *n as usize,
        Kept::None => 0,
    };
    let full = |kept: &Kept<'_>| match kept {
        Kept::Names { library, .. } => library.names.get().is_some(),
        Kept::Boxed(library, _) => library.names.get().is_some(),
        Kept::None => false,
    };
    let before = kept[0].clone();
    assert_eq!(kept.iter().map(names).sum::<usize>(), 12);
    let after = kept[1].clone();
    assert_eq!((full(&before), full(&after), full(&kept[2].clone())), (false, true, false));
    assert_eq!((names(&before), names(&after)), (3, 9));
    assert!(full(&before));
}
