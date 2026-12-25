use bald_input_name::NameHashContext;
use bald_input_types::LoadedFile;
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_script_opening::{Commands, State};
use bald_script_name::Name;
use rustc_hash::FxHashSet;

/// Each name asks for its own provider only.
#[test]
fn only_names_that_the_script_gives_and_a_root_wants_are_kept() {
    const COUNT: usize = 100_000;
    let context = NameHashContext::default();
    let keys = context.keys();
    let files: [LoadedFile<'_>; 0] = [];
    let lazy = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &[]));
    let name = |index: usize| format!("name{index}");
    let definitions: Vec<_> = (0..COUNT).map(|index| (name(index).into_bytes(), 1, index % 3 != 0)).collect();
    let roots: Vec<Name> = (0..COUNT).filter(|index| index % 5 != 0).map(|index| name(index).as_str().into()).collect();
    let commands = Commands { definitions: &definitions, values: &[], externs: &[], reads: &[], positions: &[] };
    let mut state = State::new(keys, &files, &lazy, &|_| None, commands, roots.iter(), |_| None).unwrap();
    let events = state.retention(lazy.order());
    let kept: FxHashSet<_> = events.iter().filter(|event| !event.2).map(|event| event.0.to_vec()).collect();
    let expected = (0..COUNT).filter(|index| index % 3 != 0 && index % 5 != 0);
    assert_eq!(kept, expected.map(|index| name(index).into_bytes()).collect());
}
