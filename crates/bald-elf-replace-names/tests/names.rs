//! A state follows its link's inputs to their new names.
use bald_elf_replace_names::Renames;
use bald_elf_replace_state::{Object, State};
use bald_fast_relink_plan::CacheRenamePlan;
use std::sync::Arc;

fn state(objects: &[&str]) -> State {
    let object = |key: &&str| Object { key: (*key).into(), ..Default::default() };
    State { objects: objects.iter().map(object).collect(), ..State::default() }
}
fn renames(names: &[(&str, &str)]) -> Renames {
    Renames::of(Some(&CacheRenamePlan {
        key_checks: Vec::new(),
        writes: Vec::new(),
        renamed: names.iter().map(|(was, is)| ((*was).into(), (*is).into())).collect(),
        args_hash: 1,
        rename_args_hash: 1,
    }))
}
fn keys(state: &State) -> Vec<&str> {
    state.objects.iter().map(|object| object.key.as_str()).collect()
}

#[test]
fn objects_and_members_take_the_names_of_this_link() {
    let mut state = state(&["/tmp/cc1.o", "/tmp/cc2.o", "lib1.a(m.o)", "kept.o", "lib1.a.o"]);
    state.unchanged = Arc::new(vec![("a.a(x.o)".into(), 1), ("lib1.a(n.o)".into(), 2)]);
    state.selected_members = Some(vec!["lib1.a(m.o)".into(), "lib1.a(n.o)".into()]);
    let renames = renames(&[("/tmp/cc1.o", "/tmp/cc2.o"), ("/tmp/cc2.o", "/tmp/cc1.o"), ("lib1.a", "0ib1.a")]);
    let state = renames.follow(state).unwrap();
    assert_eq!(keys(&state), ["/tmp/cc2.o", "/tmp/cc1.o", "0ib1.a(m.o)", "kept.o", "lib1.a.o"]);
    assert_eq!(*state.unchanged, [("0ib1.a(n.o)".into(), 2), ("a.a(x.o)".into(), 1)]);
    assert_eq!(state.selected_members.unwrap(), ["0ib1.a(m.o)", "0ib1.a(n.o)"]);
}

#[test]
fn a_name_two_objects_would_share_is_refused() {
    let renames = renames(&[("a.o", "b.o")]);
    assert!(renames.follow(state(&["a.o", "b.o"])).is_err());
    let state = State { unchanged: Arc::new(vec![("a.o".into(), 1), ("b.o".into(), 2)]), ..state(&["b.o"]) };
    let state = renames.follow(state).unwrap();
    assert_eq!(keys(&state), ["b.o"]);
    assert!(state.unchanged.is_empty());
}

#[test]
fn what_rustc_renames_in_each_session_keeps_its_stable_name() {
    assert!(renames(&[("p-1.unit.abcdefg.rcgu.o", "p-1.unit.0123456.rcgu.o")]).is_empty());
    assert!(!renames(&[("/tmp/ccabcdef.o", "/tmp/ccghijkl.o")]).is_empty());
}
