//! The names of the variables.

use bald_env::Var;

#[test]
fn names_are_unique_and_round_trip() {
    for &var in Var::ALL {
        assert_eq!(Var::from_name(var.name()), Some(var));
    }
    assert_eq!(Var::from_name("BALD_NOT_A_VARIABLE"), None);
    let mut names: Vec<_> = Var::ALL.iter().map(|var| var.name()).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), Var::ALL.len());
}
