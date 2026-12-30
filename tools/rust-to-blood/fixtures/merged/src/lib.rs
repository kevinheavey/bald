//! A crate is translated together with what it uses of its dependencies.
use merged_dep::{self as dep, FEATURES, NOT_TESTED, Shown, TESTED};

pub fn name() -> u32 {
    1
}

#[test]
fn same_names() {
    assert_eq!((name(), merged_dep::name(), ::merged_dep::name()), (1, 7, 7));
    assert_eq!(merged_dep::twice_named!(3), 17);
}

#[test]
fn settings() {
    assert_eq!(dep::VERSION, "1.2");
    assert_eq!((FEATURES, TESTED, NOT_TESTED), (1, false, true));
    assert!(cfg!(test));
}

#[test]
fn generic() {
    assert_eq!(dep::largest(&[1u8, 9, 3], 0), 9);
    assert_eq!(dep::largest(&[-4i64], -9), -4);
}

#[test]
fn types() {
    assert_eq!(format!("{:?}", Shown::new(4)), "Shown(4)");
}

/// An exported macro is at the root of its own crate, not of this one.
mod imported {
    use merged_dep::doubled;

    #[test]
    fn macros() {
        assert_eq!((doubled!(4), merged_dep::four()), (8, 4));
    }
}

use merged_dep::doubled;

#[test]
fn at_the_root() {
    assert_eq!(doubled!(5), 10);
}

/// Nothing here fills these cells of the dependency.
#[test]
fn empty_cells() {
    assert_eq!(dep::cells::version("none"), "none");
    assert_eq!(dep::cells::name_len(), None);
    assert_eq!(dep::cells::cpus().map_or(1, |c| c.len()), 1);
}

pub use merged_dep::cells::set_shown;

#[test]
fn filled_by_a_call() {
    dep::cells::call(3);
    assert_eq!(dep::cells::called(), Some(3));
}

#[test]
fn filled_through_an_export() {
    set_shown(4);
    assert_eq!(dep::cells::shown(), Some(4));
}

#[test]
fn filled_at_an_end() {
    drop(dep::cells::Ends(2));
    assert_eq!(dep::cells::ended(), Some(2));
}

#[test]
fn filled_by_others() {
    assert_eq!(dep::cells::lent(), (5, Some(5)));
    assert_eq!(dep::cells::made(), (6, Some(6)));
}
