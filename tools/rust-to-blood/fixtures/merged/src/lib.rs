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
