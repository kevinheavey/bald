//! Rust ports of the LLVM LLD COFF and MinGW test flows. See ../README.md.

mod run;

macro_rules! case {
    ($(#[$attr:meta])* $name:ident, $source:literal, $requires:expr, $unsupported:expr, |$test:ident| $body:block) => {
        $(#[$attr])*
        #[test]
        fn $name() {
            if let Some(mut $test) = crate::run::Case::start($source, $requires, $unsupported) {
                $body
            }
        }
    };
}

include!("cases.rs");
mod follow_up_repairs;
mod repairs;
