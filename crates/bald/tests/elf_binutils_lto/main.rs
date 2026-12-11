//! Rust ports of the binutils 2.44 ld-plugin/lto.exp inventory.
#![cfg(all(target_os = "linux", target_arch = "x86_64", feature = "lto"))]

mod support;

// Each case gets its own working directory. Other inventory entries may
// supply prerequisites without running their assertions a second time.
macro_rules! case {
    ($(#[$attr:meta])* $name:ident, $line:literal, $label:literal, [$($dependency:path),*], $recipe:expr $(,)?) => {
        pub(crate) mod $name {
            use super::*;

            pub(crate) const STEP: Step = Step {
                label: concat!("lto.exp:", stringify!($line), " ", $label),
                dependencies: &[$(&$dependency),*],
                recipe: $recipe,
            };
        }

        $(#[$attr])*
        #[test]
        fn $name() {
            if let Some(case) = Case::new($name::STEP.label) {
                $name::STEP.run(&case);
            }
        }
    };
}

mod basic;

mod execution;
mod shared;
mod standalone;
