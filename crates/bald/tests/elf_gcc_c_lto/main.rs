#![cfg(all(
    target_os = "linux",
    target_env = "gnu",
    feature = "lto",
    any(target_arch = "x86_64", target_arch = "powerpc64", target_arch = "loongarch64")
))]

mod support;

macro_rules! gcc_case {
    ($(#[$attr:meta])* $test:ident, $name:literal, $action:ident, $sources:literal $(, $field:ident: $value:expr)* $(,)?) => {
        #[test]
        $(#[$attr])*
        fn $test() {
            $crate::support::Case {
                name: $name,
                action: $crate::support::Action::$action,
                sources: $sources,
                $($field: $value,)*
                ..$crate::support::DEFAULT_CASE
            }
            .run();
        }
    };
}

#[cfg(target_arch = "x86_64")]
mod assemble;
#[cfg(target_arch = "x86_64")]
mod dated;
#[cfg(target_arch = "x86_64")]
mod link;
#[cfg(target_arch = "x86_64")]
mod run;
#[cfg(any(target_arch = "powerpc64", target_arch = "loongarch64"))]
mod target;
