#![cfg(all(
    target_os = "linux",
    target_env = "gnu",
    any(target_arch = "x86_64", target_arch = "powerpc64", target_arch = "loongarch64")
))]

mod support;

macro_rules! gcc_case {
    ($test:ident, $name:literal, $action:ident, $sources:literal $(, $field:ident: $value:expr)* $(,)?) => {
        #[test]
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
