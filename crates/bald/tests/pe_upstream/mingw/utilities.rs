#![allow(non_snake_case)]

use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    let image = t.exe(name, "utilities.rs", config, &[]);
    if config.contains(&"assertion") {
        if let Some(out) = t.execute(&image, &[]) {
            assert!(out.status.code().is_some_and(|code| code != 0), "{name}: {out:?}");
            assert!(!out.stderr.is_empty() && out.stderr[0] != 0, "{name}: {out:?}");
        }
    } else {
        t.expect(&image, &[], 0, "");
    }
}

macro_rules! test_utility {
    ($($name:ident => [$($flag:literal),+]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_case(stringify!($name), &[$($flag),+]);
            }
        )+
    };
}
test_utility!(
    t__sys_errlist => ["sys_errlist"],
    t_fctptr => ["exit_ptr"],
    t_tsearch => ["tree"],
    t_aligned_alloc => ["alloc"],
    t_assert => ["assertion"],
    t_wassert => ["assertion", "wide"],
    t_intrinc => ["interlocked"],
);
