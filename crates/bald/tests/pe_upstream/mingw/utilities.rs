#![allow(non_snake_case)]

use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    let mut flags = config.to_vec();
    if config.contains(&"alloc") && !cfg!(windows) && !t.ucrt() {
        flags.push("legacy_wine");
    }
    let image = t.exe(name, "utilities.rs", &flags, &[]);
    if config.contains(&"alloc") && t.ucrt() && t.wine_predates((11, 20), "ucrtbase.dll's _aligned_recalloc") {
        return;
    }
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

#[test]
fn t_time() {
    let Some(t) = Fixture::new() else { return };
    let config = if t.ucrt() { &["ucrt"][..] } else { &[] };
    let image = t.exe("t_time", "time.rs", config, &[]);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_ivma() {
    run_case("t_ivma", &["ivma"]);
}

#[test]
fn t_staticconstmember() {
    run_case("t_staticconstmember", &["static_member"]);
}
