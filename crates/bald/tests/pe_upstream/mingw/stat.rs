#![allow(non_snake_case)]

use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    std::fs::write(t.dir.path("fixture.txt"), b"0123456789").unwrap();
    std::fs::create_dir(t.dir.path("subdir")).unwrap();
    let wide = config.contains(&"wide_all");
    let mut config = config.to_vec();
    if cfg!(windows) {
        config.push("native_runtime");
    }
    let flags = if wide { &["-municode"][..] } else { &[] };
    let args = if wide { &["fixture.txt"][..] } else { &[] };
    let image = t.exe(name, "stat.rs", &config, flags);
    t.expect(&image, args, 0, "");
}

macro_rules! test_stat {
    ($($name:ident => [$($flag:literal),+]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_case(stringify!($name), &[$($flag),+]);
            }
        )+
    };
}

test_stat!(
    t__stat_all => ["path_all"],
    t__fstat_all => ["fd_all"],
    t__wstat_all => ["wide_all"],
    t_stat => ["path"],
    t_stat_f64 => ["path", "large_file"],
    t_stat_t64 => ["path", "time64"],
    t_stat_t64_f64 => ["path", "time64", "large_file"],
    t_stat_slash => ["slash"],
    t_fstat => ["fd"],
    t_fstat_f64 => ["fd", "large_file"],
    t_fstat_t64 => ["fd", "time64"],
    t_fstat_t64_f64 => ["fd", "time64", "large_file"],
    t_utime => ["utime"],
);
