#![allow(non_snake_case)]

use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    let mut config = config.to_vec();
    if config.contains(&"format_z") {
        if t.ucrt() {
            config.push("ucrt");
        } else if !config.contains(&"ansi") {
            config.push("legacy");
            if !cfg!(windows) {
                config.push("legacy_wine");
            }
        }
        if cfg!(windows) {
            config.push("native_runtime");
        }
    }
    let image = t.exe(name, "formatting.rs", &config, &[]);
    // Without "ansi" the CRT DLL formats %Z itself.
    if config.contains(&"format_z") && !config.contains(&"ansi") && t.wine_predates((11, 6), "the %Z printf conversion")
    {
        return;
    }
    t.expect(&image, &[], 0, "");
}

macro_rules! test_format {
    ($($name:ident => [$($flag:literal),+]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_case(stringify!($name), &[$($flag),+]);
            }
        )+
    };
}

test_format!(
    t_snprintf => ["snprintf"],
    t_snprintf0 => ["snprintf"],
    t_snprintf1 => ["snprintf", "ansi"],
    t_snwprintf => ["snwprintf"],
    t_snwprintf0 => ["snwprintf"],
    t_snwprintf1 => ["snwprintf", "ansi"],
    t_swprintf => ["swprintf"],
    t_swprintf0 => ["swprintf"],
    t_swprintf1 => ["swprintf", "ansi"],
    t_stprintf_a => ["stprintf_a"],
    t_stprintf0_a => ["stprintf_a"],
    t_stprintf1_a => ["stprintf_a", "ansi"],
    t_stprintf_u => ["stprintf_u"],
    t_stprintf0_u => ["stprintf_u"],
    t_stprintf1_u => ["stprintf_u", "ansi"],
    t_format_Z => ["format_z"],
    t_format_Z0 => ["format_z"],
    t_format_Z1 => ["format_z", "ansi"],
    t_printf => ["printf", "ansi"],
    t_printf_g_width => ["printf_g_width", "ansi"],
    t_ansi_io => ["ansi_io", "ansi"],
    t_vsscanf => ["scan"],
);
