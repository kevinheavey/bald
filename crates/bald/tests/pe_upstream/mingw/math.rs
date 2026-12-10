use crate::support::Fixture;

fn scalar(name: &str, config: &str) {
    let Some(t) = Fixture::new() else { return };
    let mut flags = vec![config];
    if config == "power" && t.ucrt() {
        flags.push("ucrt");
    }
    // These programs use function imports only. The legacy math archive
    // can be bound through import thunks without data auto-import fixups.
    let link_flags = if matches!(config, "power" | "powi") { &["-Wl,--disable-auto-import"][..] } else { &[] };
    let image = t.exe(name, "scalar_math.rs", &flags, link_flags);
    t.expect(&image, &[], 0, "");
}

macro_rules! test_math {
    ($($name:ident => $config:literal),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                scalar(stringify!($name), $config);
            }
        )+
    };
}
test_math!(
    t_exp_denormal => "exp_denormal",
    t_expm1 => "exp_minus_one",
    t_fmod => "remainder",
    t_isfine => "finite",
    t_matherr => "matherr",
    t_pow => "power",
    t_powi => "powi",
    t_speed_powl => "speed",
    t_float => "float_suite",
);

fn fenv(name: &str, config: &[&str], startup: Option<&str>) {
    let Some(t) = Fixture::new() else { return };
    let objects = startup.map(|name| t.tool_file(name));
    let flags: Vec<_> = objects.as_deref().into_iter().collect();
    let image = t.exe(name, "fenv.rs", config, &flags);
    t.expect(&image, &[], 0, "");
}

#[test]
fn t_fesetenv() {
    fenv("t_fesetenv", &[], None);
}

#[test]
fn t_fesetenv_fp4() {
    fenv("t_fesetenv_fp4", &["fp4"], Some("CRT_fp4.o"));
}

#[test]
fn t_fesetenv_fp8() {
    fenv("t_fesetenv_fp8", &["fp8"], Some("CRT_fp8.o"));
}

#[test]
fn t_fesetenv_fp10() {
    fenv("t_fesetenv_fp10", &[], Some("CRT_fp10.o"));
}
