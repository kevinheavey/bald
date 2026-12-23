use crate::support::Fixture;

fn run_case(name: &str, config: &[&str]) {
    let Some(t) = Fixture::new() else { return };
    let mut config = config.to_vec();
    let ucrt = t.ucrt();
    if ucrt {
        config.push("ucrt");
    }
    if cfg!(windows) {
        config.push("native_runtime");
    }
    let image = t.exe(name, "locale.rs", &config, &[]);
    if let Some(out) = t.execute(&image, &[]) {
        if out.status.code() == Some(77) {
            let legacy = ["mbrlen", "mbrtowc", "mbsrtowcs", "wcrtomb", "wcsrtombs"];
            assert!(
                ucrt && config.iter().any(|cfg| legacy.contains(cfg))
                    || config.contains(&"iswctype")
                    || config.contains(&"towctrans"),
                "{name}: {out:?}"
            );
            eprintln!("skipping: {name}: upstream skip for the selected CRT or locale");
        } else {
            assert!(out.status.success(), "{name}: {out:?}");
        }
    }
}

macro_rules! test_locale {
    ($($name:ident => [$($flag:literal),+]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_case(stringify!($name), &[$($flag),+]);
            }
        )+
    };
}

test_locale!(
    t_ctype => ["ctype"],
    t_wctype => ["ctype", "wide"],
    t_iswctype => ["iswctype"],
    t_towctrans => ["towctrans"],
    t_btowc => ["btowc"],
    t_wctob => ["wctob"],
    t_mbrlen => ["mbrlen"],
    t_mbrtowc => ["mbrtowc"],
    t_wcrtomb => ["wcrtomb"],
    t_mbsrtowcs => ["mbsrtowcs"],
    t_wcsrtombs => ["wcsrtombs"],
    t_wcstok_s => ["wcstok_s"],
);
