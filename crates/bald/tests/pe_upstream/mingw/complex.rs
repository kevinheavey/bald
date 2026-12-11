use crate::support::Fixture;

fn run_complex(name: &str) {
    for fixture in [Fixture::new(), Fixture::new_i686()].into_iter().flatten() {
        let image = fixture.exe(name, "complex_math.rs", &[name], &[]);
        let status = if name == "cpow" { 77 } else { 0 };
        fixture.expect(&image, &[], status, "");
    }
}

macro_rules! test_complex {
    ($($name:ident),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                run_complex(stringify!($name));
            }
        )+
    };
}

test_complex!(
    cimag, creal, cabs, cacos, cacosh, carg, casin, casinh, catan, catanh, ccos, ccosh, cexp, clog, conj, cpow, cproj,
    csin, csinh, csqrt, ctan, ctanh,
);
