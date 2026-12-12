#[test]
fn architecture_selector_reaches_gnu_compat_handler() {
    for program in ["ld", "x86_64-w64-mingw32-ld"] {
        for options in [vec!["-A", "i386:x86-64", "a.o"], vec!["-Ai386:x86-64", "a.o"]] {
            assert!(
                crate::support::driver(program, options.clone()).map_err(|e| eprintln!("{options:?}: {e:?}")).is_ok(),
                "{program}"
            );
        }
    }
}
