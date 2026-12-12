use bald_wasm_args::parse;

#[test]
fn gc_and_reporting_take_their_last_actual_switch_independently() {
    let groups: &[(&[&str], Option<bool>, Option<bool>)] = &[
        (&["-gc-sections"], Some(true), None),
        (&["--no-gc-sections"], Some(false), None),
        (&["-print-gc-sections"], None, Some(true)),
        (&["--no-print-gc-sections"], None, Some(false)),
        (&["--export-if-defined", "--gc-sections"], None, None),
        (&["--export-if-defined", "--no-print-gc-sections"], None, None),
    ];
    for (mode, partial) in [
        (&[][..], false),
        (&["--pie"][..], false),
        (&["--shared"][..], false),
        (&["-r"][..], true),
        (&["--pie", "-r", "--shared", "--no-pie"][..], true),
    ] {
        for &a in groups {
            for &b in groups {
                for &c in groups {
                    let argv = [&["in.o", "-o", "out"][..], a.0, mode, b.0, c.0].concat();
                    let collect = c.1.or(b.1).or(a.1).unwrap_or(!partial);
                    let print = c.2.or(b.2).or(a.2).unwrap_or(false);
                    let parsed = parse(&argv, false);
                    if partial && collect {
                        assert_eq!(
                            parsed.err().unwrap().to_string(),
                            "-r and --gc-sections may not be used together",
                            "{argv:?}"
                        );
                    } else {
                        let gc = parsed.unwrap().unwrap().0.module.gc;
                        assert_eq!((gc.enabled(), gc.reports()), (collect, collect && print), "{argv:?}");
                    }
                }
            }
        }
    }
}
