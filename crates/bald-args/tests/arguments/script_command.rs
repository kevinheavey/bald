use bald_args_common::InputKind;
use std::ops::ControlFlow;

use crate::support::driver;

#[test]
fn script_arguments_keep_their_position_and_spelling() {
    let dir = tempfile::tempdir().unwrap();
    let paths = ["a=b.ld", "é=c.ld", "third.ld", "fourth.ld"].map(|name| dir.path().join(name));
    for (i, path) in paths.iter().enumerate() {
        std::fs::write(path, format!("INPUT(marker{i}.o)")).unwrap();
    }
    let [a, b, c, d] = paths.each_ref().map(|p| p.to_str().unwrap());
    let short = format!("-T{a}");
    let long = format!("--script={b}");
    for (first, second, left, right) in [(&short, &long, a, b), (&long, &short, b, a)] {
        let argv = ["before.o", first, "between.o", second, "-T", c, "--script", d, "after.o"];
        let ControlFlow::Continue(args) = driver("ld.bfd", argv).unwrap() else { panic!() };
        // INPUT-only scripts stay in the command as whole scripts until input expansion.
        let items = args
            .common
            .inputs
            .iter()
            .map(|input| {
                let InputKind::File(path) = &input.kind else { panic!("expected a filename") };
                (path.as_ref(), input.script_applied, input.direct)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            items,
            [
                ("before.o", false, true),
                (left, true, false),
                ("between.o", false, true),
                (right, true, false),
                (c, true, false),
                (d, true, false),
                ("after.o", false, true),
            ]
        );
    }
}

#[test]
fn script_operand_errors_are_distinct_from_address_options() {
    for option in ["-T", "--script"] {
        let error = driver("ld.bfd", ["entry.o", option]).err().unwrap().to_string();
        assert!(error.contains("argument"), "{error}");
        let error = driver("ld.bfd", [option, "--no-such-script.ld", "entry.o"]).err().unwrap().to_string();
        assert!(error.contains("--no-such-script.ld") && !error.contains("unknown option"), "{error}");
    }
    for address in ["-Ttext=400000", "-Tdata=401000", "-Tbss=402000"] {
        assert!(matches!(driver("ld.bfd", [address, "entry.o"]), Ok(ControlFlow::Continue(_))));
    }
}

#[test]
fn script_repetition_is_checked_across_spellings() {
    let dir = tempfile::tempdir().unwrap();
    let script = dir.path().join("same.ld");
    std::fs::write(&script, "INPUT(marker.o)").unwrap();
    let path = script.to_str().unwrap();
    let joined = format!("--script={path}");
    let error = driver("ld.bfd", ["-T", path, "between.o", &joined]).err().unwrap().to_string();
    assert!(error.contains(path) && error.contains("appears multiple times"), "{error}");
}
