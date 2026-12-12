use std::ops::ControlFlow;

#[test]
fn lld_accepts_named_lto_save_stages_and_rejects_unknown_stages() {
    for stage in [
        "prelink",
        "resolution",
        "preopt",
        "promote",
        "internalize",
        "import",
        "opt",
        "precodegen",
        "combinedindex",
        "",
        "all",
        "preopt,opt",
        "unknown",
    ] {
        let option = format!("--save-temps={stage}");
        let result = crate::support::driver("ld.lld", [option.as_str(), "a.o"]);
        if matches!(stage, "" | "all" | "preopt,opt" | "unknown") {
            assert!(result.is_err(), "{stage}");
        } else {
            let ControlFlow::Continue(args) = result.unwrap() else { panic!("unexpected print request") };
            assert!(args.elf.diagnostics.save_temps, "{stage}");
        }
    }
}
