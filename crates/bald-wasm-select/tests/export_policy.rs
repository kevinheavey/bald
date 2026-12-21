use bald_args_diagnostics::Diagnostics;
use bald_wasm_options::Options;
use bald_wasm_select::select::missing_export;
use bald_wasm_unresolved::{Flag, Requests};

fn options(flags: &[Flag<'_>], limit: usize) -> Options {
    let mut q = Requests::default();
    for &flag in flags {
        q.apply(flag);
    }
    let mut options = Options { unresolved: q.resolve().unwrap(), ..Options::default() };
    options.diagnostics.error_limit = limit;
    options
}

#[test]
fn promoted_exports_share_the_error_queue_and_leave_one_extra_report() {
    let opts = options(&[Flag::Warn, Flag::Symbols("report-all"), Flag::ImportUndefined], 2);
    let diagnostics = Diagnostics::default();
    diagnostics.retain_warnings();
    diagnostics.report_warnings_as_errors();
    let mut errors = vec![String::from("earlier")];
    for name in ["føø", "second", "over-budget"] {
        missing_export(&opts, &diagnostics, name, &mut errors);
    }
    assert_eq!(
        errors,
        ["earlier", "symbol exported via --export not found: føø", "symbol exported via --export not found: second"]
    );
    assert_eq!(diagnostics.warnings(), 0);
    assert!(diagnostics.take_retained_warnings().is_empty());
}

#[test]
fn warning_text_and_silencing_reach_the_actual_sink() {
    let opts = options(&[Flag::Warn], 1);
    let diagnostics = Diagnostics::default();
    diagnostics.retain_warnings();
    let mut errors = vec![String::from("one"), String::from("extra")];
    missing_export(&opts, &diagnostics, "λίστα", &mut errors);
    diagnostics.silence();
    diagnostics.report_warnings_as_errors();
    missing_export(&opts, &diagnostics, "quiet", &mut errors);
    assert_eq!(errors, ["one", "extra"]);
    assert_eq!(diagnostics.warnings(), 1);
    assert_eq!(diagnostics.take_retained_warnings(), ["symbol exported via --export not found: λίστα"]);
}

#[test]
fn hard_errors_survive_quiet_and_an_unlimited_budget() {
    let diagnostics = Diagnostics::default();
    diagnostics.silence();
    let opts = options(&[Flag::Warn, Flag::Error], 0);
    let mut errors = vec![String::from("earlier")];
    missing_export(&opts, &diagnostics, "", &mut errors);
    missing_export(&opts, &diagnostics, "later", &mut errors);
    for flag in [Flag::Symbols("ignore-all"), Flag::Symbols("import-dynamic"), Flag::AllowUndefined] {
        missing_export(&options(&[flag], 0), &diagnostics, "ignored", &mut errors);
    }
    assert_eq!(
        errors,
        ["earlier", "symbol exported via --export not found: ", "symbol exported via --export not found: later"]
    );
    assert_eq!(diagnostics.warnings(), 0);
}
