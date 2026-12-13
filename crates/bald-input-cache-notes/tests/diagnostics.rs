use bald_args_diagnostics::{RetainedDiagnostic, WarningDependency};
use bald_input_cache_notes::{diagnostic, diagnostic_path, replayed_warning, replayed_warning_path};

#[test]
fn dependency_tags_preserve_order_and_legacy_warning_text() {
    let dependencies = [
        WarningDependency::StackContributors,
        WarningDependency::Unknown,
        WarningDependency::Command,
        WarningDependency::CommonResolution,
    ];
    let text = "same text\0:cmd";
    let mut paths: Vec<_> = dependencies
        .iter()
        .enumerate()
        .rev()
        .map(|(index, &dependency)| diagnostic_path(index + 8, &RetainedDiagnostic { text: text.into(), dependency }))
        .collect();
    paths.sort_unstable();
    for (path, dependency) in paths.iter().zip(dependencies) {
        assert_eq!(replayed_warning(path), Some(text));
        assert_eq!(diagnostic(path), Some((text, dependency)));
    }
}

#[test]
fn legacy_and_unrecognized_dependencies_require_unchanged_inputs() {
    for path in [
        replayed_warning_path(1, "message"),
        "\0bald-warning\x0000000001:future\0message".into(),
        "\0bald-warning\0bad:cmd\0message".into(),
    ] {
        assert_eq!(diagnostic(&path), Some(("message", WarningDependency::Unknown)));
    }
    assert_eq!(diagnostic("missing.o"), None);
}
