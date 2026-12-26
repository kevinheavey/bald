use bald_args_diagnostics::{Diagnostics, WarningDependency};

#[test]
fn held_messages_count_only_once_reported() {
    let diagnostics = Diagnostics::default();
    diagnostics.retain_warnings();
    let discarded = diagnostics.held();
    discarded.warn(format_args!("from an unused layout"));
    let held = diagnostics.held();
    held.warn_with_dependency(format_args!("plain"), WarningDependency::Command);
    held.bfd_warning(format_args!("bfd"), WarningDependency::Command);
    held.recovered_error(format_args!("recovered"));
    assert_eq!((held.warnings(), diagnostics.warnings()), (0, 0));
    diagnostics.report(held.take_retained_diagnostics());

    let direct = Diagnostics::default();
    direct.retain_warnings();
    direct.warn_with_dependency(format_args!("plain"), WarningDependency::Command);
    direct.bfd_warning(format_args!("bfd"), WarningDependency::Command);
    direct.recovered_error(format_args!("recovered"));
    assert_eq!(diagnostics.warnings(), direct.warnings());
    let rows = |from: &Diagnostics| {
        let messages = from.take_retained_diagnostics();
        messages.into_iter().map(|message| (message.text, message.dependency)).collect::<Vec<_>>()
    };
    let rows = (rows(&diagnostics), rows(&direct));
    assert_eq!(rows.0.len(), 3);
    assert!(rows.0 == rows.1);
}

#[test]
fn held_messages_follow_the_policy_they_came_from() {
    let silent = Diagnostics::default();
    silent.silence();
    let held = silent.held();
    held.warn(format_args!("unwanted"));
    assert!(held.take_retained_diagnostics().is_empty());
}

#[test]
fn later_warnings_come_in_the_order_of_their_positions() {
    let diagnostics = Diagnostics::default();
    diagnostics.retain_warnings();
    for (position, text) in [(3, "d"), (1, "b"), (2, "c"), (0, "a")] {
        diagnostics.warn_later(position, format_args!("{text}"));
    }
    assert_eq!(diagnostics.warnings(), 0);
    diagnostics.report_later();
    diagnostics.report_later();
    let texts: Vec<_> = diagnostics.take_retained_diagnostics().into_iter().map(|message| message.text).collect();
    assert_eq!(texts, ["a", "b", "c", "d"]);
}
