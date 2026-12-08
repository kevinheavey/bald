use bald_args_diagnostics::{ColorMode, color_mode_with_operands, requested_color};

#[test]
fn color_settings_take_the_last_value_before_the_separator() {
    assert!(!requested_color(&[]));
    assert!(requested_color(&["--color-diagnostics=always"]));
    assert!(requested_color(&["-color-diagnostics=always"]));
    assert!(!requested_color(&["--color-diagnostics", "--no-color-diagnostics"]));
    assert!(requested_color(&["--no-color-diagnostics", "--color-diagnostics"]));
    assert!(!requested_color(&["--color-diagnostics", "--color-diagnostics=never"]));
    assert!(requested_color(&["--color-diagnostics", "--", "--no-color-diagnostics"]));
    assert!(!requested_color(&["--", "--color-diagnostics=always"]));
}

#[test]
fn early_color_skips_operands_and_stops_at_a_real_separator() {
    let color = |args: &[&str]| color_mode_with_operands(args, |arg| arg == "-o");
    assert_eq!(color(&["-o", "--color-diagnostics=always"]), ColorMode::Auto);
    assert_eq!(color(&["--color-diagnostics=always", "-o", "--color-diagnostics=never"]), ColorMode::Always);
    assert_eq!(color(&["-o", "--", "--color-diagnostics=always"]), ColorMode::Always);
    assert_eq!(color(&["--", "--color-diagnostics=always"]), ColorMode::Auto);
    assert_eq!(
        color_mode_with_operands(&["input.o"], |_| panic!("no candidate needs a grammar lookup")),
        ColorMode::Auto
    );
}
