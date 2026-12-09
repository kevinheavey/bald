use bald_args_diagnostics::{ColorMode, color_mode_with_operands};
use bald_args_spelling::wasm::separate_value;
use bald_wasm_args::parse;

#[test]
fn parser_and_early_reporter_agree_on_color_selection() {
    // Choose roles first so the expectation does not depend on either parser.
    let automatic = ColorMode::Auto.enabled();
    let words = [
        ("-o", true, None),
        ("--entry", true, None),
        ("-oout", false, None),
        ("--", false, None),
        ("-color-diagnostics", false, Some(Ok(true))),
        ("--no-color-diagnostics", false, Some(Ok(false))),
        ("-color-diagnostics=auto", false, Some(Ok(automatic))),
        ("--color-diagnostics=bad", false, Some(Err("bad"))),
    ];
    for mut combination in 0..words.len().pow(4) {
        let mut args = ["-o", "out", "input.o", "", "", "", "", "tail.o"];
        let mut expected = Ok(automatic);
        let mut operand = false;
        let mut positional = false;
        for arg in &mut args[3..7] {
            let (text, takes_value, setting) = words[combination % words.len()];
            combination /= words.len();
            *arg = text;
            if operand {
                operand = false;
            } else if !positional {
                positional = text == "--";
                operand = takes_value;
                if let Some(setting) = setting {
                    expected = setting;
                }
            }
        }
        let parsed = parse(&args, false);
        match expected {
            Ok(on) => assert_eq!(parsed.unwrap().unwrap().1.color_enabled(), on, "{args:?}"),
            Err(value) => assert_eq!(
                parsed.err().expect("invalid final setting accepted").to_string(),
                format!("unknown option: --color-diagnostics={value}"),
                "{args:?}"
            ),
        }
        assert_eq!(
            color_mode_with_operands(&args, separate_value).enabled(),
            expected.unwrap_or(automatic),
            "{args:?}"
        );
    }
}
