#![cfg(kani)]

use bald_args_diagnostics::{ColorMode, color_with_operands};
use bald_args_spelling::wasm::separate_value;
use std::io::Stderr;
use std::sync::atomic::{AtomicBool, Ordering};

// Model argument roles before spelling them. A value may itself spell any
// switch or the separator. Only options before a real separator participate.
static WORDS: [&str; 8] = [
    "input.o",
    "-o",
    "--entry",
    "-oout",
    "--",
    "-color-diagnostics",
    "--no-color-diagnostics",
    "--color-diagnostics=bad",
];

#[kani::proof]
#[kani::unwind(32)]
fn wasm_color_follows_last_option_outside_operands() {
    let choices: [u8; 4] = kani::any();
    let mut args = [""; 4];
    let mut enabled = false;
    let mut operand = false;
    let mut positional = false;
    for (i, choice) in choices.into_iter().enumerate() {
        let index = usize::from(choice & 7);
        args[i] = WORDS[index];
        if operand {
            operand = false;
        } else if !positional {
            match index {
                1 | 2 => operand = true,
                4 => positional = true,
                5 => enabled = true,
                6 | 7 => enabled = false,
                _ => {}
            }
        }
    }
    // Each input borrows its word directly from WORDS. Evaluate the real
    // grammar once per spelling to avoid rechecking it at every position.
    let arities = WORDS.map(separate_value);
    let takes_operand = |arg: &str| {
        let index = WORDS.iter().position(|&word| std::ptr::eq(word, arg)).unwrap();
        arities[index]
    };
    assert_eq!(color_with_operands(&args, takes_operand), enabled);
}

#[kani::proof]
#[kani::unwind(32)]
fn wasm_invalid_color_supersedes_forced_color_unless_consumed() {
    let consumed: bool = kani::any();
    let enabled = if consumed {
        color_with_operands(&["--color-diagnostics", "-o", "--color-diagnostics=bad"], separate_value)
    } else {
        color_with_operands(&["--color-diagnostics", "-oout", "--color-diagnostics=bad"], separate_value)
    };
    assert_eq!(enabled, consumed);
}

static TERMINAL: AtomicBool = AtomicBool::new(false);

fn stderr_is_terminal(_: &Stderr) -> bool {
    TERMINAL.load(Ordering::Relaxed)
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(<std::io::Stderr as std::io::IsTerminal>::is_terminal, stderr_is_terminal)]
fn wasm_color_operand_spelling_and_terminal() {
    let bytes: [u8; 6] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= bytes.len());
    let value = &bytes[..length];
    let Ok(text) = std::str::from_utf8(value) else { return };
    let terminal: bool = kani::any();
    TERMINAL.store(terminal, Ordering::Relaxed);
    let actual = ColorMode::parse(text).map(ColorMode::enabled);
    let expected = match value {
        b"always" => Some(true),
        b"never" => Some(false),
        b"auto" => Some(terminal),
        _ => None,
    };
    assert_eq!(actual, expected);
    kani::cover!(value == b"auto" && terminal, "auto enables color on a terminal");
    kani::cover!(value == b"auto" && !terminal, "auto disables color on a pipe");
    kani::cover!(length == 6 && !text.is_ascii(), "a six-byte non-ASCII mode is rejected");
}
