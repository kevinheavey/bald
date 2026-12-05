#![cfg(kani)]

use bald_args_elf::UndefAction;
use bald_args_parse_a::unresolved_action::apply;
use bald_args_state::ElfLinkState;

#[derive(Clone, Copy, Debug, PartialEq, kani::Arbitrary)]
enum OptionFlag {
    Warn,
    Error,
    KeepOutput,
}

impl OptionFlag {
    fn spelling(self) -> &'static str {
        match self {
            Self::Warn => "--warn-unresolved-symbols",
            Self::Error => "--error-unresolved-symbols",
            Self::KeepOutput => "--noinhibit-exec",
        }
    }
}

#[kani::proof]
#[kani::unwind(32)]
fn gnu_unresolved_severity_pair() {
    let a: OptionFlag = kani::any();
    let b: OptionFlag = kani::any();
    let mut state = ElfLinkState::default();
    assert!(apply(&mut state, a.spelling(), false));
    assert!(apply(&mut state, b.spelling(), false));
    let warn = b == OptionFlag::Warn || (b == OptionFlag::KeepOutput && a == OptionFlag::Warn);
    let keep = a == OptionFlag::KeepOutput || b == OptionFlag::KeepOutput;
    let expected = if warn { UndefAction::Warn } else if keep { UndefAction::ReportOnly } else { UndefAction::Fail };
    assert_eq!(state.undef_action, expected);
}
