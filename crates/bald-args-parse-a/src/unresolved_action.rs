use bald_args_elf::UndefAction;
use bald_args_state::ElfLinkState;

/// Apply a severity or output-retention option after spelling resolution.
pub fn apply(state: &mut ElfLinkState, flag: &str, lld: bool) -> bool {
    match flag {
        "--warn-unresolved-symbols" => state.undef_action = UndefAction::Warn,
        "--error-unresolved-symbols" => state.undef_action = UndefAction::Fail,
        "--noinhibit-exec" | "--noinhibit_exec" if flag == "--noinhibit-exec" || !lld => {
            state.undef_action = UndefAction::ReportOnly;
            state.noinhibit_exec = true;
        }
        _ => return false,
    }
    true
}
