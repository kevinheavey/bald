#![cfg(kani)]

#[allow(dead_code, reason = "called by a Kani stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("an accepted raw plugin option should not format a diagnostic");
}

#[allow(dead_code, reason = "called by a Kani stub")]
fn unexpected_wrapper(_: &str) -> bool {
    panic!("this raw index or dash-prefixed backend option reached GCC wrapper path detection")
}

#[kani::proof]
#[kani::stub(bald_args_state::is_gcc_lto_wrapper, unexpected_wrapper)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(26)]
fn mingw_ignores_raw_index_list_operands_but_forwards_backend_options() {
    use bald_args_pe_compat::ignore_mingw_plugin_option;
    let bare = "thinlto-index-only";
    let word = if kani::any() { "thinlto-index-only=Dir/é.list" } else { "thinlto-index-only==Other" };
    let end: usize = kani::any();
    kani::assume((bare.len()..=word.len()).contains(&end) && word.is_char_boundary(end));
    assert!(matches!(ignore_mingw_plugin_option(&word[..end]), Ok(true)));
    assert!(matches!(ignore_mingw_plugin_option("-debug-pass-manager"), Ok(false)));
    kani::cover!(end == bare.len(), "the raw index switch is bare");
    kani::cover!(end == bare.len() + 1, "the raw list operand is explicitly empty");
    kani::cover!(end == word.len(), "the raw option includes the complete filename");
}
