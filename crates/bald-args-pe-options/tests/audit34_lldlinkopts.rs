use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::slash::{Flags, finish, handle};
use bald_args_state::ParseState;

/// lld-link 23 reads `/order:@file` with `args::getLines`, which
/// trims each line and drops empty ones and those starting with `#`.
#[test]
fn a34_lldlinkopts_10_order_file_comment_lines_are_skipped() {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("a34_lldlinkopts_10_order.txt");
    std::fs::write(&path, "#hot functions\nfb\n  # indented comment\r\n\nfa\n").unwrap();
    let arg = format!("/order:@{}", path.display());
    let mut state = ParseState::default();
    let mut flags = Flags::for_program(Some("lld-link".as_ref()));
    let before = state.common.aux_hash;
    for word in [arg.as_str(), "/order:@superseded-missing-file", &arg] {
        assert!(handle(word, &mut state, &Diagnostics::default(), &mut flags).unwrap());
    }
    assert!(state.common.args.aux_files.is_empty());
    assert_eq!(state.common.aux_hash, before);
    finish(&mut state, flags).unwrap();
    assert_eq!(state.common.args.aux_files, [path]);
    assert_ne!(state.common.aux_hash, before);
    let order: Vec<String> = state.pe.order.iter().map(ToString::to_string).collect();
    assert_eq!(order, ["fb", "fa"]);
}
