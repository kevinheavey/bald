//! The settings of a parsed command line reach the report of conflicting outputs.
use bald_args_common::{IcfArg, InputKind};
use bald_args_elf::OutputKind;
use bald_args_native::elf_output::{finish_options, resolve};
use bald_args_state::{IcfRequest, ParseState};

fn state(kinds: &[OutputKind]) -> ParseState<'static> {
    let mut state = ParseState::default();
    state.set_lld(true, Vec::new());
    for &kind in kinds {
        state.common.mode.select(kind, false).unwrap();
    }
    state.diagnostics.args.error_limit = 0;
    state
}

fn message(state: &mut ParseState<'_>) -> String {
    match finish_options(state, false, true) {
        Err(error) => error.to_string(),
        Ok(()) => resolve(state, false).expect_err("the output kinds conflict").to_string(),
    }
}

#[test]
fn every_setting_reaches_its_line() {
    let mut early = state(&[OutputKind::Pie, OutputKind::Relocatable]);
    early.input.push_file("x");
    early.elf_dynamic.args.filter.push(String::new());
    early.elf_dynamic.args.auxiliary.push(String::new());
    let lines = "-F may not be used without -shared\n-f may not be used without -shared\n";
    assert_eq!(message(&mut early), format!("{lines}-r and -pie may not be used together"));

    early.diagnostics.args.gdb_index = true;
    early.common.icf = IcfRequest::Mode(IcfArg::Safe);
    early.elf_link.args.export_dynamic = true;
    let all = format!(
        "{lines}-r and --gdb-index may not be used together\n-r and --icf may not be used together\n\
         -r and -pie may not be used together\n-r and --export-dynamic may not be used together"
    );
    assert_eq!(message(&mut early), all);
    early.diagnostics.args.error_limit = 1;
    assert_eq!(
        message(&mut early),
        "-F may not be used without -shared\n\
         too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
    );
}

#[test]
fn only_a_link_without_an_input_source_reports_no_inputs() {
    let kinds = [OutputKind::Shared, OutputKind::Pie, OutputKind::Relocatable];
    let sources: [fn(&mut ParseState<'static>); 4] = [
        |state| {
            state.input.push_file("x");
        },
        |state| {
            state.input.push(InputKind::Lib(String::new()));
        },
        |state| state.elf_link.args.just_symbols.push(String::new()),
        |state| state.script.startup_file = Some(std::path::PathBuf::new()),
    ];
    assert_eq!(message(&mut state(&kinds)), "no input files");
    for source in sources {
        let mut state = state(&kinds);
        source(&mut state);
        assert!(message(&mut state).starts_with("-shared and -pie may not be used together\n"));
    }
    // A command that does not link has no need of an input.
    let error = finish_options(&mut state(&kinds), false, false).expect_err("the output kinds conflict");
    assert!(error.to_string().starts_with("-shared and -pie may not be used together\n"));
}
