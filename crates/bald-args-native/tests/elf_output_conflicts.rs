#![cfg(kani)]

use bald_args_common::IcfArg;
use bald_args_elf::OutputKind;
use bald_args_native::elf_output::report;
use bald_args_state::{IcfRequest, ParseState};
use std::mem::ManuallyDrop;

#[kani::proof]
#[kani::unwind(10)]
fn every_active_lld_output_conflict_is_emitted_in_order_within_the_final_budget() {
    let (shared, pie, partial, filter, auxiliary, index, exports): (bool, bool, bool, bool, bool, bool, bool) =
        kani::any();
    let folding = kani::any::<u8>() % 4;
    let limit: usize = kani::any();
    let mut state = ManuallyDrop::new(ParseState::default());
    state.set_lld(true, Vec::new());
    for (requested, kind) in [(partial, OutputKind::Relocatable), (pie, OutputKind::Pie), (shared, OutputKind::Shared)]
    {
        if requested {
            assert!(state.common.mode.select(kind, false).is_ok());
        }
    }
    if filter {
        state.elf_dynamic.args.filter.push(String::new());
    }
    if auxiliary {
        state.elf_dynamic.args.auxiliary.push(String::new());
    }
    state.common.icf = match folding {
        0 => IcfRequest::Mode(IcfArg::None),
        1 => IcfRequest::Mode(IcfArg::Safe),
        2 => IcfRequest::Mode(IcfArg::All),
        _ => IcfRequest::SafeThunks,
    };
    state.diagnostics.args.error_limit = limit;
    state.diagnostics.args.gdb_index = index;
    state.elf_link.args.export_dynamic = exports;

    // Each bit names a required diagnostic in reference order. The next message
    // must discharge the lowest remaining bit, or account for the whole suffix.
    let mut remaining = u8::from(shared && pie);
    if !shared {
        remaining |= (u8::from(filter) << 1) | (u8::from(auxiliary) << 2);
    }
    if partial {
        remaining |= (u8::from(shared) << 3)
            | (u8::from(index) << 4)
            | (u8::from(folding != 0) << 5)
            | (u8::from(pie) << 6)
            | (u8::from(shared || exports) << 7);
    }
    let needed = remaining.count_ones() as usize;
    let mut emitted = 0usize;
    let mut truncated = false;
    let byte: usize = kani::any();
    report(&state, false, |actual| {
        assert!(remaining != 0 && !truncated);
        let expected = if limit != 0 && emitted == limit {
            truncated = true;
            "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
        } else {
            let first = remaining.trailing_zeros();
            remaining &= remaining - 1;
            emitted += 1;
            match first {
                0 => "-shared and -pie may not be used together",
                1 => "-F may not be used without -shared",
                2 => "-f may not be used without -shared",
                3 => "-r and -shared may not be used together",
                4 => "-r and --gdb-index may not be used together",
                5 => "-r and --icf may not be used together",
                6 => "-r and -pie may not be used together",
                7 => "-r and --export-dynamic may not be used together",
                _ => unreachable!(),
            }
        };
        assert_eq!(actual.len(), expected.len());
        if byte < expected.len() {
            assert_eq!(actual.as_bytes()[byte], expected.as_bytes()[byte]);
        }
    });
    assert_eq!(emitted, if limit == 0 { needed } else { limit.min(needed) });
    assert_eq!(truncated, limit != 0 && limit < needed);
    kani::cover!(partial && pie && filter && auxiliary && emitted == 3 && !truncated);
    kani::cover!(truncated && limit == 2 && shared && !exports);
    kani::cover!(limit == needed && needed == 6 && !truncated);
}

#[kani::proof]
#[kani::unwind(10)]
fn only_a_link_without_an_input_source_replaces_output_errors_with_no_inputs() {
    let (linking, file, library, symbols, startup): (bool, bool, bool, bool, bool) = kani::any();
    let mut state = ManuallyDrop::new(ParseState::default());
    state.set_lld(true, Vec::new());
    for kind in [OutputKind::Shared, OutputKind::Pie, OutputKind::Relocatable] {
        assert!(state.common.mode.select(kind, false).is_ok());
    }
    if file {
        state.input.push_file("x");
    }
    if library {
        state.input.push(bald_args_common::InputKind::Lib(String::new()));
    }
    if symbols {
        state.elf_link.args.just_symbols.push(String::new());
    }
    if startup {
        state.script.startup_file = Some(std::path::PathBuf::new());
    }
    let has_input = file || library || symbols || startup;
    let missing = linking && !has_input;
    state.diagnostics.args.error_limit = 0;
    let mut count = 0;
    let byte: usize = kani::any();
    report(&state, linking, |actual| {
        if count == 0 {
            let expected = if missing { "no input files" } else { "-shared and -pie may not be used together" };
            assert_eq!(actual.len(), expected.len());
            if byte < expected.len() {
                assert_eq!(actual.as_bytes()[byte], expected.as_bytes()[byte]);
            }
        }
        count += 1;
    });
    assert_eq!(count, if missing { 1 } else { 4 });
    kani::cover!(!linking && !has_input && count == 4);
    kani::cover!(linking && symbols && !file && !library && !startup && count == 4);
    kani::cover!(missing && count == 1);
}
