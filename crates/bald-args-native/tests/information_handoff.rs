#![cfg(kani)]

use bald_args_native::information::{LinkParse, address_error_banner, short_version};
use bald_args_state::{ParseState, PrintRequest};
use bald_input_format::InputFormat;
use std::mem::ManuallyDrop;
use std::ops::ControlFlow;

fn format() -> Option<InputFormat> {
    match kani::any::<u8>() {
        0 => None,
        1 => Some(InputFormat::Elf),
        2 => Some(InputFormat::Coff),
        3 => Some(InputFormat::Macho),
        _ => Some(InputFormat::Wasm),
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn only_the_winning_frontend_can_emit_a_rejected_links_version() {
    let requested = format();
    let detected = format();
    let mut link = LinkParse::from(requested);
    if requested.is_none() {
        link.frontend = detected;
    }
    let mut state = ManuallyDrop::new(ParseState::default());
    let (short, long, positional, symbols, bad_address, accepted): (bool, bool, bool, bool, bool, bool) = kani::any();
    state.common.print_version = short;
    if long {
        state.common.deferred_print = Some(PrintRequest::Version);
    }
    if positional {
        state.input.push_file("o");
    }
    if symbols {
        state.elf_link.just_symbols.push("s".into());
    }

    let mut rendered = 0;
    let banner = || {
        rendered += 1;
        String::from("v")
    };
    if bad_address {
        address_error_banner(&state, banner, Some(&mut link.version_banner));
    } else {
        let response = short_version(&state, true, banner, Some(&mut link.version_banner));
        if let ControlFlow::Break(text) = response {
            assert!(short && !positional);
            assert_eq!(text, "v");
            assert!(link.version_banner.is_none());
            kani::cover!(symbols, "a symbol-only input terminates a short version request");
            return;
        }
        assert!(!short || positional);
        if long {
            // The caller returns the separately rendered terminating version reply.
            return;
        }
    }
    let due = short || (bad_address && long);
    assert_eq!(rendered, u8::from(due));
    let may_fallback = requested.is_none() && matches!(detected, None | Some(InputFormat::Wasm));
    let mut probed = None;
    let mut native = false;
    let winner = link.reject(
        |probe| {
            probed = Some(probe);
            accepted.then_some(1)
        },
        |text| {
            native = true;
            assert_eq!(text.as_deref(), due.then_some("v"));
            2
        },
    );
    assert_eq!(probed, may_fallback.then_some(detected.is_none()));
    assert_eq!(native, !(may_fallback && accepted));
    assert_eq!(winner, if native { 2 } else { 1 });
    kani::cover!(bad_address && long && !short && !native, "Wasm owns a long version on an address error");
    kani::cover!(probed == Some(true) && native && short, "a declined probe returns the pending native banner");
    kani::cover!(requested.is_some() && native && short && positional, "forced native retains a continuing version");
}

#[kani::proof]
#[kani::unwind(5)]
fn only_positional_files_make_elf_short_version_continue() {
    use bald_args_common::InputKind;
    let mut state = ManuallyDrop::new(ParseState::default());
    // Reserve before choosing the records so the allocation is independent of their provenance.
    state.input.inputs.reserve_exact(3);
    state.common.print_version = true;
    let words: [u8; 3] = kani::any();
    let mut positional = false;
    let mut library = false;
    let mut script = false;
    for word in words {
        match word {
            0 => {
                positional = true;
                state.input.push_file("o");
            }
            1 => {
                positional = true;
                let input = state.input.input::<true>(InputKind::NativeFile(std::path::PathBuf::new()));
                state.input.inputs.push(input);
            }
            2 => {
                library = true;
                state.input.push(InputKind::Lib(String::new()));
            }
            _ => {
                script = true;
                state.input.push(InputKind::File("o".into()));
            }
        }
        let mut pending = None;
        let result = short_version(&state, true, || String::from("v"), Some(&mut pending));
        assert_eq!(result.is_continue(), positional);
        assert_eq!(pending.as_deref(), positional.then_some("v"));
        if let ControlFlow::Break(text) = result {
            assert_eq!(text, "v");
        }
    }
    kani::cover!(!positional && library && script, "library and script records still terminate");
    kani::cover!(words[2] == 1 && library && script, "a final native path resumes the link");
}
