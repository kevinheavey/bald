use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::{lld, pe};
use bald_args_state::ParseState;

/// Large addresses, high entropy, no-execute, DLL and base address.
type Requests = (Option<bool>, bool, bool, bool, Option<u64>);

fn step(word: &str, (large, entropy, nx, dll, base): Requests) -> Requests {
    let mut state = ParseState::default();
    state.pe.large_address_aware = large;
    state.pe.header.high_entropy_va = entropy;
    state.pe.header.nx_compat = nx;
    if dll {
        state.common.mode.set_platform_shared::<true>();
    } else {
        state.common.mode.set_platform_shared::<false>();
    }
    state.common.args.pe_dll_option = dll.then_some("/dll");
    state.common.args.image_base = base;
    let diag = Diagnostics::default();
    let handled = if word.starts_with("/highentropyva") {
        lld::handle(word, &mut state, &diag, &mut lld::Pending::default(), true)
    } else {
        pe::handle(word, &mut state, &diag, pe::Syntax::LldLink)
    };
    assert!(handled.unwrap(), "{word}");
    let shared = state.common.mode.shared();
    assert_eq!(state.common.args.pe_dll_option, shared.then_some("/dll"), "{word}");
    (
        state.pe.large_address_aware,
        state.pe.header.high_entropy_va,
        state.pe.header.nx_compat,
        shared,
        state.common.args.image_base,
    )
}

#[test]
fn each_address_option_changes_only_its_own_request() {
    for large in [None, Some(false), Some(true)] {
        for flags in 0..8 {
            for base in [None, Some(0), Some(u64::MAX)] {
                let old @ (_, entropy, nx, dll, _) = (large, flags & 1 != 0, flags & 2 != 0, flags & 4 != 0, base);
                for (word, new) in [
                    ("/largeaddressaware", (Some(true), entropy, nx, dll, base)),
                    ("/largeaddressaware:no", (Some(false), entropy, nx, dll, base)),
                    ("/highentropyva", (large, true, nx, dll, base)),
                    ("/highentropyva:no", (large, false, nx, dll, base)),
                    ("/nxcompat", (large, entropy, true, dll, base)),
                    ("/nxcompat:no", (large, entropy, false, dll, base)),
                    ("/dll", (large, entropy, nx, true, base)),
                    ("/base:0x22000000", (large, entropy, nx, dll, Some(0x2200_0000))),
                ] {
                    assert_eq!(step(word, old), new, "{word} after {old:?}");
                }
            }
        }
    }
}
