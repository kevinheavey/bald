use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::pe;
use bald_args_state::ParseState;

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic for a valid COFF option")
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("a valid COFF option constructed and discarded an error")
}

// Specialize each literal call before Kani explores the symbolic prior state.
pub fn check_address_step<const EVENT: u8>() {
    let mut state = std::mem::ManuallyDrop::new(ParseState::default());
    let (large, entropy, nx, dll, base): (Option<bool>, bool, bool, bool, Option<u64>) = kani::any();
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
    let mut pending = std::mem::ManuallyDrop::new(bald_args_pe_options::lld::Pending::default());
    let result = match EVENT {
        0 => pe::handle("/largeaddressaware", &mut state, &diag, pe::Syntax::LldLink),
        1 => pe::handle("/largeaddressaware:no", &mut state, &diag, pe::Syntax::LldLink),
        2 => bald_args_pe_options::lld::handle("/highentropyva", &mut state, &diag, &mut pending, true),
        3 => bald_args_pe_options::lld::handle("/highentropyva:no", &mut state, &diag, &mut pending, true),
        4 => pe::handle("/nxcompat", &mut state, &diag, pe::Syntax::LldLink),
        5 => pe::handle("/nxcompat:no", &mut state, &diag, pe::Syntax::LldLink),
        6 => pe::handle("/dll", &mut state, &diag, pe::Syntax::LldLink),
        _ => pe::handle("/base:0x22000000", &mut state, &diag, pe::Syntax::LldLink),
    };
    assert!(matches!(*std::mem::ManuallyDrop::new(result), Ok(true)));
    assert_eq!(state.pe.large_address_aware, if EVENT < 2 { Some(EVENT == 0) } else { large });
    assert_eq!(state.pe.header.high_entropy_va, if matches!(EVENT, 2 | 3) { EVENT == 2 } else { entropy });
    assert_eq!(state.pe.header.nx_compat, if matches!(EVENT, 4 | 5) { EVENT == 4 } else { nx });
    assert_eq!(state.common.mode.shared(), dll || EVENT == 6);
    assert_eq!(state.common.args.pe_dll_option, (dll || EVENT == 6).then_some("/dll"));
    assert_eq!(state.common.args.image_base, if EVENT == 7 { Some(0x22000000) } else { base });
}
