use bald_args_diagnostics::Diagnostics;
use bald_args_pe::FunctionPadding::{Bytes, Disabled, MachineDefault};
use bald_args_pe_options::slash::{Flags, handle};
use bald_args_state::ParseState;

#[test]
fn padding_stays_unresolved_when_the_machine_is_known() {
    let diagnostics = Diagnostics::default();
    for machine in ["/machine:x86", "/machine:x64", "/machine:arm64"] {
        let mut flags = Flags::for_program(Some("lld-link".as_ref()));
        let mut state = ParseState::default();
        assert!(handle(machine, &mut state, &diagnostics, &mut flags).unwrap());
        assert_eq!(state.pe.function_pad_min, Disabled);
        for (word, encoded) in [
            ("/functionpadmin", MachineDefault),
            ("/functionpadmin:0", Bytes(0)),
            ("/functionpadmin:", MachineDefault),
            ("/functionpadmin:5", Bytes(5)),
            ("/functionpadmin:6", Bytes(6)),
            ("/functionpadmin:4294967294", Bytes(u32::MAX - 1)),
            ("/functionpadmin:4294967295", Bytes(u32::MAX)),
        ] {
            assert!(handle(word, &mut state, &diagnostics, &mut flags).unwrap());
            assert_eq!(state.pe.function_pad_min, encoded);
        }
        let error = handle("/functionpadmin:4294967296", &mut state, &diagnostics, &mut flags).unwrap_err();
        assert_eq!(error.to_string(), "/functionpadmin: invalid argument: 4294967296");
        assert_eq!(state.pe.function_pad_min, Bytes(u32::MAX));
    }
}
