use bald_args_diagnostics::Diagnostics;
use bald_args_pe::Subsystem;
use bald_args_pe_defaults::gnu::finish;
use bald_args_pe_values::mingw::{set_subsystem, set_version};
use bald_args_state::ParseState;

/// With an OS or subsystem component anywhere in argv, LLVM builds one
/// /subsystem from the last assignment to each component. Otherwise it uses
/// only the version attached to the winning subsystem name.
#[test]
fn version_components_survive_a_later_subsystem_name() {
    let components =
        [None, Some("--major-os-version"), Some("--major-subsystem-version"), Some("--minor-subsystem-version")];
    let names = [("console", None, None), ("console:8", Some(8), None), ("console:8.3", Some(8), Some(3))];
    for prior in [(0, 0), (7, 9), (u16::MAX, u16::MAX)] {
        for component in components {
            for after in [false, true] {
                for (name, named_major, named_minor) in names {
                    let mut state = ParseState::default();
                    state.set_lld(true, Vec::new());
                    state.common.args.output_explicit = true;
                    // An earlier --subsystem windows:M.m can set either half.
                    state.pe.header.subsystem_version = prior;
                    state.pe.header.mingw_subsystem_version = prior;
                    if let (false, Some(option)) = (after, component) {
                        set_version(&mut state.pe, option, "12", true).unwrap();
                    }
                    set_subsystem(&Diagnostics::default(), &mut state.pe, name, true).unwrap();
                    if let (true, Some(option)) = (after, component) {
                        set_version(&mut state.pe, option, "12", true).unwrap();
                    }
                    finish(&mut state);

                    let half = |option, named: Option<u16>, prior| {
                        if component == Some(option) && (after || named.is_none()) {
                            12
                        } else {
                            named.unwrap_or(prior)
                        }
                    };
                    let expected = if component.is_some() {
                        (
                            half("--major-subsystem-version", named_major, prior.0),
                            half("--minor-subsystem-version", named_minor, prior.1),
                        )
                    } else {
                        named_major.map_or((6, 0), |major| (major, named_minor.unwrap_or(0)))
                    };
                    let case = format!("{component:?} after={after} {name} {prior:?}");
                    assert_eq!(state.pe.header.subsystem_version, expected, "{case}");
                    assert_eq!(state.pe.subsystem, Some(Subsystem(3)), "{case}");
                    let os = if component == Some("--major-os-version") { (12, 0) } else { (6, 0) };
                    assert_eq!(state.pe.header.os_version, os, "{case}");
                }
            }
        }
    }
}
