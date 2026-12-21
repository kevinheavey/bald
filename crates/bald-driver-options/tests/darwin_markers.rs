use bald_driver_options::{Driver, ProgramDriver, scan::macho_options, scan::selected_driver};

#[test]
fn cached_macho_cursor_can_overshoot_one_marker_and_reach_another() {
    let operands = ["-sectcreate", "-arch", "-bundle", "-dylib"];
    assert!(!macho_options(&operands));
    let mut args = operands.to_vec();
    args.push("-dead_strip");
    assert!(macho_options(&args));
    assert_eq!(selected_driver(ProgramDriver::Ld, &args, false), Driver::Macho);
    assert_eq!(selected_driver(ProgramDriver::Ld, &args, true), Driver::GnuPe);
    assert_eq!(selected_driver(ProgramDriver::Elf, &args, false), Driver::Elf);
}

#[test]
fn markers_require_both_a_spelling_and_a_visible_head() {
    for arg in ["-arch", "-U", "-macosx_version_min", "-é_version_min"] {
        assert!(macho_options(&[arg]), "{arg}");
        assert!(!macho_options(&["-o", arg]), "{arg}");
        assert!(!macho_options(&["--", arg]), "{arg}");
    }
    for arg in ["x_version_min", "-macosx_version_min=11", "-Uname", "-architecture"] {
        assert!(!macho_options(&[arg]), "{arg}");
    }
}
