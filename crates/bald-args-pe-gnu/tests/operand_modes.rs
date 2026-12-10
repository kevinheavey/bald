use bald_args_pe_gnu::ParserDriver;
use std::ffi::OsStr;

#[test]
fn configured_pe_drivers_do_not_read_emulations_from_their_long_option_values() {
    let program = Some(OsStr::new("x86_64-w64-mingw32-ld"));
    for option in ["-heap", "-output-def", "-out-implib", "-file-alignment"] {
        assert!(ParserDriver::select(program, &[option, "-mwasm32"], false, None).is_pe(), "{option}");
        assert!(ParserDriver::select(program, &[option, "-melf_x86_64"], false, None).is_pe(), "{option}");
        assert!(
            !ParserDriver::select(program, &[option, "-mwasm32", "-m", "elf_x86_64"], false, None).is_pe(),
            "{option}"
        );
    }
    for args in [
        vec!["-major-image-version", "1"],
        vec!["-minor-image-version", "2"],
        vec!["-major-image-version=1"],
        vec!["-minor-image-version=2"],
        vec!["-mllvm", "-mi386pep"],
    ] {
        assert!(ParserDriver::select(program, &args, false, None).is_pe(), "{args:?}");
    }
    for program in ["bald", "ld"] {
        for value in ["-mwasm32", "-melf_x86_64"] {
            assert!(
                ParserDriver::select(Some(OsStr::new(program)), &["-m", "i386pep", "-output-def", value], false, None)
                    .is_pe(),
                "{program} {value}"
            );
        }
    }
}
