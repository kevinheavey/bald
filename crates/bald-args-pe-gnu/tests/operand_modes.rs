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

#[test]
fn an_expansion_only_borrows_the_original_operand_and_a_short_option_never_splits() {
    use bald_args_spelling::ArgumentCursor;
    let elf = ParserDriver::Elf { bfd_semantics: false };
    for value in ["", "-shared", "a=b"] {
        let source = format!("--out={value}");
        let mut argv = ArgumentCursor::new(["-pie"].into_iter(), true);
        assert_eq!(elf.prepare_argument(&mut argv, "--output=unused", &source, true, false), ("--output", None));
        assert_eq!(argv.collect::<Vec<_>>(), [value, "-pie"]);
    }
    let mut argv = ArgumentCursor::new(["-pie"].into_iter(), true);
    assert_eq!(elf.prepare_argument(&mut argv, "-output=x", "-output=x", false, true), ("-output=x", None));
    assert_eq!(argv.next(), Some("-pie"));
}

#[test]
fn undefined_distinguishes_native_lookahead_from_gnu_and_macho() {
    use bald_args_spelling::ArgumentCursor;
    for (driver, expected) in [
        (ParserDriver::Native, "--undefined-treatment"),
        (ParserDriver::Ld, "--undefined"),
        (ParserDriver::Gnu, "--undefined"),
        (ParserDriver::Macho { pe_emulation: false, lld: true }, "-undefined"),
        (ParserDriver::Elf { bfd_semantics: true }, "-undefined"),
    ] {
        let mut argv = ArgumentCursor::new(["warning", "-pie"].into_iter(), driver.elf_lld_syntax());
        assert_eq!(driver.prepare_argument(&mut argv, "-undefined", "-undefined", false, false).0, expected);
        assert_eq!(argv.collect::<Vec<_>>(), ["warning", "-pie"]);
    }
}

#[test]
fn gnu_short_operand_protection_exempts_shared_and_gnu_long_names() {
    use bald_args_pe_gnu::{GnuPeTable, elf_short_operand};
    let rewrite = |driver: ParserDriver, arg: &'static str| {
        let mut argv = bald_args_spelling::ArgumentCursor::new(std::iter::empty(), driver.elf_lld_syntax());
        driver.prepare_argument(&mut argv, arg, arg, false, false).1
    };
    assert!(elf_short_operand("-heap=3"));
    assert!(!elf_short_operand("-base-file"));
    assert!(!elf_short_operand("-out-implib"));
    for driver in [ParserDriver::Gnu, ParserDriver::Ld] {
        assert_eq!(rewrite(driver, "-heap=3"), None);
        assert_eq!(rewrite(driver, "-out-implib"), Some(("--", "out-implib")));
    }
    assert_eq!(rewrite(ParserDriver::GnuPe(GnuPeTable::I386), "-heap=3"), Some(("--", "heap=3")));
}
