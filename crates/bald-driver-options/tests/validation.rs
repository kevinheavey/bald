use bald_driver_options::{Driver, Matched, validate};

const PLAIN: Option<Matched> = Some(Matched { short_joined: false });
const JOINED: Option<Matched> = Some(Matched { short_joined: true });

#[test]
fn worker_extensions_ignore_everything_after_the_first_equals() {
    for driver in [
        Driver::Native,
        Driver::Gnu,
        Driver::Ld,
        Driver::GnuPe,
        Driver::Elf,
        Driver::Macho,
        Driver::Coff,
        Driver::Mingw,
    ] {
        for word in ["--threads", "--threads=", "--threads=2=λ"] {
            assert_eq!(validate(driver, word), PLAIN, "{driver:?} {word}");
        }
    }
    assert_eq!(validate(Driver::Elf, "--threads-extra=1"), None);
}

#[test]
fn gnu_clusters_can_override_foreign_spellings() {
    for driver in [Driver::Ld, Driver::Gnu, Driver::GnuPe] {
        assert_eq!(validate(driver, "-wx"), PLAIN);
        assert_eq!(validate(driver, "-WX"), None);
        assert_eq!(validate(driver, "--"), PLAIN);
    }
    assert_eq!(validate(Driver::Coff, "-WX"), PLAIN);
    assert_eq!(validate(Driver::Elf, "--"), None);
}

#[test]
fn coff_compatibility_splits_at_one_colon_and_folds_only_ascii() {
    for word in ["/WiNmD:nO", "-CLRImageType:λ", "/ifcmap:one:two", "-ifcDEBUGrecords"] {
        assert_eq!(validate(Driver::Coff, word), PLAIN, "{word}");
    }
    for word in ["/WINMD", "/winmd:No:", "/ifcmapExtra", "?ifcmap", "λwinmd:no"] {
        assert_eq!(validate(Driver::Coff, word), None, "{word}");
    }
}

#[test]
fn mingw_scripts_exclude_address_prefixes_and_keep_the_joined_operand() {
    assert_eq!(validate(Driver::Mingw, "-T"), PLAIN);
    for word in ["-Tα=a", "-TText"] {
        assert_eq!(validate(Driver::Mingw, word), JOINED, "{word}");
    }
    for word in ["-Ttext=4", "-Tdata42", "-TbssFile"] {
        assert_eq!(validate(Driver::Mingw, word), None, "{word}");
    }
}

#[test]
fn pe_library_uses_the_validated_short_option_bit_only_for_mingw() {
    for (driver, matched) in [(Driver::GnuPe, PLAIN), (Driver::Mingw, JOINED), (Driver::Elf, JOINED)] {
        let word = "-lα=o";
        let result = validate(driver, word);
        assert_eq!(result, matched, "{driver:?}");
        let expected = (driver != Driver::Elf).then_some("α=o");
        assert_eq!(result.unwrap().pe_library(driver, word), expected);
        assert_eq!(validate(driver, "-l").unwrap().pe_library(driver, "-l"), None);
    }
    let long = Matched { short_joined: false };
    assert_eq!(long.pe_library(Driver::Mingw, "-lname"), None);
    assert_eq!(long.pe_library(Driver::GnuPe, "-lname"), Some("name"));
}
