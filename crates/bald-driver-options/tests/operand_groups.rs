use bald_driver_options::{
    Driver,
    scan::{Options, controls, max_operands, operand_count},
};

#[test]
fn a_section_owns_three_words_that_look_like_the_end_of_the_options() {
    let words = ["-sectcreate", "--", "--", "--", "-Lreal"];
    let mut options = Options::new(&words, Driver::Macho);
    assert_eq!(options.next(), Some(("-sectcreate", &words[1..4])));
    assert_eq!(options.next(), Some(("-Lreal", &words[5..5])));
}

#[test]
fn a_native_export_owns_a_symbol_that_looks_like_a_switch() {
    for symbol in ["--", "-m"] {
        let words = ["--export", symbol, "entry.o"];
        assert_eq!(Options::new(&words, Driver::Native).next(), Some(("--export", &words[1..2])));
    }
}

#[test]
fn an_owned_terminator_or_option_does_not_control_the_next_word() {
    for owner in ["--", "-o"] {
        let args = ["-o", owner, "-w", "--", "-w"];
        assert_eq!(controls(&args, || Driver::Elf, |s| s == "-w").collect::<Vec<_>>(), ["-w"]);
    }
}

// The scan for search directories looks back no further than this maximum.
#[test]
fn no_option_owns_more_words_than_its_driver_maximum() {
    let tables = [
        include_str!("../src/elf.txt"),
        include_str!("../src/macho.txt"),
        include_str!("../src/coff.txt"),
        include_str!("../src/mingw.txt"),
        include_str!("../src/native.txt"),
        include_str!("../src/gnu-pe.txt"),
        include_str!("../../bald-args-spelling/src/gnu-options.txt"),
        include_str!("../../bald-args-spelling/src/parsed-options.txt"),
    ];
    let names = tables.iter().flat_map(|table| table.lines()).filter(|line| !line.starts_with('#'));
    let names =
        names.flat_map(str::split_whitespace).chain(["-m", "-o", "-L", "-G", "-l", "--threads", "--rsp-quoting"]);
    let spellings: Vec<_> = names
        .flat_map(|name| {
            let bare = name.trim_start_matches('-');
            [name.to_owned(), format!("-{bare}"), format!("--{bare}"), format!("/{bare}"), format!("{name}x")]
        })
        .collect();
    for driver in [Driver::Native, Driver::Gnu, Driver::Ld, Driver::GnuPe, Driver::Elf, Driver::Macho, Driver::Mingw] {
        for word in &spellings {
            for next in [None, Some("1"), Some("name")] {
                assert!(operand_count(driver, word, next) <= max_operands(driver), "{driver:?} {word} {next:?}");
            }
        }
    }
}
