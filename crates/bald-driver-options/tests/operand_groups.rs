use bald_driver_options::{
    Driver,
    scan::{Options, controls},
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
