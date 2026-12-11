use bald_driver_options::{Driver, scan};

#[cfg(kani)]
use scan::EmulationOption;

fn arity(_: Driver, word: &str, _: Option<&str>) -> usize {
    usize::from(matches!(word, "-m" | "-o"))
}

fn no_cpu_hint(_: &str) -> bool {
    false
}

fn joined(word: &str) -> Option<&str> {
    match word {
        "-melf" | "-mbad" => Some(&word[2..]),
        _ => None,
    }
}

#[test]
fn selector_models_agree_with_gnu_grouping_on_every_word_and_lookahead() {
    let words = ["-m", "-o", "input.o", "-melf", "-mbad", "", "x"];
    for word in words {
        for next in words.into_iter().map(Some).chain([None]) {
            assert_eq!(scan::operand_count(Driver::Gnu, word, next), arity(Driver::Gnu, word, next));
        }
        assert_eq!(scan::gnu_cpu_hint(word), no_cpu_hint(word));
        if word != "-m" {
            assert_eq!(bald_args_spelling::scan::joined_emulation(word), joined(word));
        }
    }
}

#[test]
fn gnu_long_option_prefixes_keep_their_grammar_in_the_emulation_scan() {
    for line in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines() {
        let Some((name, identity)) = line.split_once(' ') else { continue };
        if !name.starts_with('m') || !identity.starts_with("regular@") {
            continue;
        }
        for end in 2..=name.len() {
            for suffix in ["", "=4"] {
                let spelling = format!("-{}{suffix}", &name[..end]);
                assert_eq!(scan::gnu_emulation_option(&[&spelling, "4"]), None, "{spelling}");
            }
        }
    }
    for rule in include_str!("../../bald-args-spelling/src/parsed-options.txt").lines() {
        let Some((kind, name)) = rule.split_once(' ') else { continue };
        if name.starts_with('m')
            && (kind == "single" || kind == "long" && !bald_args_spelling::short_with_one_dash(name))
        {
            for suffix in ["", "=4"] {
                let spelling = format!("-{name}{suffix}");
                assert!(bald_args_spelling::scan::joined_emulation(&spelling).is_none(), "{spelling}");
            }
        }
    }
    // GNU reserves the long spelling of mri-script for two dashes.
    assert_eq!(scan::gnu_emulation_option(&["-mri-script"]), Some(scan::EmulationOption::Named("ri-script")));
}

// Only a prefix of a catalog entry can expand as a one-dash GNU long name.
// Include both GNU option tables and all their prefixes, including ambiguous ones.
#[test]
fn joined_selectors_skip_only_empty_gnu_abbreviation_results() {
    use bald_args_spelling::EmulationOptions::{Arm, Other, Riscv, Unknown};
    for line in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines() {
        let Some((name, _)) = line.split_once(' ') else { continue };
        if !name.starts_with('m') {
            continue;
        }
        for end in 1..=name.len() {
            let spelling = format!("-{}", &name[..end]);
            if bald_args_spelling::scan::joined_emulation(&spelling).is_some() {
                for emulation in [Unknown, Riscv, Arm, Other] {
                    assert_eq!(
                        bald_args_spelling::gnu_abbreviation_target(&spelling, std::iter::empty(), emulation),
                        Ok(None),
                        "{spelling}"
                    );
                }
            }
        }
    }
}

#[test]
fn short_gnu_commands_match_the_operand_and_terminator_rules() {
    use scan::EmulationOption::{Missing, Named};
    const WORDS: [&str; 10] = ["-o", "--output", "-m", "-melf", "-mbad", "-map-w", "-m486", "--", "", "input.o"];
    fn check(args: &mut Vec<&'static str>) {
        let mut words = args.iter().copied();
        let mut expected = None;
        while let Some(word) = words.next() {
            match word {
                "--" => break,
                "-o" | "--output" => {
                    words.next();
                }
                "-m" => expected = Some(words.next().map_or(Missing, Named)),
                "-melf" | "-mbad" => expected = Some(Named(&word[2..])),
                _ => {}
            }
        }
        assert_eq!(scan::gnu_emulation_option(args), expected, "{args:?}");
        if args.len() < 5 {
            for word in WORDS {
                args.push(word);
                check(args);
                args.pop();
            }
        }
    }
    check(&mut Vec::with_capacity(5));
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(scan::operand_count, arity)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, joined)]
#[kani::stub(scan::gnu_cpu_hint, no_cpu_hint)]
#[kani::unwind(8)]
fn gnu_missing_selector_is_distinct_from_an_empty_name() {
    let words = ["-m", ""];
    let end = if kani::any() { 1 } else { 2 };
    let selection = scan::gnu_emulation_option(&words[..end]);
    assert_eq!(selection, Some(if end == 1 { EmulationOption::Missing } else { EmulationOption::Named("") }));
}

#[cfg(kani)]
fn check_last_emulation(owns_next: bool) {
    let first = if kani::any() { "" } else { "x" };
    let last = if kani::any() { "-melf" } else { "-mbad" };
    let words = ["-m", first, if owns_next { "-o" } else { "input.o" }, last];
    let expected = if owns_next { first } else { &last[2..] };
    let Some(EmulationOption::Named(name)) = scan::gnu_emulation_option(&words) else {
        panic!("visible -m must have a winning operand");
    };
    assert!(std::ptr::eq(name, expected));
    kani::cover!(last == "-mbad");
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(scan::operand_count, arity)]
#[kani::stub(scan::gnu_cpu_hint, no_cpu_hint)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, joined)]
#[kani::unwind(8)]
fn gnu_last_emulation_uses_a_joined_value_only_when_its_word_is_visible() {
    check_last_emulation(false);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(scan::operand_count, arity)]
#[kani::stub(scan::gnu_cpu_hint, no_cpu_hint)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, joined)]
#[kani::unwind(8)]
fn gnu_output_operand_cannot_replace_an_earlier_emulation() {
    check_last_emulation(true);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(12)]
fn gnu_mips_revision_hints_leave_other_joined_selectors_available() {
    let last = kani::any::<u8>() & 0x7f;
    let mut bytes = *b"-mips32r0";
    if kani::any() {
        bytes[5..7].copy_from_slice(b"64");
    }
    bytes[8] = last;
    let word = std::str::from_utf8(&bytes).unwrap();
    assert_eq!(scan::gnu_cpu_hint(word), matches!(last, b'2' | b'3' | b'5' | b'6'));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn gnu_map_and_max_prefixes_precede_the_joined_emulation_value() {
    let last = kani::any::<u8>() & 0x7f;
    let bytes = [b'-', b'm', b'a', last];
    let word = std::str::from_utf8(&bytes).unwrap();
    // -map is a complete Bald spelling, -max abbreviates max-cache-size,
    // and -ma=VALUE starts with a GNU long-option prefix.
    let actual = bald_args_spelling::scan::joined_emulation(word);
    if matches!(last, b'p' | b'x' | b'=') {
        assert!(actual.is_none());
    } else {
        assert!(std::ptr::eq(actual.unwrap(), &word[2..]));
    }
}
