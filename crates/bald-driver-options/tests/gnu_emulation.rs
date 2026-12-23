use bald_driver_options::scan;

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
