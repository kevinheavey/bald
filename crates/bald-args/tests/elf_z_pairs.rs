use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::ElfArgs;
use std::ffi::OsStr;

fn pairs() -> impl Iterator<Item = (&'static str, &'static str)> {
    include_str!("data/elf-z-pairs.txt")
        .lines()
        .filter(|row| !row.starts_with('#'))
        .map(|row| row.split_once(' ').unwrap())
}

fn selected(elf: &ElfArgs, positive: &str) -> Option<bool> {
    let z = &elf.linking.z_flags;
    Some(match positive {
        "combreloc" => !z.no_combreloc,
        "copyreloc" => !z.no_copy_reloc,
        "dynamic-undefined-weak" => return z.symbols.dynamic_undefined_weak,
        "keep-text-section-prefix" => elf.layout.control.keep_text_section_prefix,
        "lrodata-after-bss" => elf.layout.control.lrodata_after_bss,
        "now" => elf.layout.now,
        "pac-plt" => {
            let active = z.cet.pac_plt;
            assert_eq!(elf.linking.target_options.iter().any(|target| target.name() == "pac-plt"), active);
            active
        }
        "pack-relative-relocs" => elf.layout.pack_relative_relocs,
        "rel" => return z.dynamic_rela.map(|rela| !rela),
        "relro" => elf.layout.relro,
        "sectionheader" => !elf.layout.no_section_headers,
        "start-stop-gc" => z.symbols.start_stop_gc,
        "text" => return z.notext.map(|notext| !notext),
        _ => panic!("review the backend effect of -z {positive}"),
    })
}

#[test]
fn lld_two_way_z_options_resolve_or_warn_in_argument_order() {
    for (positive, negative) in pairs() {
        let unsupported = positive == "keep-data-section-prefix";
        for mask in 0..8 {
            for joined in [false, true] {
                let mut argv: Vec<String> = Vec::new();
                let mut expected_warnings = Vec::new();
                for index in 0..3 {
                    let word = if mask & (1 << index) != 0 { positive } else { negative };
                    if unsupported {
                        expected_warnings.push(format!("unknown -z value: {word}"));
                    }
                    if joined == (index % 2 == 0) {
                        argv.push(format!("-z{word}"));
                    } else {
                        argv.extend(["-z".to_owned(), word.to_owned()]);
                    }
                }
                // An option-looking output filename cannot override the selected request.
                let operand = format!("-z{}", if mask & 4 == 0 { positive } else { negative });
                argv.extend(["-o".into(), operand.clone(), "one.o".into()]);
                let diag = Diagnostics::default();
                diag.retain_warnings();
                let args = bald_test_support_par::par(|par| {
                    parse_with_diagnostics_and_program(
                        par,
                        &diag,
                        argv.iter().map(String::as_str),
                        Some(OsStr::new("ld.lld")),
                    )
                })
                .unwrap()
                .continue_value()
                .unwrap();
                assert!(args.elf.linking.ld_lld);
                assert_eq!(diag.take_retained_warnings(), expected_warnings, "{argv:?}");
                assert_eq!(args.common.output.to_str(), Some(operand.as_str()));
                if !unsupported {
                    assert_eq!(selected(&args.elf, positive), Some(mask & 4 != 0), "{argv:?}");
                }
            }
        }
    }
}

#[test]
fn paired_keywords_preserve_every_other_request_through_the_public_parser() {
    let supported: Vec<_> = pairs().filter(|&(positive, _)| positive != "keep-data-section-prefix").collect();
    let snapshot = |words: &[&str]| {
        let diag = Diagnostics::default();
        let args = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(par, &diag, words.iter().copied(), Some(OsStr::new("ld.lld")))
        })
        .unwrap()
        .continue_value()
        .unwrap();
        assert!(args.elf.linking.ld_lld);
        assert_eq!(diag.warnings(), 0, "{words:?}");
        supported.iter().map(|&(pos, _)| selected(&args.elf, pos)).collect::<Vec<_>>()
    };
    let defaults = snapshot(&["one.o"]);
    let switches: Vec<_> =
        supported.iter().enumerate().flat_map(|(index, &(yes, no))| [(index, yes, true), (index, no, false)]).collect();
    for &(first, a, enabled_a) in &switches {
        for &(second, b, enabled_b) in &switches {
            let joined = format!("-z{b}");
            let argv = ["-z", a, "one.o", &joined];
            let mut expected = defaults.clone();
            expected[first] = Some(enabled_a);
            expected[second] = Some(enabled_b);
            assert_eq!(snapshot(&argv), expected, "{argv:?}");
        }
    }
}
