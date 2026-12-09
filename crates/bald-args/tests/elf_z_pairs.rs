use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::ElfArgs;
use std::ffi::OsStr;

fn selected(elf: &ElfArgs, positive: &str) -> bool {
    let z = &elf.linking.z_flags;
    match positive {
        "combreloc" => !z.no_combreloc,
        "copyreloc" => !z.no_copy_reloc,
        "dynamic-undefined-weak" => z.symbols.dynamic_undefined_weak.unwrap(),
        "keep-text-section-prefix" => elf.layout.control.keep_text_section_prefix,
        "lrodata-after-bss" => elf.layout.control.lrodata_after_bss,
        "now" => elf.layout.now,
        "pac-plt" => {
            let active = z.cet.pac_plt;
            assert_eq!(elf.linking.target_options.iter().any(|target| target.name() == "pac-plt"), active);
            active
        }
        "pack-relative-relocs" => elf.layout.pack_relative_relocs,
        "rel" => !z.dynamic_rela.unwrap(),
        "relro" => elf.layout.relro,
        "sectionheader" => !elf.layout.no_section_headers,
        "start-stop-gc" => z.symbols.start_stop_gc,
        "text" => !z.notext.unwrap(),
        _ => panic!("review the backend effect of -z {positive}"),
    }
}

#[test]
fn lld_two_way_z_options_resolve_or_warn_in_argument_order() {
    for row in include_str!("data/elf-z-pairs.txt").lines().filter(|line| !line.starts_with('#')) {
        let (positive, negative) = row.split_once(' ').unwrap();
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
                let args = parse_with_diagnostics_and_program(
                    &diag,
                    argv.iter().map(String::as_str),
                    Some(OsStr::new("ld.lld")),
                )
                .unwrap()
                .continue_value()
                .unwrap();
                assert!(args.elf.linking.ld_lld);
                assert_eq!(diag.take_retained_warnings(), expected_warnings, "{argv:?}");
                assert_eq!(args.common.output.to_str(), Some(operand.as_str()));
                if !unsupported {
                    assert_eq!(selected(&args.elf, positive), mask & 4 != 0, "{argv:?}");
                }
            }
        }
    }
}
