use bald_driver_options::{Driver, scan::lld_library_paths};

#[test]
fn search_directories_follow_driver_operand_boundaries() {
    let words = [
        "-T",
        "-Lscript",
        "--library-path=a",
        "-o",
        "--library-path=output",
        "-Lb",
        "--library",
        "-Llib",
        "-library-path",
        "c",
        "-Map",
        "-Lmap",
        "-L",
        "-Lliteral",
        "-L",
        "d",
    ];
    assert_eq!(lld_library_paths(&words, Driver::Elf).collect::<Vec<_>>(), ["a", "b", "c", "-Lliteral", "d"]);
    let mingw = ["-o", "-Loutput", "-L", "-Lliteral", "-Map", "-Lmap", "-Lreal"];
    assert_eq!(lld_library_paths(&mingw, Driver::Mingw).collect::<Vec<_>>(), ["-Lliteral", "real"]);
    let extension = ["--section-ordering-file", "-Lorder", "-Lreal"];
    assert_eq!(lld_library_paths(&extension, Driver::Elf).collect::<Vec<_>>(), ["real"]);
}

// The checked-in LLD schema is the reference for which tokens own a value.
// Append a lookalike and a real directory to every spelling independently.
#[test]
fn elf_search_path_scan_matches_the_whole_driver_schema() {
    for row in include_str!("../src/elf.txt").lines().filter(|line| !line.starts_with('#')) {
        let (kind, name) = row.split_once(' ').unwrap();
        let spellings = match kind {
            "0" | "1" => vec![(name.to_string(), kind == "1")],
            "2" => vec![(format!("{name}attached"), false)],
            "3" => vec![(name.to_string(), true), (format!("{name}attached"), false)],
            _ => panic!("unclassified ELF option {row}"),
        };
        for (spelling, takes_value) in spellings {
            let words = [spelling.as_str(), "-Ldecoy", "-Lreal"];
            let mut expected = Vec::new();
            if matches!(spelling.as_str(), "-L" | "--library-path" | "-library-path") {
                expected.push("-Ldecoy");
            } else {
                if matches!(spelling.as_str(), "-Lattached" | "--library-path=attached" | "-library-path=attached") {
                    expected.push("attached");
                }
                if !takes_value {
                    expected.push("decoy");
                }
            }
            expected.push("real");
            assert_eq!(lld_library_paths(&words, Driver::Elf).collect::<Vec<_>>(), expected, "{row}: {spelling}");
        }
    }
}

#[test]
fn path_lookahead_respects_consumed_terminators_and_chained_operands() {
    let words = ["-o", "-Map", "-Lfirst", "-o", "--", "-Lsecond", "--", "-Lignored"];
    assert_eq!(lld_library_paths(&words, Driver::Elf).collect::<Vec<_>>(), ["first", "second"]);
    let words = ["-sectcreate", "section", "-Ldecoy", "--", "-Lreal"];
    assert_eq!(lld_library_paths(&words, Driver::Macho).collect::<Vec<_>>(), ["real"]);
}

#[test]
fn sparse_lookahead_agrees_with_full_option_scan() {
    use bald_driver_options::scan::Options;
    let tokens = ["input", "-o", "-L", "-Ldir", "--library-path=dir", "--", "-sectcreate"];
    for driver in [Driver::Elf, Driver::Mingw, Driver::Macho, Driver::Native] {
        for mut combination in 0..tokens.len().pow(5) {
            let words = std::array::from_fn::<_, 5, _>(|_| {
                let word = tokens[combination % tokens.len()];
                combination /= tokens.len();
                word
            });
            let expected = Options::new(&words, driver).filter_map(|(arg, values)| match arg {
                "-L" => values.first().copied(),
                "-Ldir" | "--library-path=dir" => Some("dir"),
                _ => None,
            });
            assert!(lld_library_paths(&words, driver).eq(expected), "{driver:?}: {words:?}");
        }
    }
}

#[cfg(kani)]
fn first_is_directory(option: &str) -> bool {
    lld_library_paths(&[option, "-Lghost"], Driver::Elf).next().is_some()
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn lld_search_path_operand_role() {
    let search: bool = kani::any();
    let found = if search { first_is_directory("-L") } else { first_is_directory("-o") };
    assert_eq!(found, search);
}

#[test]
fn pe_library_heads_protect_only_their_own_operand() {
    use bald_driver_options::scan::Options;

    for driver in [Driver::GnuPe, Driver::Mingw] {
        for head in ["-l", "-lfoo", "-large-address-aware", "-leading-underscore", "-lto-library=provider"] {
            for marker in ["-m", "--"] {
                let words = [head, marker, "i386pep", "tail.o"];
                let mut options = Options::new(&words, driver);
                if head == "-l" {
                    assert_eq!(options.next(), Some((head, &words[1..2])), "{driver:?}");
                    assert_eq!(options.next(), Some(("i386pep", &words[3..3])));
                } else {
                    assert_eq!(options.next(), Some((head, &words[1..1])), "{driver:?}");
                    if marker == "--" {
                        assert_eq!(options.next(), None);
                        continue;
                    }
                    assert_eq!(options.next(), Some(("-m", &words[2..3])));
                }
                assert_eq!(options.next(), Some(("tail.o", &words[4..4])));
                assert_eq!(options.next(), None);
            }
        }
    }
}
