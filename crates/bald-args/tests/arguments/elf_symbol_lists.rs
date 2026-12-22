use std::ops::ControlFlow;

#[test]
fn elf_lists_keep_personality_grammar_and_hash_edits() {
    let directory = std::env::temp_dir().join(format!("bald-elf-lists-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("list");
    let original = b"\x0b#hash\x0b\nfoo bar\t\xff\n\xc2\xa0name\xc2\xa0\ninside\x0bvt\n";
    for program in ["ld.bfd", "ld.lld"] {
        for flag in ["--retain-symbols-file", "--symbol-ordering-file", "--section-ordering-file"] {
            for joined in [false, true] {
                std::fs::write(&path, original).unwrap();
                let option = format!("{flag}={}", path.display());
                let parse = || {
                    let arguments =
                        if joined { vec![option.as_str(), "a.o"] } else { vec![flag, path.to_str().unwrap(), "a.o"] };
                    let ControlFlow::Continue(args) = crate::support::driver(program, arguments).unwrap() else {
                        panic!("expected link arguments")
                    };
                    args
                };
                let first = parse();
                let names: Vec<Vec<u8>> = match flag {
                    "--retain-symbols-file" => first.elf.linking.retain_symbols.clone().unwrap(),
                    "--symbol-ordering-file" => first.elf.layout.symbol_order.iter().map(<[u8]>::to_vec).collect(),
                    _ => first.elf.layout.section_ordering.clone(),
                };
                let expected: Vec<Vec<u8>> = if program == "ld.bfd" && flag == "--retain-symbols-file" {
                    [b"#hash".as_slice(), b"foo", b"bar", b"\xff", b"\xc2\xa0name\xc2\xa0", b"inside", b"vt"]
                        .into_iter()
                        .map(<[u8]>::to_vec)
                        .collect()
                } else {
                    [b"foo bar\t\xff".as_slice(), b"\xc2\xa0name\xc2\xa0", b"inside\x0bvt"]
                        .into_iter()
                        .map(<[u8]>::to_vec)
                        .collect()
                };
                assert_eq!(names, expected, "{program} {flag} joined={joined}");
                assert!(first.common.aux_files.contains(&path));
                std::fs::write(&path, b"\x0bchanged\x0b\n").unwrap();
                let edited = parse();
                assert_ne!(first.elf.dynamic.aux_hash, edited.elf.dynamic.aux_hash);
                let names: Vec<Vec<u8>> = match flag {
                    "--retain-symbols-file" => edited.elf.linking.retain_symbols.clone().unwrap(),
                    "--symbol-ordering-file" => edited.elf.layout.symbol_order.iter().map(<[u8]>::to_vec).collect(),
                    _ => edited.elf.layout.section_ordering.clone(),
                };
                assert_eq!(names, [b"changed".to_vec()]);
            }
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}
