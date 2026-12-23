use bald_args_pe_gnu::{GnuPeTable, ParserDriver, ScriptSearch};

#[test]
fn executable_identity_and_configured_width_select_the_parser_personality() {
    for (default, width) in [("i386pe", GnuPeTable::I386), ("i386pep", GnuPeTable::Amd64)] {
        for (name, config, expected) in [
            ("ld.bfd", default, ParserDriver::GnuPe(width)),
            ("x86_64-w64-mingw32-ld", default, ParserDriver::GnuPe(width)),
            ("bald", "arm64pe", ParserDriver::GnuPe(GnuPeTable::Unspecified)),
            ("ld.lld", default, ParserDriver::Mingw),
            ("ld.lld", "elf", ParserDriver::Elf { bfd_semantics: false }),
            ("ld.lld-ld.bfd", "elf", ParserDriver::Elf { bfd_semantics: true }),
            ("ld64.lld", "elf", ParserDriver::Macho { pe_emulation: false, lld: true }),
            ("ld64.lld", default, ParserDriver::Macho { pe_emulation: true, lld: true }),
            ("lld-link", "elf", ParserDriver::Coff { pe_emulation: false }),
            ("lld-link", default, ParserDriver::Coff { pe_emulation: true }),
            ("customld.bfd", "elf", ParserDriver::Ld),
            ("x86_64-linux-gnu-ld.bfd", "elf", ParserDriver::Gnu),
            ("ld.gold", "elf", ParserDriver::Ld),
            ("ld.bfd", "elf", ParserDriver::Gnu),
            ("bald", "elf", ParserDriver::Native),
        ] {
            assert_eq!(
                ParserDriver::select(Some(name.as_ref()), &[], false, Some(config)),
                expected,
                "{name} {config}"
            );
        }
    }
}

#[test]
fn automatic_parser_keeps_the_configured_gnu_option_table() {
    for (name, table) in [("i386pe", GnuPeTable::I386), ("i386pep", GnuPeTable::Amd64)] {
        assert_eq!(ParserDriver::select(None, &[], false, Some(name)), ParserDriver::GnuPe(table));
    }
}

/// Later directories are collected for the first explicit script, and only once.
#[test]
fn only_an_explicit_script_collects_the_later_directories() {
    for (policy, expected) in
        [(ScriptSearch::BeforeParsing, 0), (ScriptSearch::AtExplicitScript, 1), (ScriptSearch::ParsedDirectories, 0)]
    {
        let cache = std::cell::OnceCell::new();
        let mut reads = 0;
        for _ in 0..2 {
            let found = policy.for_explicit_script(&cache, || {
                reads += 1;
                vec!["later".into()]
            });
            assert_eq!(found.len(), expected);
        }
        assert_eq!(reads, expected);
    }
}
