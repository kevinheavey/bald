use bald_args_pe_gnu::{GnuPeTable, ParserDriver};
#[cfg(kani)]
use bald_driver_options::Driver;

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
            ("ld64.lld", "elf", ParserDriver::Macho { pe_emulation: false }),
            ("ld64.lld", default, ParserDriver::Macho { pe_emulation: true }),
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

#[cfg(kani)]
fn parser_mode() -> ParserDriver {
    match kani::any::<u8>() % 8 {
        0 => ParserDriver::Native,
        1 => ParserDriver::Gnu,
        2 => ParserDriver::Ld,
        3 => ParserDriver::GnuPe(match kani::any::<u8>() % 3 {
            0 => GnuPeTable::Unspecified,
            1 => GnuPeTable::I386,
            _ => GnuPeTable::Amd64,
        }),
        4 => ParserDriver::Elf { bfd_semantics: kani::any() },
        5 => ParserDriver::Macho { pe_emulation: kani::any() },
        6 => ParserDriver::Coff { pe_emulation: kani::any() },
        _ => ParserDriver::Mingw,
    }
}

#[cfg(kani)]
#[kani::proof]
fn distinct_native_parser_modes_preserve_their_distinguishing_choices() {
    let view = |mode: ParserDriver| {
        (mode.grammar(), mode.is_pe(), mode.elf_lld_syntax(), mode.lld_semantics(), mode.gnu_pe_i386())
    };
    let first = parser_mode();
    let second = parser_mode();
    assert_eq!(first == second, view(first) == view(second));
    let (grammar, pe, syntax, lld, width) = view(first);
    assert_eq!(syntax, matches!(grammar, Driver::Elf | Driver::Mingw));
    assert_eq!(
        width,
        match first {
            ParserDriver::GnuPe(table) => match table {
                GnuPeTable::I386 => Some(true),
                GnuPeTable::Amd64 => Some(false),
                GnuPeTable::Unspecified => None,
            },
            _ => None,
        }
    );
    match first {
        ParserDriver::Gnu => assert_eq!((grammar, pe, lld), (Driver::Gnu, false, false)),
        ParserDriver::Native => assert_eq!((grammar, pe, lld), (Driver::Native, false, true)),
        ParserDriver::Ld => assert_eq!((grammar, pe, lld), (Driver::Ld, false, true)),
        ParserDriver::Mingw => assert_eq!((grammar, pe, lld), (Driver::Mingw, true, true)),
        ParserDriver::Elf { bfd_semantics } => assert_eq!((grammar, pe, lld), (Driver::Elf, false, !bfd_semantics)),
        ParserDriver::GnuPe(_) => assert_eq!((grammar, pe, lld), (Driver::GnuPe, true, false)),
        ParserDriver::Coff { pe_emulation } => assert_eq!((grammar, pe, lld), (Driver::Coff, pe_emulation, false)),
        ParserDriver::Macho { pe_emulation } => assert_eq!((grammar, pe, lld), (Driver::Macho, pe_emulation, false)),
    }
    kani::cover!(syntax && !lld);
    kani::cover!(pe && !syntax && width.is_none());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn automatic_parser_keeps_the_configured_gnu_option_table() {
    let narrow: bool = kani::any();
    let name = if narrow { "i386pe" } else { "i386pep" };
    let selected = ParserDriver::select(None, &[], false, Some(name));
    assert_eq!(selected, ParserDriver::GnuPe(if narrow { GnuPeTable::I386 } else { GnuPeTable::Amd64 }));
    assert_eq!(selected.gnu_pe_i386(), Some(narrow));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn only_llvm_style_script_search_can_see_later_directories() {
    use bald_args_pe_gnu::ScriptSearch;
    let mode = parser_mode();
    let policy = mode.script_search();
    assert_eq!(policy == ScriptSearch::BeforeParsing, mode.elf_lld_syntax());
    assert_eq!(policy == ScriptSearch::AtExplicitScript, !mode.elf_lld_syntax() && mode.lld_semantics());
    assert_eq!(policy == ScriptSearch::ParsedDirectories, !mode.elf_lld_syntax() && !mode.lld_semantics());
    let cache = std::cell::OnceCell::new();
    let mut reads = 0;
    for _ in 0..2 {
        let _ = policy.for_explicit_script(&cache, || {
            reads += 1;
            Vec::new()
        });
    }
    assert_eq!(reads, u8::from(!mode.elf_lld_syntax() && mode.lld_semantics()));
    kani::cover!(mode == ParserDriver::Native && policy == ScriptSearch::AtExplicitScript);
}
