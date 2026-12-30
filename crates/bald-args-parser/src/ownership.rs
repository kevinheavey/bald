#![cfg(test)]
//! Observe the normal option loop before spelling normalization and retries.
//! A rejected value may stop parsing mid-group. Any word the parser actually
//! dispatches must be a group head, and completed groups must resume exactly.
use super::parse_options;
use bald_args_diagnostics::Diagnostics;
use bald_driver_options::{Driver, scan::Options};
use std::{cell::RefCell, collections::BTreeSet};

thread_local! { static HEADS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) }; }

pub(super) fn dispatched(word: &str) {
    HEADS.with_borrow_mut(|heads| heads.push(word.as_ptr() as usize));
}

fn spellings(driver: Driver) -> BTreeSet<String> {
    let elf = include_str!("../../bald-driver-options/src/elf.txt");
    let macho = include_str!("../../bald-driver-options/src/macho.txt");
    let coff = include_str!("../../bald-driver-options/src/coff.txt");
    let mingw = include_str!("../../bald-driver-options/src/mingw.txt");
    let tables: &[&str] = match driver {
        Driver::Native => &[elf, macho, coff, mingw],
        Driver::Gnu | Driver::Ld => &[elf],
        Driver::GnuPe => &[elf, mingw],
        Driver::Elf => &[elf],
        Driver::Macho => &[macho],
        Driver::Coff => &[coff],
        Driver::Mingw => &[mingw],
    };
    let mut result = BTreeSet::new();
    for table in tables {
        for (kind, name) in table.lines().filter_map(|row| row.split_once(' ').filter(|_| !row.starts_with('#'))) {
            result.insert(name.to_owned());
            if matches!(kind, "2" | "3") {
                result.insert(format!("{name}7"));
            }
        }
    }
    if !driver.llvm() {
        let tables = [
            include_str!("../../bald-driver-options/tests/data/extension-ownership.txt"),
            include_str!("../../bald-driver-options/src/native.txt"),
        ];
        for row in tables.iter().flat_map(|table| table.lines()).filter(|s| !s.starts_with('#')) {
            result.insert(row.split_once(' ').unwrap().1.to_owned());
        }
        for row in
            include_str!("../../bald-args-spelling/src/parsed-options.txt").lines().filter(|s| !s.starts_with('#'))
        {
            let (kind, name) = row.split_once(' ').unwrap();
            result.insert(format!("-{name}"));
            if kind == "long" {
                result.insert(format!("--{name}"));
            }
        }
        if matches!(driver, Driver::GnuPe | Driver::Native) {
            for name in bald_driver_options::scan::pe_long_options() {
                for end in 2..=name.len() {
                    let prefix = &name[..end];
                    result.extend([format!("-{prefix}"), format!("--{prefix}")]);
                }
            }
        }
        for r in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines().filter(|r| !r.starts_with('#')) {
            let (name, _) = r.split_once(' ').unwrap();
            result.extend([format!("-{name}"), format!("--{name}")]);
        }
    }
    result
}

#[test]
fn semantic_dispatch_agrees_with_early_option_boundaries() {
    let mut disagreements = BTreeSet::new();
    let diagnostics = Diagnostics::default();
    diagnostics.silence();
    for (program, pe, driver) in [
        ("ld.bfd", false, Driver::Gnu),
        ("ld", false, Driver::Ld),
        ("ld.bfd", true, Driver::GnuPe),
        ("ld.lld", false, Driver::Elf),
        ("ld64.lld", false, Driver::Macho),
        ("lld-link", false, Driver::Coff),
        ("ld.lld", true, Driver::Mingw),
        ("bald", false, Driver::Native),
    ] {
        let selected = bald_args_pe_gnu::ParserDriver::select(Some(program.as_ref()), &[], pe, None);
        assert_eq!(selected.grammar(), driver, "{program}, PE default {pe}");
        let lld = selected.lld_semantics();
        for spelling in spellings(driver) {
            for value in ["7", "-Lhidden", "--", "full", "old;new", "glob=7", "binary", "arm64"] {
                // `bald-args-plain` leaves a GNU line after -qmagic to the handlers under test,
                // and `bald-args-macho-words` one of ld64 after -t.
                let first = if driver == Driver::Macho { "-t" } else { "-qmagic" };
                let line = [first, spelling.as_str(), value, "section", "input.o", "next.o", "last.o"];
                let words = &line[usize::from(!matches!(driver, Driver::Gnu | Driver::Macho))..];
                let count = Options::new(&line[1..], driver).next().unwrap().1.len();
                HEADS.with_borrow_mut(Vec::clear);
                let parsed = parse_options(
                    (&diagnostics, &mut Vec::new()),
                    (None, Default::default(), selected),
                    Default::default(),
                    None,
                    None,
                    None,
                    (words, bald_args_parse_macho::dylib_versions::Target::Options, None),
                );
                let next = HEADS.with_borrow(|heads| {
                    heads.iter().find_map(|head| line[2..].iter().position(|word| word.as_ptr() as usize == *head))
                });
                if let Some(at) = next {
                    if at != count {
                        disagreements.insert(format!(
                            "{driver:?} lld={lld} {spelling} value={value} scanner={count}, parser={at}"
                        ));
                    }
                } else if matches!(parsed, Ok(std::ops::ControlFlow::Continue(_))) {
                    disagreements.insert(format!("{driver:?} lld={lld} {spelling} never resumed"));
                }
            }
        }
    }
    assert!(disagreements.is_empty(), "{}", disagreements.into_iter().collect::<Vec<_>>().join("\n"));
}

#[cfg(unix)]
#[test]
fn transported_native_options_reach_the_driver_validator() {
    use std::os::unix::ffi::OsStringExt;
    let parse = |driver, bytes: Vec<u8>| {
        let text = bald_native_argv::transport(vec![std::ffi::OsString::from_vec(bytes)]);
        let mut words: Vec<_> = text.iter().map(String::as_str).collect();
        let mut state = bald_args_state::ParseState::default();
        state.input.native_argv = bald_native_argv::Parse::prepare(&mut words);
        let result = bald_args_parse_b::native::option(driver, words[0], &mut state);
        state.input.native_argv.finish().unwrap();
        result.map(|()| state.input.lib_dirs)
    };
    for n in [1, 2, 6, 7, 10, 64, 4096] {
        // Native validation accepts every spelling, but only after an ASCII name.
        let mut prefix = vec![b'-'; n];
        prefix.push(255);
        let error = parse(Driver::Native, prefix).unwrap_err();
        assert!(error.to_string().starts_with("unknown argument:"));
        let mut value = vec![b'-'; n];
        value.extend_from_slice(b"flag=\xff");
        let error = parse(Driver::Native, value).unwrap_err();
        assert!(error.to_string().contains("non-UTF-8 values are not supported"));
    }
    let known = parse(Driver::Elf, b"--section-ordering-file=\xff".to_vec()).unwrap_err();
    assert!(known.to_string().contains("non-UTF-8 values are not supported"));
    let unknown = parse(Driver::Elf, b"--no-such-option=\xff".to_vec()).unwrap_err();
    assert!(unknown.to_string().starts_with("unknown argument:"));
    let dirs = parse(Driver::Elf, b"-Llibrary-\xff".to_vec()).unwrap();
    assert_eq!(dirs[0].as_os_str().as_encoded_bytes(), b"library-\xff");
}

#[test]
fn driver_validation_leaves_coff_words_to_the_shared_handler() {
    use bald_args_last_wins::Grammar::{Coff, ElfLld, MingwLld};
    use bald_args_pe_gnu::ParserDriver as DriverMode;
    for (selected, long) in [
        (DriverMode::Coff { pe_emulation: false }, Some(Coff)),
        (DriverMode::Mingw, Some(MingwLld)),
        (DriverMode::Elf { bfd_semantics: false }, Some(ElfLld)),
        (DriverMode::Elf { bfd_semantics: true }, None),
        (DriverMode::Macho { pe_emulation: true, lld: true }, None),
        (DriverMode::Gnu, None),
        (DriverMode::Native, Some(ElfLld)),
    ] {
        let grammar = super::last_wins_grammar(selected);
        assert_eq!(grammar("--rsp-quoting=windows"), long);
        assert_eq!(grammar("/subsystem:console"), None);
        assert_eq!(grammar("-threads:2"), long.filter(|g| *g != Coff));
    }
}
