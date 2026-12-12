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
        for row in include_str!("../../bald-driver-options/tests/data/extension-ownership.txt")
            .lines()
            .filter(|s| !s.starts_with('#'))
        {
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
        for row in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines().filter(|s| !s.starts_with('#'))
        {
            let (name, _) = row.split_once(' ').unwrap();
            result.extend([format!("-{name}"), format!("--{name}")]);
        }
        for row in include_str!("../../bald-driver-options/src/native.txt").lines().filter(|s| !s.starts_with('#')) {
            result.insert(row.split_once(' ').unwrap().1.to_owned());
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
                let words = [spelling.as_str(), value, "section", "input.o", "next.o", "last.o"];
                let count = Options::new(&words, driver).next().unwrap().1.len();
                HEADS.with_borrow_mut(Vec::clear);
                let parsed = parse_options(
                    &diagnostics,
                    (None, Default::default(), selected),
                    Default::default(),
                    None,
                    None,
                    None,
                    (&words, bald_args_parse_macho::dylib_versions::Target::Options, None),
                );
                let next = HEADS.with_borrow(|heads| {
                    heads.iter().find_map(|head| {
                        words[1..].iter().position(|word| word.as_ptr() as usize == *head).map(|pos| pos + 1)
                    })
                });
                if let Some(at) = next {
                    if at != count + 1 {
                        disagreements.insert(format!(
                            "{driver:?} lld={lld} {spelling} value={value} scanner={count}, parser={}",
                            at - 1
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
