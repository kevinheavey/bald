use super::{Baseline, Members};
use bald_validate_elf::{Elf, Section, Segment};
use bald_validate_invocation::inventory_with;
use bald_validate_reserve::tables;

// Only the section metadata consumed by tables::retain is needed here.
// A distinct RELA address and protected pointer identify each generation.
fn section(name: &'static [u8], offset: u64, size: u64) -> Section<'static> {
    Section { name, kind: 1, flags: 2, addr: offset, offset, size, align: 8, entsize: 0, link: 0, info: 0, data: &[] }
}

fn rela(n: u8) -> Section<'static> {
    section(b".rela.dyn", 64 + u64::from(n) * 24, 24)
}

fn pointer(value: &[u8; 1]) -> Section<'_> {
    Section { data: value, ..section(b".data.rel.ro", 272, 1) }
}

fn tables(n: u8) -> tables::Initial {
    let value = [n];
    let image = Elf {
        kind: 3,
        entry: 0,
        phoff: 0,
        symbols: vec![],
        relas: vec![],
        sections: vec![
            section(b".gnu.hash", 0, 8),
            section(b".dynsym", 8, 24),
            section(b".dynstr", 32, 8),
            section(b".gnu.version", 40, 8),
            section(b".gnu.version_r", 48, 16),
            rela(n),
            section(b".text", 224, 8),
            section(b".tdata", 256, 8),
            section(b".init_array", 264, 8),
            pointer(&value),
            section(b".got", 280, 16384),
        ],
        segments: vec![Segment { kind: 1, flags: 6, offset: 256, vaddr: 256, filesz: 16408, memsz: 16408, align: 8 }],
    };
    tables::retain(&image, &[0; 264]).unwrap().unwrap()
}

// Use the actual commit path, with distinct generation stamps on each
// independently staged field and on a full replacement baseline.
fn baseline(n: u8) -> Baseline {
    Baseline {
        crt_frame: None,
        copies: [(n.into(), ((0, 0), Box::from([n])))].into(),
        text: Some((n.into(), 8)),
        strings: Box::from([n]),
        tables: Some(tables(n)),
        gc_sections: false,
        soname: None,
        script: None,
        dead: Default::default(),
        members: Members::record(&[], &[]).unwrap(),
        owners: Vec::new(),
        pool: Some((0, Box::from([n]))),
        exceptions: None,
    }
}

fn invocation() -> bald_validate_invocation::Invocation {
    let args = ["ld.bfd", "-o", "out", "entry.o"].map(Into::into);
    inventory_with(&std::env::current_dir().unwrap(), &args, |_| Ok(b"\x7fELF".to_vec())).unwrap()
}

#[test]
fn rejected_partial_updates_and_resets_do_not_advance_the_last_good_generation() {
    let invocation = invocation();
    // Fail before staging or after each field in publication order. Also
    // reject a staged reset, or accept either a full patch or a reset.
    for mut schedule in 0..9_u32.pow(5) {
        let mut history = baseline(0);
        let mut clean = baseline(0);
        let (mut last, mut reset) = (0, 0);
        for n in 1_u8..=5 {
            let action = schedule % 9;
            schedule /= 9;
            let stage = |step: super::Step<'_>| {
                if action == 6 || action == 8 {
                    *step.reset = Some(baseline(n));
                } else {
                    if action >= 1 {
                        let mut new = tables(n);
                        step.next.tls = new.tls.take();
                        if action >= 2 {
                            step.next.tables = Some(new);
                        }
                    }
                    if action >= 3 {
                        step.next.strings = Box::from([n]);
                    }
                    if action >= 4 {
                        step.next.text = Some((n.into(), 8));
                    }
                    if action >= 5 {
                        step.next.copies.insert(n.into(), ((0, 0), Box::from([n])));
                    }
                }
                if action < 7 { Err(action) } else { Ok(n) }
            };
            let result = history.advance(&invocation, stage);
            if action >= 7 {
                assert_eq!(result, Ok(n));
                assert_eq!(clean.advance(&invocation, stage), Ok(n));
                last = n;
                if action == 8 {
                    reset = n;
                }
            } else {
                assert_eq!(result, Err(action));
            }
            // A second history never sees the failed attempts. Observe
            // opaque reservations via the checks a subsequent edit uses.
            for state in [&history, &clean] {
                let current = state.tables.as_ref().unwrap();
                current.remaining(&rela(last), true).unwrap();
                assert!(current.tls.as_ref().unwrap().retired_pointers(&pointer(&[last])));
            }
            assert_eq!(history.text, clean.text);
            assert_eq!(history.strings, clean.strings);
            assert_eq!(history.copies, clean.copies);
            assert_eq!(history.pool, clean.pool);
            assert_eq!(history.text, Some((last.into(), 8)));
            assert_eq!(&*history.strings, &[last]);
            assert_eq!(history.copies.len(), 1);
            assert_eq!(&*history.copies[&u64::from(last)].1, &[last]);
            assert_eq!(&*history.pool.as_ref().unwrap().1, &[reset]);
        }
    }
}

// A PIE can retire a TLS template while retaining the original dynamic
// table reservations. A missing candidate clears TLS only on success.
#[test]
fn tls_only_edits_preserve_the_original_table_bounds() {
    let invocation = invocation();
    let mut history = baseline(0);
    for (change, accept, expected) in [(Some(1), true, Some(1)), (None, false, Some(1)), (None, true, None)] {
        let result = history.advance(&invocation, |step| {
            step.next.tls = change.and_then(|n| tables(n).tls);
            accept.then_some(()).ok_or(())
        });
        assert_eq!(result.is_ok(), accept);
        let current = history.tables.as_ref().unwrap();
        current.remaining(&rela(0), true).unwrap();
        match expected {
            Some(n) => assert!(current.tls.as_ref().unwrap().retired_pointers(&pointer(&[n]))),
            None => assert!(current.tls.is_none()),
        }
    }
}
