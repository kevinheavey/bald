//! Model the inactive bytes between independently placed merge pools.
//! Every predecessor vector is reachable from a baseline with all bytes live.
//! Exhausting the one-step relation over this closed domain covers repeated
//! retirement, reuse and clear, including attempts to restore stale data.
use bald_validate_elf::{Elf, Section, Symbol};
use bald_validate_placement::{Error, locate_with_history};

fn image(data: &[u8], addr: u64, offset: u64) -> Elf<'_> {
    let rodata = Section {
        name: b".rodata",
        kind: 1,
        flags: 2,
        addr,
        offset,
        size: data.len() as u64,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    };
    Elf { kind: 2, entry: 0, phoff: 0, sections: vec![rodata], segments: vec![], symbols: vec![], relas: vec![] }
}

fn bytes(code: u8) -> [u8; 3] {
    [code % 3, code / 3 % 3, code / 9]
}

// Give each inactive byte a choice of origin. Adjacent inactive bytes
// must share the same origin even where a zero could come from either.
fn reachable(prior: &[u8], next: [u8; 3], live: u8) -> bool {
    (0..8u8).any(|copy| {
        let clear = !(copy | live) & 7;
        copy & live == 0
            && ((clear << 1 | clear >> 1) & copy) == 0
            && next.iter().enumerate().all(|(i, b)| {
                let bit = 1 << i;
                live & bit != 0 || if copy & bit != 0 { prior.get(i) == Some(b) } else { *b == 0 }
            })
    })
}

#[test]
fn three_byte_retirement_and_reuse() {
    for live in 0..8 {
        let mut pools: Vec<_> = (0..3).filter(|i| live & (1 << i) != 0).map(|i| (0, i, i + 1)).collect();
        pools.reverse();
        for next in (0..27).map(bytes) {
            let current = image(&next, 4096, 256);
            let check = |prior: Option<&Elf<'_>>| locate_with_history(&[], &current, [], &pools, prior);
            let clean = reachable(&[], next, live);
            if clean {
                check(None).unwrap();
            } else {
                assert!(matches!(check(None), Err(Error::Unsupported(_))));
            }
            for len in 0..=3 {
                for prior in (0..3u8.pow(len)).map(bytes) {
                    let old = &prior[..len as usize];
                    let result = check(Some(&image(old, 4096, 256)));
                    if reachable(old, next, live) {
                        result.unwrap();
                    } else {
                        assert!(matches!(result, Err(Error::Contradiction(_))), "{old:?} {next:?} {live}: {result:?}");
                    }
                    for moved in [image(old, 8192, 256), image(old, 4096, 512)] {
                        let result = check(Some(&moved));
                        if clean {
                            result.unwrap();
                        } else {
                            assert!(matches!(result, Err(Error::Contradiction(_))));
                        }
                    }
                }
            }
            for &pool in &pools {
                let mut duplicate = pools.clone();
                duplicate.push(pool);
                let result = locate_with_history(&[], &current, [], &duplicate, Some(&current));
                assert!(matches!(result, Err(Error::Contradiction(_))));
            }
        }
    }
}

// NOBITS ranges have owners even though there is no file slice whose
// bounds could catch an overlap. Check every pair of nonempty extents.
#[test]
fn uninitialized_owners_cannot_share_a_byte() {
    let intervals = || (0..3).flat_map(|start| (start + 1..=3).map(move |end| start..end));
    for a in intervals() {
        for b in intervals() {
            let mut out = image(&[], 0, 0);
            let bss = Section { name: b".bss", kind: 8, flags: 3, size: 3, ..out.sections[0] };
            out.sections[0].flags = 0;
            out.sections.push(Section { addr: 4096, ..bss });
            let mut obj = image(&[], 0, 0);
            obj.kind = 1;
            for (name, slot) in [(b"a", &a), (b"b", &b)] {
                let size = slot.end - slot.start;
                let symbol = Symbol { name, bind: 1, kind: 1, vis: 0, section: obj.sections.len(), size, value: 0 };
                obj.sections.push(Section { size, ..bss });
                obj.symbols.push(symbol);
                out.symbols.push(Symbol { section: 1, value: 4096 + slot.start, ..symbol });
            }
            let live = [1, 2].map(|section| ((0, section), b".bss".as_slice()));
            let result = locate_with_history(&[obj], &out, live, &[], None);
            if (0..3).any(|i| a.contains(&i) && b.contains(&i)) {
                assert!(matches!(result, Err(Error::Contradiction(_))), "{a:?} {b:?}: {result:?}");
            } else {
                assert_eq!(result.unwrap().len(), 2);
            }
        }
    }
}
