//! Parse section selectors, then exercise both the indexed claim path and
//! per-pattern matching. The same file spelling can denote an object or
//! an archive member. Compare short-prefix fast paths with single matches.
use bald_input_origin::Origin;
use bald_script_claim::Claim;
use bald_script_pattern_order as order;
use bald_script_sections::Place;

fn sample(selector: &[u8], lld: bool) -> bool {
    let mut text = b"SECTIONS { .first : { ".to_vec();
    text.extend_from_slice(selector);
    text.extend_from_slice(b" } /DISCARD/ : { *(.drop*) } .second : { *(.text*) } }");
    let script = match bald_script::parse_linking_bytes_for(&text, None, false, lld) {
        Ok(s) => s,
        Err(error) => {
            println!("reject {:?}", error.to_string());
            return false;
        }
    };
    let sections = script.sections.unwrap();
    let specs = order::specs(&sections);
    let names: &[&[u8]] = &[
        b"",
        b".",
        b".text",
        b".text.a",
        b".text.abc",
        b".text.\xff",
        b".t\0",
        b".text.7",
        b".text.*",
        b".drop",
        b".drop.long",
        b".data",
        b".aaaaaaaa",
        b".abcdefgh",
        b".abcdefghij",
    ];
    let base = Origin::default();
    let files = [
        base.source("foo.o"),
        base.source("bar.o"),
        base.source("lib.a(foo.o)"),
        base.with_archive_name_len(5).source("lib.a(foo.o)"),
    ];
    let mut decisions = Vec::new();
    for file in files {
        for &name in names {
            for flags in [0, 3] {
                let selected = sections.place(file, name, flags);
                assert!(selected == sections.place(file, name, flags));
                decisions.push(match selected {
                    None => 0,
                    Some(Place::Discard) => 1,
                    Some(Place::Into { name, rank, sort: _, keep }) => {
                        assert!(name == b".first" || name == b".second");
                        2 + rank.index() + 32 * usize::from(keep) + 64 * usize::from(name == b".second")
                    }
                });
            }
        }
    }
    let mut patterns = Vec::new();
    for spec in specs.into_iter().flatten() {
        let Some(first) = spec.sections().first() else { continue };
        for &name in names {
            assert_eq!(order::first_matches_all(spec, [name].into_iter()), first.matches(name));
        }
        assert_eq!(order::first_matches_all(spec, names.iter().copied()), names.iter().all(|n| first.matches(n)));
        for file in files {
            for &name in names {
                let index = order::index(spec, file, name);
                let kind = order::kind(spec, file, name);
                let gnu = order::gnu_kind(spec, file, name);
                let mut bits = usize::from(spec.matches(file, name, 0));
                bits |= usize::from(order::mixed(spec)) << 1;
                bits |= usize::from(kind != spec.sort) << 2;
                bits |= usize::from(gnu != kind) << 3;
                patterns.push(bits + 16 * index.map_or(0, |i| i + 1));
            }
        }
    }
    println!("claim {decisions:?} {patterns:?}");
    true
}

fn main() {
    let selectors: &[&[u8]] = &[
        b"*(*)",
        b"*(.text)",
        b"*(.text.*)",
        b"*(.abcdefg*)",
        b"*(.abcdefgh*)",
        b"*(.text.?)",
        b"*(.text.[a-z])",
        b"*(.text.[!0-9])",
        b"*(.text.\\*)",
        b"*(\".text.*\")",
        b"*(.text.\xff)",
        b"foo.o(.text*)",
        b"lib.a:foo.o(.text*)",
        b"KEEP(*(.text.*))",
        b"*(EXCLUDE_FILE(foo.o) .text* .data)",
        b"EXCLUDE_FILE(*.o) *(.text*)",
        b"*(.text* SORT_BY_NAME(.text.a*))",
        b"*(SORT_BY_ALIGNMENT(SORT_BY_NAME(.text.*)))",
        b"INPUT_SECTION_FLAGS(SHF_WRITE) *(.text*)",
        b"*(.text.[)",
        b"*(.text.[z-a])",
        b"*(.text.\\)",
        b"*(\".text)",
        b"*(SORT_BY_NAME())",
    ];
    for lld in [false, true] {
        let mut ok = 0;
        for &selector in selectors {
            ok += usize::from(sample(selector, lld));
        }
        for byte in 0..=255 {
            let mut pattern = b"*(.text.".to_vec();
            pattern.push(byte);
            pattern.push(b')');
            ok += usize::from(sample(&pattern, lld));
        }
        assert_eq!(ok, if lld { 142 } else { 141 });
    }
}
