//! Exercise the placement proof without a linker or a reader. Positions
//! and named anchors are the evidence under test. The complete validator
//! also checks mappings, contributions, bindings and relocation fields.
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, Section, Symbol};
use bald_validate_placement::{Error, Location, locate, locate_with_history};

fn section<'a>(name: &'a [u8], addr: u64, data: &'a [u8]) -> Section<'a> {
    let flags = match name {
        b".text" | b".bald.text" => 6,
        b".rodata" | b".bald.rodata" | b".gcc_except_table" => 2,
        _ => 3,
    };
    Section {
        name,
        kind: 1,
        flags,
        addr,
        size: data.len() as u64,
        data,
        align: 1,
        entsize: 0,
        offset: 0,
        info: 0,
        link: 0,
    }
}

fn local(name: &[u8], section: usize, value: u64) -> Symbol<'_> {
    Symbol { name, bind: 0, kind: 0, vis: 0, section, value, size: 0 }
}

fn elf<'a>(kind: u16, sections: &[Section<'a>], symbols: &[Symbol<'a>]) -> Elf<'a> {
    // Match ELF section numbering. Placement never relies on symbol order.
    let mut all = vec![Section { flags: 0, kind: 0, ..section(b"", 0, &[]) }];
    all.extend(sections);
    Elf { kind, entry: 0, phoff: 0, sections: all, segments: vec![], relas: vec![], symbols: symbols.to_vec() }
}

#[test]
fn local_aliases_place_both_bodies_even_after_weak_preemption() {
    let body = section(b".text", 0, &[1, 2, 3, 4]);
    let target = Symbol { bind: 1, kind: 2, size: 4, ..local(b"target", 1, 0) };
    let inputs = [
        elf(1, &[body], &[local(b"left", 1, 1), Symbol { bind: 2, ..target }]),
        elf(1, &[body], &[local(b"right", 1, 2), target]),
    ];
    let live = [((0, 1), b".text".as_slice()), ((1, 1), b".text")];
    let outputs =
        [section(b".text", 0x1000, &[0xcc; 8]), section(b".bald.text", 0x2000, &[0xcc, 1, 2, 3, 4, 1, 2, 3, 4, 0xcc])];
    for (a, b) in [(0x2001, 0x2005), (0x2005, 0x2001)] {
        let mut out = elf(
            2,
            &outputs,
            &[local(b"right", 2, b + 2), local(b"left", 2, a + 1), Symbol { section: 2, value: b, ..target }],
        );
        let result = locate(&inputs, &out, live, &[]).unwrap();
        assert_eq!(result[&(0, 1)], Location { output: 2, address: a });
        assert_eq!(result[&(1, 1)], Location { output: 2, address: b });
        out.symbols[1].value = b + 1;
        assert!(matches!(locate(&inputs, &out, live, &[]), Err(Error::Contradiction(_))));
        out.symbols.remove(1);
        assert!(matches!(locate(&inputs, &out, live, &[]), Err(Error::Contradiction(_))));
    }
    // A GC link with only the second definition live can use its global name.
    let mut inputs = inputs;
    inputs[1].symbols.remove(0);
    inputs[0].symbols.remove(0);
    let out = elf(2, &[body], &[target]);
    assert!(locate(&inputs, &out, [live[1]], &[]).is_ok());
    assert!(matches!(locate(&inputs, &out, live, &[]), Err(Error::Unsupported(_))));
}

#[test]
fn accept_only_consistent_evidence_for_one_contribution() {
    let input = section(b".data", 0, &[1, 2, 3, 4]);
    let inputs = [elf(1, &[input], &[local(b"a", 1, 1), local(b"b", 1, 3)])];
    let live = [((0, 1), b".data".as_slice())];
    let outputs = [section(b".bald.data", 0x1000, input.data)];
    let a = local(b"a", 1, 0x1001);
    let b = local(b"b", 1, 0x1003);
    let check = |symbols: &[Symbol<'_>]| locate(&inputs, &elf(2, &outputs, symbols), live, &[]);
    assert!(check(&[a, b]).is_ok());
    for bad in [
        local(b"a", 1, 0),
        local(b"a", 1, 0x1002),
        local(b"a", 2, 0x1001),
        Symbol { size: 1, ..a },
        Symbol { bind: 1, ..a },
    ] {
        assert!(matches!(check(&[bad, b]), Err(Error::Contradiction(_))));
    }
    assert!(matches!(check(&[a, b, b]), Err(Error::Contradiction(_))));
}

#[test]
fn writable_data_and_bss_must_have_disjoint_aligned_ranges_in_the_right_family() {
    for name in [b".data".as_slice(), b".bss"] {
        let bss = name == b".bss";
        let input = Section {
            align: 4,
            size: 4,
            kind: if bss { 8 } else { 1 },
            ..section(name, 0, if bss { &[] } else { &[0; 4] })
        };
        let inputs = [elf(1, &[input, input], &[local(b"a", 1, 0), local(b"b", 2, 0)])];
        let live = [((0, 1), name), ((0, 2), name)];
        let output = Section { addr: 0x1000, size: 12, data: if bss { &[] } else { &[0; 12] }, ..input };
        let check = |s: Section<'_>, addr| {
            locate(&inputs, &elf(2, &[s], &[local(b"a", 1, 0x1000), local(b"b", 1, addr)]), live, &[])
        };
        assert!(check(output, 0x1008).is_ok());
        for addr in [0x1000, 0x1005, 0xffc, 0x100c, u64::MAX] {
            assert!(matches!(check(output, addr), Err(Error::Contradiction(_))));
        }
        assert!(matches!(check(Section { name: b".data.rel.ro", ..output }, 0x1008), Err(Error::Contradiction(_))));
        if !bss {
            let changed = Section { data: &[0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0], ..output };
            assert!(matches!(check(changed, 0x1008), Err(Error::Unsupported(_))));
        }
    }
}

#[test]
fn retained_data_requires_an_exact_checked_predecessor_and_cannot_replace_live_evidence() {
    let original = section(b".rodata", 0x1000, &[1, 2, 3, 4]);
    let inputs = [elf(1, &[section(b".rodata", 0, original.data)], &[local(b"table", 1, 1)])];
    let live = [((0, 1), b".rodata".as_slice())];
    let original_image = elf(2, &[original], &[local(b"table", 1, 0x1001)]);
    assert!(locate(&inputs, &original_image, live, &[]).is_ok());
    let retired = elf(2, &[original], &[]);
    assert!(matches!(locate(&[], &retired, [], &[]), Err(Error::Unsupported(_))));
    assert!(locate_with_history(&[], &retired, [], &[], Some(&original_image)).is_ok());
    let moved = section(b".bald.rodata", 0x3000, original.data);
    let restored = elf(2, &[original, moved], &[local(b"table", 2, 0x3001)]);
    let check = |previous: &Elf<'_>| locate_with_history(&inputs, &restored, live, &[], Some(previous));
    assert_eq!(check(&retired).unwrap()[&(0, 1)], Location { output: 2, address: 0x3000 });
    for wrong in [
        Section { data: &[1, 2, 3, 5], ..original },
        Section { addr: 0x2000, ..original },
        Section { offset: 8, ..original },
        Section { name: b".data", ..original },
    ] {
        assert!(matches!(check(&elf(2, &[wrong], &[])), Err(Error::Contradiction(_))));
    }
    assert!(matches!(
        locate_with_history(&inputs, &retired, live, &[], Some(&original_image)),
        Err(Error::Contradiction(_))
    ));
}

#[test]
fn merged_data_owns_exactly_its_checked_interval() {
    let ordinary = section(b".rodata", 0, b"xyz");
    let inputs = [elf(1, &[ordinary], &[local(b"a", 1, 0)])];
    let live = [((0, 1), b".rodata".as_slice())];
    let s = section(b".rodata", 0x1000, b"xyzabc\0");
    let out = elf(2, &[s], &[local(b"a", 1, s.addr)]);
    assert!(locate(&inputs, &out, live, &[(1, 3, 7)]).is_ok());
    for ranges in [&[(1, 2, 7)][..], &[(1, 3, 8)], &[(1, 3, 7), (1, 3, 7)], &[(1, 7, 3)], &[(1, 0, 0)], &[(2, 3, 7)]] {
        assert!(matches!(locate(&inputs, &out, live, ranges), Err(Error::Contradiction(_))));
    }
    let pool = elf(2, &[Section { flags: 50, entsize: 1, ..s }], &[]);
    assert!(locate(&[], &pool, [], &[(1, 0, 7)]).is_ok());
    assert!(matches!(locate(&[], &pool, [], &[(1, 1, 7)]), Err(Error::Contradiction(_))));
}

#[test]
fn every_alignment_and_retired_code_byte_is_checked() {
    // Gap between the end of one function and a 32-byte-aligned input.
    let pad =
        [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x0f, 0x1f, 0x40, 0];
    let first = section(b".text", 0, &[1; 8]);
    let second = Section { align: 32, ..section(b".text", 0, &[2; 14]) };
    let inputs = [elf(1, &[first, second], &[local(b"a", 1, 0), local(b"b", 2, 0)])];
    let live = [((0, 1), b".text".as_slice()), ((0, 2), b".text")];
    let bytes = [first.data, &pad, second.data, &[0x66, 0x90, 0xcc, 0xcc, 0xcc]].concat();
    let check = |data: &[u8]| {
        let out = elf(2, &[section(b".text", 0x1000, data)], &[local(b"a", 1, 0x1000), local(b"b", 1, 0x1020)]);
        locate(&inputs, &out, live, &[])
    };
    assert!(check(&bytes).is_ok());
    for i in (8..32).chain(46..bytes.len()) {
        let mut changed = bytes.clone();
        changed[i] ^= 1;
        assert!(matches!(check(&changed), Err(Error::Contradiction(_))), "byte {i}");
    }
}

#[test]
fn materializing_nobits_in_file_backed_data_requires_the_entire_zero_fill() {
    let bss = Section { kind: 8, size: 8, ..section(b".bss", 0, &[]) };
    let live = [((0, 1), b".bss".as_slice())];
    let inputs = [elf(1, &[bss], &[local(b"d", 1, 0)])];
    for name in [b".data".as_slice(), b".bald.data"] {
        let check = |bytes: &[u8]| {
            let out = elf(2, &[section(name, 0x5000, bytes)], &[local(b"d", 1, 0x5000)]);
            locate(&inputs, &out, live, &[])
        };
        assert!(check(&[0; 8]).is_ok());
        for i in 0..8 {
            let mut changed = [0; 8];
            changed[i] = 1;
            assert!(matches!(check(&changed), Err(Error::Contradiction(s)) if s.contains("nonzero materialized BSS")));
        }
    }
    let out = elf(2, &[Section { addr: 0x5000, ..bss }], &[local(b"d", 1, 0x5000)]);
    let data = [elf(1, &[section(b".data", 0, &[0; 8])], &[local(b"d", 1, 0)])];
    assert!(matches!(locate(&data, &out, [((0, 1), b".data".as_slice())], &[]), Err(Error::Contradiction(_))));
}

#[test]
fn hosted_clients_align_only_across_verified_gaps() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;

    let families = [b".text".as_slice(), b".rodata", b".data"];
    let gnu = families.map(|name| (name, true));
    let lld = families.into_iter().chain([b".data.rel.ro".as_slice(), b".gcc_except_table"]).map(|name| (name, false));
    for (name, gnu) in gnu.into_iter().chain(lld) {
        let first = section(name, 0, &[1]);
        let mut head = section(name, 0, &[2]);
        if !gnu && name == b".text" {
            // LLD must keep the startup fragment after the previous file.
            head.name = b".text.startup";
        }
        let tail = Section { align: 8, ..section(name, 0, &[3]) };
        let discarded = Section { align: 32, ..tail };
        let objects = [elf(1, &[first], &[]), elf(1, &[head, tail, discarded], &[])];
        let check = |bytes: &[u8]| {
            let inputs = vec![
                ((0, 1), &first, false),
                ((1, 1), &head, false),
                ((1, 2), &tail, false),
                ((1, 3), &discarded, true),
            ];
            let layout = Layout::from_inputs(inputs, 0, gnu, !gnu, gnu, false)?;
            let mut image = elf(3, &[Section { align: 8, ..section(name, 0x1000, bytes) }], &[]);
            for kind in [2, 3] {
                image.segments.push(Segment { kind, flags: 4, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 });
            }
            layout.aligned(&objects, &image)?.locate(&objects, &image, gnu, None, |_| false)
        };
        let pad = if name == b".text" { 0xcc } else { 0 };
        for start in [1usize, 8] {
            let end = (start + 1).next_multiple_of(8);
            let mut data = vec![pad; end + 1];
            data[0] = 1;
            data[start] = 2;
            data[end] = 3;
            let locations = check(&data).unwrap();
            assert_eq!(locations[&(1, 1)].address, 0x1000 + start as u64);
            assert_eq!(locations[&(1, 2)].address, 0x1000 + end as u64);
            for at in 1..end {
                if at != start {
                    data[at] = 0x41;
                    assert!(check(&data).is_err());
                    data[at] = pad;
                }
            }
        }
        // Neither dead-member alignment nor arbitrary extra whole words
        // can justify an otherwise clean gap.
        let mut bad = vec![pad; 41];
        bad[0] = 1;
        bad[32] = 2;
        bad[40] = 3;
        assert!(check(&bad).is_err());
    }
}

#[test]
fn hosted_bss_uses_one_consistent_alignment_policy() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;

    let byte = Section { kind: 8, size: 1, ..section(b".bss", 0, &[]) };
    let aligned = Section { align: 64, ..byte };
    let inputs = [elf(1, &[byte], &[]), elf(1, &[byte, aligned], &[])];
    let check = |gnu: bool, shared: bool, size| {
        let mut out = elf(3, &[Section { size, addr: 0x1000, ..aligned }], &[]);
        let dynamic = Segment { kind: 2, flags: 0, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 };
        out.segments.push(dynamic);
        if !shared {
            out.segments.push(Segment { kind: 3, ..dynamic });
        }
        let layout = Layout::from_inputs(
            vec![((0, 1), &byte, false), ((1, 1), &byte, false), ((1, 2), &aligned, false)],
            0,
            gnu,
            !gnu,
            gnu,
            false,
        )?;
        layout.aligned(&inputs, &out)?.locate(&inputs, &out, gnu, None, |_| false)
    };
    for (gnu, shared, end, wrong) in [(true, false, 8, 1), (false, false, 1, 8), (false, true, 1, 8)] {
        let minimal = check(gnu, shared, 64 + end).unwrap();
        assert_eq!(minimal[&(1, 1)].address, 0x1001);
        assert_eq!(minimal[&(1, 2)].address, 0x1040);
        let grouped = check(gnu, shared, 128 + end).unwrap();
        assert_eq!(grouped[&(1, 1)].address, 0x1040);
        assert_eq!(grouped[&(1, 2)].address, 0x1080);
        for extent in [64, 80, 128, 144, 64 + wrong, 128 + wrong] {
            assert!(matches!(check(gnu, shared, extent), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn retained_rodata_flag_requires_a_live_contributor_in_that_output() {
    let source = section(b".rodata", 0, &[5]);
    let retained = Section { flags: 0x20_0002, ..source };
    let run = |first: Section<'_>, output: Section<'_>| {
        let objects = [elf(1, &[first, retained], &[local(b"a", 1, 0), local(b"b", 2, 0)])];
        let spare = section(b".bald.rodata", 0x1000, &[5]);
        let out = elf(2, &[output, spare], &[local(b"a", 1, 0), local(b"b", 2, 0x1000)]);
        locate(&objects, &out, [((0, 1), b".rodata".as_slice()), ((0, 2), b".rodata")], &[])
    };
    assert!(run(retained, retained).is_ok());
    assert!(run(retained, source).is_ok());
    assert!(matches!(run(source, retained), Err(Error::Contradiction(_))));
    assert!(matches!(run(retained, Section { flags: 0x20_0003, ..source }), Err(Error::Contradiction(_))));
}

#[test]
fn growing_read_only_input_keeps_the_old_slot_and_alignment_gap() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;
    use std::collections::BTreeMap;

    let first = section(b".rodata", 0, &[1; 19]);
    let second = Section { align: 8, ..section(b".rodata", 0, &[2]) };
    let objects = [elf(1, &[first, second], &[])];
    let prior = BTreeMap::from([((0, 1), b"abcd".as_slice())]);
    let check = |bytes: &[u8]| {
        let inputs = vec![((0, 1), &first, false), ((0, 2), &second, false)];
        let layout = Layout::from_inputs(inputs, 0, true, false, true, false)?;
        let mut image = elf(3, &[Section { align: 8, ..section(b".rodata", 0x1000, bytes) }], &[]);
        for kind in [2, 3] {
            image.segments.push(Segment { kind, flags: 4, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 });
        }
        layout.aligned_with_growth(&objects, &image, &prior)?.locate(&objects, &image, true, None, |_| false)
    };
    let placed = check(b"abcd\0\0\0\0x").unwrap();
    assert_eq!(placed[&(0, 2)].address, 0x1008);
    assert!(matches!(check(b"abcd\0\0!\0x"), Err(Error::Contradiction(s)) if s.contains("padding")));
}

#[test]
fn cleared_data_cannot_be_revived_from_an_older_image() {
    for name in [b".data".as_slice(), b".rodata", b".bald.data", b".bald.rodata"] {
        let bytes = [0x17, 0x45, 0x50, 0xff, 0x80];
        let body = section(name, 0x1000, &bytes);
        let family = if name.ends_with(b".rodata") { b".rodata".as_slice() } else { b".data" };
        let inputs = [elf(1, &[section(family, 0, &bytes)], &[local(b"a", 1, 0)])];
        let source = elf(2, &[body], &[local(b"a", 1, 0x1000)]);
        let live = [((0, 1), family)];
        let retained = elf(2, &[body], &[]);
        let cleared = elf(2, &[Section { data: &[0; 5], ..body }], &[]);
        let check = |old: &Elf<'_>, new: &Elf<'_>| locate_with_history(&[], new, [], &[], Some(old));
        locate(&inputs, &source, live, &[]).unwrap();
        check(&source, &retained).unwrap();
        check(&retained, &retained).unwrap();
        check(&retained, &cleared).unwrap();
        assert!(matches!(check(&cleared, &retained), Err(Error::Contradiction(_))));
        // The entire gap can be zeroed. A mixture of retained and cleared
        // bytes in this one gap has no matching predecessor.
        for i in 0..bytes.len() {
            let mut torn = bytes;
            torn[i] = 0;
            let bad = elf(2, &[Section { data: &torn, ..body }], &[]);
            assert!(matches!(check(&retained, &bad), Err(Error::Contradiction(_))));
        }
        // A live input may initialize the cleared slot again.
        locate_with_history(&inputs, &source, live, &[], Some(&cleared)).unwrap();
    }
}

#[test]
fn forwarding_requires_a_continuous_history_at_each_site() {
    use bald_validate_elf::Rela;
    use bald_validate_placement::locate_accounted;
    use std::collections::BTreeMap;

    let start = 0x1000;
    let input = section(b".text", 0, &[0xc3; 5]);
    let symbol = Symbol { bind: 1, kind: 2, size: 5, ..local(b"f", 1, 0) };
    let objects = [elf(1, &[input], &[symbol])];
    let live = [((0, 1), b".text".as_slice())];
    let initial = elf(3, &[Section { addr: start, ..input }], &[Symbol { value: start, ..symbol }]);
    let (_, mut evidence) = locate_accounted(&objects, &initial, live, &[], None, true, |_| false).unwrap();
    let mut previous = initial;
    let direct = BTreeMap::from([(1, start)]);
    let call = Rela { section: 1, offset: 1, kind: 4, symbol: 1, addend: -4 };
    let code = [0xe9, 0xfb, 0xf7, 0xff, 0xff];
    let next = [0xe9, 0xfb, 0x0f, 0, 0];
    for (bytes, body, valid) in [(&code, 0x800, true), (&next, 0x2000, true), (&[0xcc; 5], 0x2000, false)] {
        let current = elf(
            3,
            &[section(b".text", start, bytes), section(b".bald.text", body, input.data)],
            &[Symbol { section: 2, value: body, ..symbol }],
        );
        let prior = Some((&previous, &evidence));
        let (_, updated) = locate_accounted(&objects, &current, live, &[], prior, true, |_| false).unwrap();
        assert_eq!(updated.route(&direct, &call, body), if valid { start } else { body });
        previous = current;
        evidence = updated;
    }
    // A one-step lookback misses an earlier valid jump once its site
    // has reverted to traps. Replaying a stale jump must fail.
    let stale = elf(
        3,
        &[section(b".text", start, &next), section(b".bald.text", 0x2000, input.data)],
        &[Symbol { section: 2, value: 0x2000, ..symbol }],
    );
    let prior = Some((&previous, &evidence));
    assert!(matches!(
        locate_accounted(&objects, &stale, live, &[], prior, true, |_| false),
        Err(Error::Contradiction(_))
    ));
}

#[test]
fn relro_file_alignment_is_relative_to_the_end_of_copy_storage() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;
    let name = b".data.rel.ro";
    let head = section(name, 0, &[1]);
    let tail = Section { align: 8, ..section(name, 0, &[2]) };
    let objects = [elf(1, &[head, tail], &[])];
    let check = |bytes: &[u8]| {
        let inputs = vec![((0, 1), &head, false), ((0, 2), &tail, false)];
        let mut image = elf(3, &[Section { align: 8, ..section(name, 0x1000, bytes) }], &[]);
        for kind in [2, 3] {
            image.segments.push(Segment { kind, flags: 4, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 });
        }
        let mut layout = Layout::from_inputs(inputs, 0, false, true, false, false)?
            .with_relro_prefix(&objects, 4)?
            .aligned(&objects, &image)?;
        assert_eq!(layout.share(&objects, name, 4, bytes.len() as u64)?, 8);
        layout.locate(&objects, &image, false, None, |_| false)
    };
    let mut bytes = [0; 17];
    bytes[8] = 1;
    bytes[16] = 2;
    assert_eq!(check(&bytes).unwrap()[&(0, 2)].address, 0x1010);
    bytes[10] = 1;
    assert!(matches!(check(&bytes), Err(Error::Contradiction(_))));
}

#[test]
fn grouped_bss_aligns_the_ordinary_block_after_common() {
    use bald_validate_placement::ordinary::Layout;

    let byte = Section { kind: 8, size: 1, ..section(b".bss", 0, &[]) };
    let aligned = Section { align: 128, ..byte };
    let inputs = [elf(1, &[byte], &[]), elf(1, &[byte, aligned], &[])];
    let check = |size| {
        let out = elf(3, &[Section { size, addr: 0x1000, ..aligned }], &[]);
        let layout = Layout::from_inputs(
            vec![((0, 1), &byte, false), ((1, 1), &byte, false), ((1, 2), &aligned, false)],
            40,
            false,
            true,
            true,
            false,
        )?;
        layout.aligned(&inputs, &out)?.locate(&inputs, &out, true, None, |_| false)
    };
    let minimal = check(129).unwrap();
    assert_eq!(minimal[&(0, 1)].address, 0x1028);
    assert_eq!(minimal[&(1, 1)].address, 0x1029);
    assert_eq!(minimal[&(1, 2)].address, 0x1080);
    let grouped = check(385).unwrap();
    assert_eq!(grouped[&(0, 1)].address, 0x1080);
    assert_eq!(grouped[&(1, 1)].address, 0x1100);
    assert_eq!(grouped[&(1, 2)].address, 0x1180);
    for extent in [128, 130, 257, 384, 386] {
        assert!(matches!(check(extent), Err(Error::Contradiction(_))));
    }
}

#[test]
fn lld_bss_with_an_equal_extent_keeps_each_file_in_one_block() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;

    // Clang debug's shape: a file whose ordinary .bss would start at 0x18
    // has a 32-byte-aligned COMDAT member. Ordinary placement pads in
    // front of that member, one block pads in front of the file; both
    // end at 0xe8.
    let bss = |size, align| Section { kind: 8, size, align, ..section(b".bss", 0, &[]) };
    let (head, word, plain, wide, guard) = (bss(8, 8), bss(0x10, 8), bss(0x10, 8), bss(0xa0, 32), bss(8, 8));
    let inputs = [elf(1, &[head], &[]), elf(1, &[word], &[]), elf(1, &[plain, wide, guard], &[])];
    let place = |gnu: bool| {
        let mut out = elf(3, &[Section { size: 0xe8, addr: 0x1000, ..wide }], &[]);
        let dynamic = Segment { kind: 2, flags: 0, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 };
        out.segments.extend([dynamic, Segment { kind: 3, ..dynamic }]);
        let order = vec![
            ((0, 1), &head, false),
            ((1, 1), &word, false),
            ((2, 1), &plain, false),
            ((2, 2), &wide, false),
            ((2, 3), &guard, false),
        ];
        Layout::from_inputs(order, 0, gnu, !gnu, gnu, false)
            .and_then(|layout| layout.aligned(&inputs, &out))
            .and_then(|layout| layout.locate(&inputs, &out, gnu, None, |_| false))
    };
    let lld = place(false).unwrap();
    assert_eq!([lld[&(2, 1)].address, lld[&(2, 2)].address, lld[&(2, 3)].address], [0x1020, 0x1040, 0x10e0]);
    let gnu = place(true).unwrap();
    assert_eq!([gnu[&(2, 1)].address, gnu[&(2, 2)].address, gnu[&(2, 3)].address], [0x1018, 0x1040, 0x10e0]);
}

#[test]
fn a_symbol_decides_between_bss_layouts_of_equal_extent() {
    use bald_validate_elf::Segment;
    use bald_validate_placement::ordinary::Layout;

    // The shape above in GNU mode: ordinary placement puts `plain` at
    // 0x1018, one block per file at 0x1020, and both end at 0xe8. Bald's
    // parallel binning makes the blocks, its serial binning the ordinary
    // layout; the output symbol table says which this link used.
    let bss = |size, align| Section { kind: 8, size, align, ..section(b".bss", 0, &[]) };
    let (head, word, plain, wide, guard) = (bss(8, 8), bss(0x10, 8), bss(0x10, 8), bss(0xa0, 32), bss(8, 8));
    let named = [local(b"plain", 1, 0)];
    let inputs = [elf(1, &[head], &[]), elf(1, &[word], &[]), elf(1, &[plain, wide, guard], &named)];
    let place = |gnu: bool, witness: Option<u64>| {
        let symbols: Vec<_> = witness.map(|at| local(b"plain", 1, at)).into_iter().collect();
        let mut out = elf(3, &[Section { size: 0xe8, addr: 0x1000, ..wide }], &symbols);
        let dynamic = Segment { kind: 2, flags: 0, offset: 0, vaddr: 0, filesz: 0, memsz: 0, align: 1 };
        out.segments.extend([dynamic, Segment { kind: 3, ..dynamic }]);
        let order = vec![
            ((0, 1), &head, false),
            ((1, 1), &word, false),
            ((2, 1), &plain, false),
            ((2, 2), &wide, false),
            ((2, 3), &guard, false),
        ];
        let located = Layout::from_inputs(order, 0, gnu, !gnu, gnu, false)
            .and_then(|layout| layout.aligned(&inputs, &out))
            .and_then(|layout| layout.locate(&inputs, &out, gnu, None, |_| false))
            .unwrap();
        [located[&(2, 1)].address, located[&(2, 2)].address, located[&(2, 3)].address]
    };
    let (ordinary, blocks) = ([0x1018, 0x1040, 0x10e0], [0x1020, 0x1040, 0x10e0]);
    for gnu in [true, false] {
        assert_eq!(place(gnu, Some(0x1020)), blocks);
        assert_eq!(place(gnu, Some(0x1018)), ordinary);
    }
    // Without a witness each mode keeps its default.
    assert_eq!(place(true, None), ordinary);
    assert_eq!(place(false, None), blocks);
}
