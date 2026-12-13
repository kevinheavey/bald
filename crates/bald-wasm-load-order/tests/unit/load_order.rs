use super::*;

fn table(files: &[&[(usize, bool)]]) -> Symbols {
    let mut symbols = Symbols::default();
    for (file, list) in files.iter().enumerate() {
        let mut file = symbols.start(file);
        for &(id, definition) in *list {
            file.push(Symbol::new(id, 0, definition));
        }
    }
    symbols
}

#[test]
fn extracted_members_precede_the_file_that_needs_them() {
    // Names: 0 a, 1 c, 2 d, 3 b. Object 0 defines a and needs c; member 0
    // (object 2) defines d; member 1 (object 3) defines c and needs d;
    // object 1 defines b and follows the archive.
    let symbols = table(&[&[(0, true), (1, false)], &[(3, true)], &[(2, true)], &[(1, true), (2, false)]]);
    let definitions: [&[usize]; 2] = [&[2], &[1]];
    let input = Input {
        trace: false,
        eager: 2,
        positions: &[1, 1],
        definitions: &definitions,
        provider: &|id| [None, Some(1), Some(0), None][id],
        members: &[Some(2), Some(3)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None, None],
        selected_for: &[Some(2), Some(1)],
        roots: &[],
        generated: &[],
        active: &[true; 4],
        names: 4,
        libraries: &[],
        variants: &[],
    };
    let order = order(&input);
    assert_eq!(order.parse.0, [0, 3, 2, 1]);
    assert_eq!(order.list.0, [0, 2, 3, 1]);
    // An implicit table inserted after an object's parse belongs at
    // this cursor, before the next name, even across nested extraction.
    assert_eq!(order.object_end_ranks, [2, 4, 3, 3]);
    assert_eq!(order.object_end_rank(0), Some(2));
    assert_eq!(order.object_end_rank(4), None);
    let mut unreached = order;
    unreached.object_end_ranks[0] = usize::MAX;
    assert_eq!(unreached.object_end_rank(0), None);
}

#[test]
fn a_reference_extracts_before_a_later_definition() {
    // The archive's member 0, not selected, defines name 0; object 0
    // needs it and object 1 defines it after.
    let symbols = table(&[&[(0, false)], &[(0, true)]]);
    let definitions: [&[usize]; 1] = [&[0]];
    let input = Input {
        trace: false,
        eager: 2,
        positions: &[0],
        definitions: &definitions,
        provider: &|_| Some(0),
        members: &[None],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None],
        selected_for: &[None],
        roots: &[],
        generated: &[],
        active: &[true; 2],
        names: 1,
        libraries: &[],
        variants: &[],
    };
    assert_eq!(order(&input).unselected, [(0, 0)]);
}

#[test]
fn members_another_member_supersedes_are_unreached() {
    // Names: 0 x, 1 y. Object 0 needs y, then x. Member 0 (object 1),
    // selected for x, defines x; member 1 (object 2) defines y and x.
    let symbols = table(&[&[(1, false), (0, false)], &[(0, true)], &[(1, true), (0, true)]]);
    let definitions: [&[usize]; 2] = [&[0], &[1, 0]];
    let input = Input {
        trace: false,
        eager: 1,
        positions: &[0, 0],
        definitions: &definitions,
        provider: &|id| Some(id),
        members: &[Some(1), Some(2)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None, None],
        selected_for: &[Some(0), Some(1)],
        roots: &[],
        generated: &[],
        active: &[true; 3],
        names: 2,
        libraries: &[],
        variants: &[],
    };
    let order = order(&input);
    assert_eq!(order.unreached, [0]);
    assert_eq!(order.list.0, [2, 0, 1]);
}

#[test]
fn members_only_unreached_members_need_are_unreached() {
    // Names: 0 f, 1 g, 2 h, 3 x. Object 0 needs f; -u g follows. The
    // link selected member 0 (object 1) for g, member 1 (object 2) for
    // the h it needs and member 2 (object 3) for f, which defines g
    // too. wasm-ld extracts only member 2; member 3 (object 4), selected
    // for a name nothing refers to, such as an LTO runtime call, stays.
    let symbols = table(&[
        &[(0, false)],
        &[(1, true), (2, false)],
        &[(2, true), (3, true)],
        &[(0, true), (1, true), (3, true)],
        &[(4, true)],
    ]);
    let definitions: [&[usize]; 4] = [&[1], &[2, 3], &[0, 1, 3], &[4]];
    let input = Input {
        trace: false,
        eager: 1,
        positions: &[1, 1, 1, 1],
        definitions: &definitions,
        provider: &|id| [Some(2), Some(0), Some(1), Some(1), Some(3)][id],
        members: &[Some(1), Some(2), Some(3), Some(4)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None; 4],
        selected_for: &[Some(1), Some(2), Some(0), Some(4)],
        roots: &[1],
        generated: &[],
        active: &[true; 5],
        names: 5,
        libraries: &[],
        variants: &[],
    };
    assert_eq!(order(&input).unreached, [0, 1]);
}

#[test]
fn bitcode_references_extract_where_the_bitcode_file_is() {
    // A bitcode file before the archive needs c; member 0 (object 1)
    // defines c, and object 0 follows the archive.
    let symbols = table(&[&[(1, true)], &[(0, true)]]);
    let definitions: [&[usize]; 1] = [&[0]];
    let input = Input {
        trace: false,
        eager: 1,
        positions: &[0],
        definitions: &definitions,
        provider: &|id| (id == 0).then_some(0),
        members: &[Some(1)],
        symbols: &symbols,
        bitcode: &table(&[&[(0, false)]]),
        bitcode_positions: &[(0, 0)],
        bitcode_members: &[None],
        selected_for: &[Some(0)],
        roots: &[],
        generated: &[],
        active: &[true; 2],
        names: 2,
        libraries: &[],
        variants: &[],
    };
    assert_eq!(order(&input).list.0, [1, 0]);
}

#[test]
fn a_library_defines_its_names_where_it_is() {
    // Object 0 needs name 0, which member 0 (not selected) and a shared
    // library define. A reference before the library extracts the
    // member, with the archive before or after the reference; one after
    // it does not.
    let symbols = table(&[&[(0, false)]]);
    let definitions: [&[usize]; 1] = [&[0]];
    let unselected = |position: usize, library: (usize, usize, usize)| {
        order(&Input {
            trace: false,
            eager: 1,
            positions: &[position],
            definitions: &definitions,
            provider: &|id| (id == 0).then_some(0),
            members: &[None],
            symbols: &symbols,
            bitcode: &Symbols::default(),
            bitcode_positions: &[],
            bitcode_members: &[None],
            selected_for: &[None],
            roots: &[],
            generated: &[],
            active: &[true],
            names: 1,
            libraries: &[(library, vec![0])],
            variants: &[],
        })
        .unselected
    };
    // object, archive, library; archive, object, library.
    assert_eq!(unselected(1, (1, 1, 0)), [(0, 0)]);
    assert_eq!(unselected(0, (1, 1, 0)), [(0, 0)]);
    // object, library, archive; library, object, archive.
    assert_eq!(unselected(1, (1, 0, 0)), []);
    assert_eq!(unselected(1, (0, 0, 0)), []);
}

#[test]
fn a_weak_definition_meeting_another_variant_leaves_the_name_undefined() {
    // Name 0 has signatures A (class 0) and B (class 1). Object 0 calls
    // it as A. Member 0 (object 1, selected for it) defines it weakly as
    // B and needs name 1; member 1 (object 2, selected for name 1)
    // defines name 1, then name 0 weakly as A, which does not fill the
    // A variant because the B definition holds the table. Member 2,
    // offered after them, defines name 0 and is extracted although the
    // link did not select it.
    // Name 0's definitions are weak.
    let strong = table(&[&[(0, false)], &[(0, true), (1, false)], &[(1, true), (0, true)]]);
    let mut symbols = Symbols::default();
    for file in 0..3 {
        let mut recorded = symbols.start(file);
        strong.get(file).iter().for_each(|&s| recorded.push(s.with_weak(s.definition && s.id == 0)));
    }
    let definitions: [&[usize]; 3] = [&[0], &[1, 0], &[0]];
    let variants = [(0, 0, 0, true), (1, 0, 1, false), (2, 1, 0, false)]
        .map(|(file, position, class, called)| Variant { file, position, class, called });
    let unselected = |variants: &[Variant]| {
        order(&Input {
            trace: false,
            eager: 1,
            positions: &[1, 1, 1],
            definitions: &definitions,
            provider: &|id| Some(id),
            members: &[Some(1), Some(2), None],
            symbols: &symbols,
            bitcode: &Symbols::default(),
            bitcode_positions: &[],
            bitcode_members: &[None; 3],
            selected_for: &[Some(0), Some(1), None],
            roots: &[],
            generated: &[],
            active: &[true; 3],
            names: 2,
            libraries: &[],
            variants,
        })
        .unselected
    };
    assert_eq!(unselected(&[]), []);
    // Had member 1's definition been B too, it would have stayed defined.
    let mut same = variants;
    same[2].class = 1;
    assert_eq!(unselected(&same), []);
    assert_eq!(unselected(&variants), [(2, 0)]);
}

#[test]
fn string_set_order_is_deterministic_and_deduplicated() {
    let keys: Vec<String> = (0..100).map(|i| format!("symbol{i}")).collect();
    let order = string_set_order(keys.iter().map(String::as_str).chain(["symbol3"]));
    assert_eq!(order.len(), 100);
    let mut sorted = order.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), 100);
    assert_eq!(string_set_order(["only"]), ["only"]);
}

#[test]
fn signature_miss_extracts_a_provider_without_a_pending_reference() {
    // The main file needs names 1 and 0. Member 0 satisfies 1 and
    // needs 2 from member 1. Both members also define 0. Member 2
    // only offers 0, whose pending reference went to the first member.
    for (called, weak_reference, weak_definition, extract) in [
        (true, false, true, true),
        (false, false, true, false),
        (true, true, true, false),
        (true, false, false, false),
    ] {
        let mut symbols = Symbols::default();
        let mut main = symbols.start(0);
        main.push(Symbol::new(1, 0, false));
        main.push(Symbol::new(0, 1, false).with_weak(weak_reference));
        let mut first = symbols.start(1);
        first.push(Symbol::new(1, 0, true));
        first.push(Symbol::new(0, 1, true).with_weak(true));
        first.push(Symbol::new(2, 2, false));
        let mut second = symbols.start(2);
        second.push(Symbol::new(2, 0, true));
        second.push(Symbol::new(0, 1, true).with_weak(weak_definition));
        let replay = order(&Input {
            trace: false,
            eager: 1,
            positions: &[1, 1, 1],
            definitions: &[&[1, 0], &[2, 0], &[0]],
            provider: &|id| Some([0, 0, 1][id]),
            members: &[Some(1), Some(2), None],
            symbols: &symbols,
            bitcode: &Symbols::default(),
            bitcode_positions: &[],
            bitcode_members: &[None; 3],
            selected_for: &[Some(1), Some(2), None],
            roots: &[],
            generated: &[],
            active: &[true; 3],
            names: 3,
            libraries: &[],
            variants: &[
                Variant { file: 0, position: 1, class: 0, called },
                Variant { file: 1, position: 1, class: 1, called: false },
                Variant { file: 2, position: 1, class: 0, called: false },
            ],
        });
        assert_eq!(replay.extractions, [(0, Some(1)), (1, Some(2)), (2, extract.then_some(0))]);
        assert_eq!(replay.unselected, if extract { &[(2, 0)][..] } else { &[] });
    }
}

#[test]
fn a_long_offer_chooses_one_trigger_and_then_extracts_earlier_providers() {
    const LAST: usize = 256;
    const FIRST_NEEDED: usize = 2 * LAST;
    // Each earlier member offers one name. The final member offers
    // 258 more. The main file asks for the last two in reverse order.
    let mut names: Vec<Vec<usize>> = (0..LAST).map(|id| vec![id]).collect();
    names.push((LAST..=FIRST_NEEDED + 1).collect());
    let definitions: Vec<_> = names.iter().map(Vec::as_slice).collect();
    let mut members = [None; LAST + 1];
    members[LAST] = Some(1);
    let mut selected_for = [None; LAST + 1];
    selected_for[LAST] = Some(FIRST_NEEDED);
    let mut symbols = Symbols::default();
    let mut main = symbols.start(0);
    main.push(Symbol::new(FIRST_NEEDED + 1, 0, false));
    main.push(Symbol::new(FIRST_NEEDED, 1, false));
    let mut last = symbols.start(1);
    for (index, id) in (0..LAST).rev().enumerate() {
        last.push(Symbol::new(id, index, false));
    }
    for &id in definitions[LAST] {
        last.push(Symbol::new(id, id, true));
    }
    let replay = order(&Input {
        trace: false,
        eager: 1,
        positions: &[1; LAST + 1],
        definitions: &definitions,
        provider: &|id| Some(id.min(LAST)),
        members: &members,
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        bitcode_members: &[None; LAST + 1],
        selected_for: &selected_for,
        roots: &[],
        generated: &[],
        active: &[true; 2],
        names: FIRST_NEEDED + 2,
        libraries: &[],
        variants: &[],
    });
    let lazy = (0..LAST).map(|id| (id, None));
    let trigger = [(LAST, Some(FIRST_NEEDED))];
    let earlier = (0..LAST).rev().map(|id| (id, Some(id)));
    assert!(replay.extractions.iter().copied().eq(lazy.chain(trigger).chain(earlier)));
    assert!(replay.unselected.iter().copied().eq((0..LAST).rev().map(|id| (id, id))));
}
