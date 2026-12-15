#![cfg(not(kani))]
use bald_validate_bindings::Bindings;
use bald_validate_bindings::gc::{Discarded, RETAIN, discarded};
use bald_validate_elf::Elf;

fn graph() -> Elf<'static> {
    use bald_validate_elf::{Section, Symbol};
    let section = Section {
        name: b".data",
        kind: 1,
        flags: 3,
        addr: 0,
        offset: 0,
        size: 24,
        align: 1,
        entsize: 0,
        data: &[0; 24],
        link: 0,
        info: 0,
    };
    let local = Symbol { name: b"", bind: 0, kind: 3, vis: 0, section: 0, value: 0, size: 0 };
    let mut obj = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![section; 5],
        segments: vec![],
        symbols: (0..5).map(|section| Symbol { section, ..local }).collect(),
        relas: vec![],
    };
    obj.sections[0].flags = 0;
    obj.sections[1].name = b".text";
    obj.sections[1].flags = 6;
    obj.symbols[1] = Symbol { name: b"_start", bind: 1, kind: 2, section: 1, ..local };
    obj
}

#[test]
fn every_three_node_graph_matches_simple_paths() {
    use bald_validate_elf::Rela;
    // Section 1 is the entry. Its edges select any subset of nodes 2..4 as roots.
    let mut obj = graph();
    let mut bindings = Bindings::default();
    bindings.add(0, &obj, &Discarded::new()).unwrap();
    for mask in 0..4096usize {
        let edge = |a: usize, b: usize| mask & (1 << ((a - 1) * 3 + b - 2)) != 0;
        obj.relas.clear();
        for section in 1..=4 {
            for symbol in (2..=4).filter(|&b| edge(section, b)) {
                obj.relas.push(Rela { section, symbol, offset: 8 * (symbol - 2) as u64, kind: 1, addend: 0 });
            }
        }
        let dead = discarded(
            std::slice::from_ref(&obj),
            &bindings,
            &bald_validate_groups::Selection::default(),
            |_| Some(8),
            false,
            std::iter::empty(),
        )
        .unwrap();
        for b in 2..=4 {
            let live = edge(1, b)
                || (2..=4).any(|a| edge(1, a) && (edge(a, b) || (2..=4).any(|mid| edge(a, mid) && edge(mid, b))));
            assert_eq!(!dead.contains(&(0, b)), live, "mask {mask}, section {b}");
        }
    }
}

#[test]
fn visits_are_per_file_and_exclude_discarded_roots() {
    use bald_validate_elf::Rela;
    let mut objects = [graph(), graph()];
    objects[1].symbols[1].name = b"other";
    objects[1].sections[3].flags |= RETAIN;
    let mut bindings = Bindings::default();
    let mut groups = bald_validate_groups::Selection::default();
    groups.discarded.insert((1, 3));
    for (file, obj) in objects.iter().enumerate() {
        bindings.add(file, obj, &groups.discarded).unwrap();
    }
    let edge = Rela { section: 1, offset: 0, kind: 1, symbol: 2, addend: 0 };
    objects[0].relas.push(edge);
    objects[1].relas.push(Rela { section: 3, symbol: 4, ..edge });
    let check = |objects: &[Elf<'_>]| {
        discarded(objects, &bindings, &groups, |_| Some(8), false, [(1, 2), (1, 3), (1, 2)].into_iter())
    };
    assert_eq!(check(&objects).unwrap(), Discarded::from([(0, 3), (0, 4), (1, 1), (1, 3), (1, 4)]));
    // Validate edge bounds even on unvisited sections.
    objects[1].relas.push(Rela { offset: u64::MAX, ..edge });
    assert!(check(&objects).is_err());
    objects[1].relas[1] = Rela { section: 0, ..edge };
    assert!(check(&objects).is_err());
}

#[test]
fn live_boundary_edges_retain_all_winning_named_contributions() {
    use bald_validate_elf::{Rela, Symbol};
    let mut obj = graph();
    obj.sections[2].name = b"items";
    obj.sections[3].name = b"items";
    let mut groups = bald_validate_groups::Selection::default();
    let symbol = obj.symbols.len();
    obj.symbols.push(Symbol { name: b"__stop_items", kind: 0, bind: 1, ..obj.symbols[0] });
    let mut bindings = Bindings::default();
    bindings.add(0, &obj, &groups.discarded).unwrap();
    let check = |obj: &Elf<'_>, groups: &bald_validate_groups::Selection| {
        discarded(std::slice::from_ref(obj), &bindings, groups, |_| Some(8), true, std::iter::empty()).unwrap()
    };
    obj.relas.push(Rela { section: 4, offset: 0, kind: 1, symbol, addend: 0 });
    assert_eq!(check(&obj, &groups), Discarded::from([(0, 2), (0, 3), (0, 4)]));
    obj.relas[0].section = 1;
    assert_eq!(check(&obj, &groups), Discarded::from([(0, 4)]));
    groups.discarded.insert((0, 3));
    assert_eq!(check(&obj, &groups), Discarded::from([(0, 3), (0, 4)]));
}
