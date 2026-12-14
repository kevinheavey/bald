//! Compute the least live set from inputs alone, before consulting the image.
use crate::{Bindings, Error};
use bald_validate_elf::Elf;
use std::collections::BTreeSet;

pub const RETAIN: u64 = 0x20_0000;
type Id = (usize, usize);
pub type Discarded = BTreeSet<Id>;

pub fn discarded(
    objects: &[Elf<'_>],
    bindings: &Bindings<'_>,
    groups: &bald_validate_groups::Selection,
    width: impl Fn(u32) -> Option<usize>,
    client: bool,
    exports: impl Iterator<Item = Id>,
) -> Result<Discarded, Error> {
    let mut pending: Vec<_> = exports.collect();
    if !bindings.shared {
        let (file, row) = bindings.root();
        pending.push((file, objects[file].symbols[row].section));
    }
    for name in [b"_init", b"_fini"] {
        if let Some(def) = bindings.defs.get(name.as_slice()) {
            let symbol = objects[def.file].symbols[def.row];
            pending.push((def.file, symbol.section));
        }
    }
    // The parsed inputs already give dense file and section indices.
    // Some holds the outgoing edges of an unvisited GC candidate. Taking
    // them on first visit marks it live and frees that list after use.
    let mut graph = Vec::with_capacity(objects.len());
    for (file, obj) in objects.iter().enumerate() {
        let mut edges = vec![None; obj.sections.len()];
        for (idx, s) in obj.sections.iter().enumerate() {
            // Kept SystemTap notes root their probe sites and COMDAT base.
            if s.flags & 2 != 0 || s.name == b".note.stapsdt" {
                edges[idx] = Some(Vec::new());
                if (bald_validate_startup::is_array(s)
                    || matches!(s.name, b".init" | b".fini" | b".note.ABI-tag" | b".note.stapsdt")
                    || s.name == b".eh_frame" && s.data == [0; 4]
                    || s.name == bald_validate_groups::PATCHABLE && s.flags == 3
                    || s.flags & RETAIN != 0)
                    && !groups.discarded.contains(&(file, idx))
                {
                    pending.push((file, idx));
                }
            }
        }
        for (code, symbol) in bald_validate_frames::exception_edges(obj)
            .map_err(|why| Error::Unsupported(format!("input {file} .eh_frame: {why}")))?
        {
            edges[code].as_mut().ok_or_else(|| Error::Unsupported("nonallocated frame owner".into()))?.push(symbol);
        }
        for r in &obj.relas {
            let from = (file, r.section);
            if groups.discarded.contains(&from) || bindings.tls_helpers.contains(&(file, r.symbol)) {
                continue;
            }
            let src = obj.sections[r.section];
            if matches!(src.name, b".eh_frame" | b".note.gnu.property") {
                continue;
            }
            let width = width(r.kind).ok_or_else(|| Error::Unsupported(format!("GC edge type {}", r.kind)))?;
            let targets = edges[r.section]
                .as_mut()
                .filter(|_| src.kind != 8 && r.offset <= src.size && src.size - r.offset >= width as u64)
                .ok_or_else(|| Error::Unsupported(format!("input {file}: invalid GC edge in section {}", r.section)))?;
            targets.push(r.symbol);
        }
        graph.push(edges);
    }

    // Removing a reached section once also bounds visits through a cycle.
    // Resolve only live references. An undefined name in dead code is harmless.
    while let Some(id @ (file, section)) = pending.pop() {
        if groups.discarded.contains(&id) {
            continue;
        }
        let Some(edges) = graph.get_mut(file).and_then(|v| v.get_mut(section)).and_then(Option::take) else {
            continue;
        };
        pending.extend(groups.associated(id));
        for index in edges {
            let sym = objects[file].symbols[index];
            // An undefined import cannot root any executable input
            // section. Client resolution still owes each live demand.
            if client && sym.section == 0 && sym.bind != 0 && !bindings.defs.contains_key(sym.name) {
                continue;
            }
            if let Some((owner, row)) = bindings.target(file, index, sym)? {
                let target = objects[owner].symbols[row].section;
                if matches!(target, crate::SHN_ABS | crate::SHN_COMMON) {
                    continue; // No outgoing edges. COMMON storage is checked separately.
                }
                if target == 0 || target >= objects[owner].sections.len() {
                    return Err(Error::Unsupported("GC target outside ordinary sections".into()));
                }
                pending.push((owner, target));
            }
        }
    }
    Ok(graph
        .into_iter()
        .enumerate()
        .flat_map(|(file, sections)| {
            sections.into_iter().enumerate().filter_map(move |(section, edges)| edges.map(|_| (file, section)))
        })
        .collect())
}

#[cfg(all(test, not(kani)))]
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

#[cfg(all(test, not(kani)))]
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

#[cfg(all(test, not(kani)))]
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
