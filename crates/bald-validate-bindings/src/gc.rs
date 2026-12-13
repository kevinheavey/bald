//! Compute the least live set from inputs alone, before consulting the image.
use crate::{Bindings, Error};
use bald_validate_elf::Elf;
use std::collections::{BTreeMap, BTreeSet};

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
    let (file, row) = bindings.root();
    let mut pending = vec![(file, objects[file].symbols[row].section)];
    pending.extend(exports);
    for name in [b"_init", b"_fini"] {
        if let Some(def) = bindings.defs.get(name.as_slice()) {
            let symbol = objects[def.file].symbols[def.row];
            pending.push((def.file, symbol.section));
        }
    }
    let mut dead = Discarded::new();
    let mut refs = BTreeMap::<Id, Vec<usize>>::new();
    for (file, obj) in objects.iter().enumerate() {
        for (idx, s) in obj.sections.iter().enumerate() {
            // Kept SystemTap notes root their probe sites and COMDAT base.
            if s.flags & 2 != 0 || s.name == b".note.stapsdt" {
                dead.insert((file, idx));
                if (bald_validate_startup::is_array(s)
                    || matches!(s.name, b".init" | b".fini" | b".note.ABI-tag" | b".note.stapsdt")
                    || s.name == b".eh_frame" && s.data == [0; 4]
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
            refs.entry((file, code)).or_default().push(symbol);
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
            if !dead.contains(&from) || src.kind == 8 || r.offset > src.size || src.size - r.offset < width as u64 {
                return Err(Error::Unsupported(format!("input {file}: invalid GC edge in section {}", r.section)));
            }
            refs.entry(from).or_default().push(r.symbol);
        }
    }

    // Removing a reached section once also bounds visits through a cycle.
    // Resolve only live references. An undefined name in dead code is harmless.
    while let Some(id @ (file, _)) = pending.pop() {
        if groups.discarded.contains(&id) || !dead.remove(&id) {
            continue;
        }
        pending.extend(groups.associated(id));
        for &index in refs.get(&id).into_iter().flatten() {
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
    Ok(dead)
}

#[cfg(all(test, not(kani)))]
#[test]
fn every_three_node_graph_matches_simple_paths() {
    use bald_validate_elf::{Rela, Section, Symbol};
    // Section 1 is the entry. Its edges select any subset of nodes 2..4 as roots.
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
