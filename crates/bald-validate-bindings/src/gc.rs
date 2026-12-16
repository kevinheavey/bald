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
    let mut pending: Vec<_> = exports.collect();
    if !bindings.shared && !bindings.text_entry {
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
    // Under the default -z nostart-stop-gc a live reference to a
    // synthesized boundary roots every ordinary part of the section.
    let mut named = BTreeMap::<_, Vec<Id>>::new();
    let mut graph = Vec::with_capacity(objects.len());
    for (file, obj) in objects.iter().enumerate() {
        let mut edges = vec![None; obj.sections.len()];
        for (idx, s) in obj.sections.iter().enumerate() {
            // Kept SystemTap notes root their probe sites and COMDAT base.
            if s.flags & 2 != 0 || s.name == b".note.stapsdt" {
                edges[idx] = Some(Vec::new());
                if client && bald_validate_elf::is_identifier(s.name) && bald_validate_groups::named(s) {
                    named.entry(s.name).or_default().push((file, idx));
                }
                if (bald_validate_startup::is_array(s)
                    || matches!(s.name, b".init" | b".fini" | b".note.ABI-tag" | b".note.stapsdt")
                    || s.name == bald_validate_elf::properties::TOOLKIT
                    || s.name == bald_validate_elf::properties::CRASHPAD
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
            if groups.discarded.contains(&from) || r.kind != 0 && bindings.tls_helpers.contains(&(file, r.symbol)) {
                continue;
            }
            let src = obj.sections[r.section];
            if matches!(src.name, b".eh_frame" | b".note.gnu.property") {
                continue;
            }
            // R_X86_64_NONE can encode a dependency with no field. Keep
            // every such edge, including multiple edges at one offset.
            let width = if r.kind == 0 && client {
                let target = obj.symbols[r.symbol];
                if (src.kind, src.flags, r.addend) != (1, 6, 0)
                    || r.offset >= src.size
                    || !matches!((target.bind, target.kind, target.vis), (1 | 2, 1 | 2, 0))
                    || target.size == 0
                    || obj.sections.get(target.section).is_none_or(|s| s.flags & 2 == 0)
                {
                    return Err(Error::Unsupported("invalid zero-width GC edge".into()));
                }
                0
            } else {
                width(r.kind).ok_or_else(|| Error::Unsupported(format!("GC edge type {}", r.kind)))?
            };
            let targets = edges[r.section]
                .as_mut()
                .filter(|_| src.kind != 8 && r.offset <= src.size && src.size - r.offset >= width as u64)
                .ok_or_else(|| Error::Unsupported(format!("input {file}: invalid GC edge in section {}", r.section)))?;
            if !bald_validate_got::fields::uses_anchor(r.kind) {
                targets.push(r.symbol);
            }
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
            if client && sym.section == 0 && sym.bind != 0 && !bindings.defs.contains_key(sym.name) {
                if let Some(parts) = bald_validate_startup::registry_name(sym.name).and_then(|key| named.remove(key)) {
                    pending.extend(parts);
                }
                // Client resolution still owes each live demand.
                continue;
            }
            if let Some((owner, row)) = bindings.target(file, index, sym)? {
                let target = objects[owner].symbols[row].section;
                if target >= objects[owner].sections.len() && matches!(target, crate::SHN_ABS | crate::SHN_COMMON) {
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

/// Count the dependency records already checked in discarded(). They
/// consume no bytes, so every byte stays in the ordinary comparison.
pub fn markers(gc: bool, relas: &mut Vec<bald_validate_elf::Rela>, got: &mut bald_validate_got::Table<'_>) -> usize {
    if !gc {
        return 0;
    }
    let before = relas.len();
    relas.retain(|r| {
        if r.kind == 0 {
            got.gc_edge();
        }
        r.kind != 0
    });
    before - relas.len()
}
