//! Adapt COFF symbol-index profiles to the same clustering used for ELF.

use super::{CoffObject, Context, Contribution, IMAGE_SYM_CLASS_EXTERNAL, InputSectionRef, Placements, Result};
use anyhow::ensure;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_call_graph_sort::{Edge, NodeId};
use bald_call_graph_types::NamedCallGraphEdge;
use bald_coff_index::SectionFamilies;
use bald_coff_types::{IMAGE_SCN_MEM_EXECUTE, Symbol};
use bald_pe_icf_types::folds::Folds;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

pub(super) fn order(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    placements: &[Placements],
    folds: &Folds,
    contributions: &mut [Contribution],
    (named, named_file, print): (&[NamedCallGraphEdge], bool, Option<&std::path::Path>),
) -> Result<()> {
    let profiles: Vec<_> = if named_file {
        Vec::new()
    } else {
        par.iter(objects)
            .enumerate()
            .filter(|(_, o)| o.has_sections(SectionFamilies::CALL_GRAPH_PROFILE))
            .flat_map_iter(|(oi, o)| {
                o.sections.iter().enumerate().filter_map(move |(si, s)| {
                    (o.section_name_at(si) == b".llvm.call-graph-profile").then_some((oi, o.section_data(s)))
                })
            })
            .collect()
    };
    if profiles.is_empty() && named.is_empty() {
        return Ok(());
    }
    let mut nodes = FxHashMap::default();
    let mut sizes = Vec::new();
    let mut outputs = Vec::new();
    for &(input, output, _) in contributions.iter() {
        let section = &objects[input.object().index()].sections[input.section().index()];
        if section.characteristics & IMAGE_SCN_MEM_EXECUTE == 0 {
            continue;
        }
        ensure!(sizes.len() < u32::MAX as usize, "PE call graph has too many nodes");
        nodes.insert(input, NodeId::new(sizes.len() as u32));
        sizes.push(u64::from(section.size_of_raw_data));
        outputs.push(output);
    }
    let section_node = |oi: usize, symbol: &Symbol| {
        let si = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
        if placements.get(oi)?.get(si)?.dropped() {
            return None;
        }
        let input = InputSectionRef::from_indices_unchecked(oi, si);
        nodes.get(&folds.representative(input)).copied()
    };
    let mut globals = FxHashMap::default();
    for (oi, o) in objects.iter().enumerate() {
        for symbol in o.symbols.iter() {
            if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                && let Some(node) = section_node(oi, &symbol)
            {
                globals.entry(o.symbol_name(&symbol)).or_insert(node);
            }
        }
    }
    // A profile only suggests an order. `llvm-strip` renumbers symbols without
    // updating it, so an index may be past the table or in an auxiliary record.
    // Like lld-link, ignore an edge that names no symbol.
    let target = |oi: usize, index: u32| {
        let object = &objects[oi];
        let symbol = object.symbols.get(index as usize)?;
        match symbol.storage_class {
            0 => None,
            IMAGE_SYM_CLASS_EXTERNAL => globals.get(object.symbol_name(&symbol)).copied(),
            _ => section_node(oi, &symbol),
        }
    };
    let mut weights: FxHashMap<(NodeId, NodeId), u64> = FxHashMap::default();
    let mut add = |from: Option<NodeId>, to: Option<NodeId>, weight: u64| {
        // As lld-link: an edge between output sections orders nothing.
        if let (Some(from), Some(to)) = (from, to)
            && outputs[from.index()] == outputs[to.index()]
        {
            let value = weights.entry((from, to)).or_default();
            *value = value.saturating_add(weight);
        }
    };
    for (oi, data) in profiles {
        ensure!(data.len().is_multiple_of(16), "{}: malformed COFF call-graph profile", objects[oi].name);
        for record in data.as_chunks::<16>().0 {
            add(
                target(oi, Le::get_at::<u32>(record, 0)),
                target(oi, Le::get_at::<u32>(record, 4)),
                u64::from_le_bytes(record[8..].try_into().unwrap()),
            );
        }
    }
    for edge in named {
        add(globals.get(edge.caller.as_bytes()).copied(), globals.get(edge.callee.as_bytes()).copied(), edge.weight);
    }
    let mut edges: Vec<_> = weights.into_iter().map(|((from, to), weight)| Edge::new(from, to, weight)).collect();
    edges.sort_unstable_by_key(|e| (e.from, e.to));
    let mut ranks = vec![usize::MAX; sizes.len()];
    let sorted = bald_call_graph_sort::c3::sort(&sizes, &edges);
    for (rank, node) in sorted.iter().enumerate() {
        ranks[node.index()] = rank;
    }
    if let Some(path) = print {
        print_symbol_order(objects, &nodes, (&sorted, &edges), path)?;
    }
    // Keep explicit `$` ordering and data contribution order intact. Within a
    // full section name, profile nodes lead and untouched nodes retain order.
    let name = |input: InputSectionRef| objects[input.object().index()].section_name_at(input.section().index());
    super::rank_within_names(contributions, name, |input| nodes.get(&input).map_or(usize::MAX, |n| ranks[n.index()]));
    Ok(())
}

/// lld-link's `/PRINT-SYMBOL-ORDER`: in the sorted order, each profiled
/// section's COMDAT symbols (not its section symbol), as lld-link lists
/// them, a name per line.
fn print_symbol_order(
    objects: &[CoffObject<'_>],
    nodes: &FxHashMap<InputSectionRef, NodeId>,
    (sorted, edges): (&[NodeId], &[Edge]),
    path: &std::path::Path,
) -> Result<()> {
    let mut inputs = vec![None; nodes.len()];
    for (&input, node) in nodes {
        inputs[node.index()] = Some(input);
    }
    let profiled: rustc_hash::FxHashSet<NodeId> = edges.iter().flat_map(|edge| [edge.from, edge.to]).collect();
    // One walk over the symbols of each profiled object: its sections are often thousands of COMDATs.
    let listed: Vec<InputSectionRef> = (sorted.iter())
        .filter(|node| profiled.contains(node))
        .filter_map(|node| inputs[node.index()])
        .filter(|input| {
            let section = &objects[input.object().index()].sections[input.section().index()];
            section.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0
        })
        .collect();
    let mut names: FxHashMap<InputSectionRef, Vec<&[u8]>> = listed.iter().map(|&input| (input, Vec::new())).collect();
    let mut owners: Vec<usize> = listed.iter().map(|input| input.object().index()).collect();
    owners.sort_unstable();
    owners.dedup();
    for owner in owners {
        let object = &objects[owner];
        for symbol in object.symbols.iter().filter(|symbol| symbol.storage_class != 0) {
            let Some(si) = usize::try_from(symbol.section_number).ok().and_then(|number| number.checked_sub(1)) else {
                continue;
            };
            let Some(names) = names.get_mut(&InputSectionRef::from_indices_unchecked(owner, si)) else { continue };
            let name = object.symbol_name(&symbol);
            let section_symbol = symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
                && symbol.value == 0
                && name == object.section_name_at(si);
            if !section_symbol {
                names.push(name);
            }
        }
    }
    let mut out = Vec::new();
    for name in listed.iter().flat_map(|input| &names[input]) {
        out.extend_from_slice(name);
        out.push(b'\n');
    }
    std::fs::write(path, out).with_context(|| format!("cannot open {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `a` and `b` in `.text`, `c` in another executable output section.
    fn object() -> Vec<u8> {
        let mut bytes = vec![0u8; 140 + 12 + 3 * 18 + 4];
        Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
        bytes[2] = 3;
        Le::put_at(&mut bytes, 8, 152u32);
        bytes[12] = 3;
        for (i, name) in [&b".text"[..], b".text", b".mytext"].into_iter().enumerate() {
            let header = 20 + i * 40;
            bytes[header..header + name.len()].copy_from_slice(name);
            bytes[header + 16] = 4;
            Le::put_at(&mut bytes, header + 20, 140 + 4 * i as u32);
            Le::put_at::<u32>(&mut bytes, header + 36, 0x6000_0020u32);
            let symbol = 152 + i * 18;
            bytes[symbol] = b'a' + i as u8;
            bytes[symbol + 12] = i as u8 + 1;
            bytes[symbol + 16] = IMAGE_SYM_CLASS_EXTERNAL;
        }
        bytes[206] = 4;
        bytes
    }

    #[test]
    fn edges_between_output_sections_order_nothing() {
        let bytes = object();
        let objects = [CoffObject::parse("t.obj", &bytes).unwrap()];
        let placements = vec![vec![bald_pe_write_plan::Placement::default(); 3].into()];
        let input = |si| InputSectionRef::from_indices_unchecked(0, si);
        let output = bald_pe_write_types::OutputSectionId::from_usize_unchecked;
        let mut contributions = vec![(input(0), output(0), 0), (input(1), output(0), 0)];
        contributions.push((input(2), output(1), 0));
        let named = [NamedCallGraphEdge { caller: "c".into(), callee: "b".into(), weight: 100 }];
        let folds = Folds::default();
        bald_test_support_par::par(|par| {
            order(par, &objects, &placements, &folds, &mut contributions, (&named, true, None)).unwrap();
        });
        let order: Vec<_> = contributions.iter().map(|c| c.0.section().index()).collect();
        assert_eq!(order, [0, 1, 2]);
    }

    #[test]
    fn the_printed_order_lists_each_comdat_with_its_symbols_in_table_order() {
        let mut bytes = object();
        // Make the first two sections COMDATs, and give the third symbol to the first.
        for header in [20, 60] {
            Le::put_at::<u32>(&mut bytes, header + 36, 0x6000_1020u32);
        }
        bytes[152 + 2 * 18 + 12] = 1;
        let objects = [CoffObject::parse("t.obj", &bytes).unwrap()];
        let input = |si| InputSectionRef::from_indices_unchecked(0, si);
        let nodes = (0..3).map(|i| (input(i), NodeId::new(i as u32))).collect();
        let sorted = [2, 1, 0].map(NodeId::new);
        let edges = [Edge::new(sorted[1], sorted[2], 1), Edge::new(sorted[0], sorted[1], 1)];
        let path = std::env::temp_dir().join(format!("bald-symbol-order-{}", std::process::id()));
        print_symbol_order(&objects, &nodes, (&sorted, &edges), &path).unwrap();
        let printed = std::fs::read_to_string(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(printed, "b\na\nc\n");
    }
}
