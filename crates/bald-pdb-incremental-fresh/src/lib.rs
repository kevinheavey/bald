//! The first patch after a full link appends each changed module's whole
//! type graph, as the full link recorded no module maps: hundreds of
//! thousands of records for a few Debug objects. With nothing in the
//! tables to reuse, merging them in turn is a merge from nothing whose
//! indices start after the streams' records, which the full link's
//! parallel merger does (`bald_pdb_type_parallel`).
use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Records, Space, Table, parse_record, u32_at};

/// A graph's map, and the streams' lengths once its records are in.
pub type Merged = (Map, [usize; 2]);

/// Each graph's map, and the streams' lengths once its records are in,
/// as merging the graphs in turn into `tpi` and `ipi` gives them; `None`
/// where that merge may differ: the tables reuse records, a graph uses a
/// precompiled header's types or a compiler PDB, or there is one graph.
pub fn merge(graphs: &[&[u8]], tpi: &mut Table, ipi: &mut Table) -> Result<Option<Vec<Merged>>> {
    let reuses = |table: &Table| !table.heads.is_empty() || !table.cycles.is_empty();
    if graphs.len() < 2
        || reuses(tpi)
        || reuses(ipi)
        || graphs.iter().any(|raw| raw.get(6..8) == Some(&0x1509u16.to_le_bytes()))
        || graphs.iter().any(|raw| bald_pdb_incremental_servers::names_server(raw))
    {
        return Ok(None);
    }
    let sources: Vec<_> = graphs.iter().map(|&types| bald_pdb_model::TypeSource { name: "", types }).collect();
    let Some(merged) =
        bald_par::temp_root(|par| bald_pdb_type_parallel::merge_with_servers(par, &sources, None, &[], &mut |_| {}))?
    else {
        return Ok(None);
    };
    if !merged.unusable.is_empty() || merged.maps.len() != graphs.len() {
        return Ok(None);
    }
    let base = [tpi.records.len(), ipi.records.len()];
    let shift = |space: Space| -> Result<u32> {
        u32::try_from(base[usize::from(space == Space::Id)]).context("PDB type index overflow")
    };
    bald_par::temp_root(|par| -> Result<()> {
        for (records, table) in [(&merged.types, &mut *tpi), (&merged.ids, &mut *ipi)] {
            append(par, records, table, &shift)?;
        }
        Ok(())
    })?;
    // A graph's records follow the earlier graphs': its last is the
    // greatest new index any map so far names.
    let mut end = base;
    let mut out = Vec::with_capacity(merged.maps.len());
    for map in merged.maps {
        let mut records = Vec::with_capacity(map.records.len());
        for index in map.records.iter() {
            let value = if index.value == u32::MAX || index.value < FIRST {
                index.value
            } else {
                let value = index.value.checked_add(shift(index.space)?).context("PDB type index overflow")?;
                let at = usize::from(index.space == Space::Id);
                end[at] = end[at].max((value - FIRST) as usize + 1);
                value
            };
            records.push(Index { space: index.space, value });
        }
        out.push((Map { records: records.into(), id_start: map.id_start }, end));
    }
    Ok(Some(out))
}

/// Append `records`, merged from nothing, to `table`: each reference to a
/// merged record moves past the table's records.
fn append(
    par: &bald_par::Par,
    records: &Records,
    table: &mut Table,
    shift: &(dyn Fn(Space) -> Result<u32> + Sync),
) -> Result<()> {
    use rayon::prelude::*;
    let moved: Vec<Vec<u8>> = par
        .into_iter(0..records.len())
        .map(|i| {
            let bytes = records.get(i).context("short merged type stream")?;
            let mut references = Vec::new();
            let record = parse_record(bytes, &mut references)?;
            let mut out = bytes.to_vec();
            for reference in record.references(&references) {
                let at = reference.at as usize;
                let value = u32_at(&out, at)?;
                if value >= FIRST {
                    let value = value.checked_add(shift(reference.space)?).context("PDB type index overflow")?;
                    Le::put_at::<u32>(&mut out, at, value);
                }
            }
            Ok(out)
        })
        .collect::<Result<_>>()?;
    for bytes in moved {
        table.next.push(u32::MAX);
        table.records.push(&bytes)?;
    }
    Ok(())
}
