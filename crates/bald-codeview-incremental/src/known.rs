//! The records of a changed type graph the tables already hold, found
//! without changing them, so that many graphs can be searched in parallel
//! before they are merged in turn (`merge_records_known`).
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{
    FIRST, Index, Record, Reference, Space, Table, is_precompiled_end, pad_record, parse_record, record_iter, target,
    u32_at,
};

/// An object's embedded type graph, parsed (`.debug$T`).
pub struct Parsed<'a> {
    pub records: Vec<Record<'a>>,
    pub references: Vec<Reference>,
}

pub fn parse(raw: &[u8]) -> Result<Parsed<'_>> {
    let mut references = Vec::new();
    let records = if raw.is_empty() {
        Vec::new()
    } else {
        ensure!(u32_at(raw, 0)? == 4, "unsupported type signature");
        record_iter(&raw[4..]).map(|r| parse_record(r?, &mut references)).collect::<Result<Vec<_>>>()?
    };
    Ok(Parsed { records, references })
}

#[derive(Clone, Copy)]
enum State {
    Unseen,
    Visiting,
    Found(Index),
    Missing,
}

/// Each record's index if `tpi`/`ipi` hold it as `merge_records` would
/// remap it, which needs every record it refers to found too; `None` for
/// the rest: new records, those that refer to them, and those that reach
/// a reference cycle (merged as units). The tables only grow and never
/// hold one record twice, so a merge that starts from these indices
/// (`merge_records_known`) gives what a merge from nothing would.
pub fn known(graph: &Parsed<'_>, tpi: &Table, ipi: &Table) -> Result<Vec<Option<Index>>> {
    let records = &graph.records;
    let mut map = vec![State::Unseen; records.len()];
    let mut stack: Vec<(usize, usize)> = Vec::new();
    let mut bytes = Vec::new();
    for root in 0..records.len() {
        if !matches!(map[root], State::Unseen) {
            continue;
        }
        if is_precompiled_end(records[root].bytes) {
            map[root] = State::Found(Index { space: Space::Type, value: u32::MAX });
            continue;
        }
        stack.push((root, 0));
        map[root] = State::Visiting;
        while let Some((index, next)) = stack.last_mut() {
            let index = *index;
            let record = &records[index];
            let references = graph
                .references
                .get(record.refs_start as usize..)
                .and_then(|tail| tail.get(..usize::from(record.refs_len)))
                .context("invalid parsed CodeView reference range")?;
            if let Some(&reference) = references.get(*next) {
                *next += 1;
                let Some(dependency) = target(records, None, record, reference)? else { continue };
                match map[dependency] {
                    State::Found(_) | State::Missing => {}
                    State::Visiting => {
                        for &(on, _) in &stack {
                            map[on] = State::Missing;
                        }
                        stack.clear();
                    }
                    State::Unseen => {
                        map[dependency] = State::Visiting;
                        stack.push((dependency, 0));
                    }
                }
                continue;
            }
            stack.pop();
            // Remapped as `merge_one` does, if every dependency was found.
            bytes.clear();
            bytes.extend_from_slice(record.bytes);
            let mut found = true;
            for reference in references {
                let value = u32_at(&bytes, reference.at as usize)?;
                if value < FIRST {
                    continue;
                }
                match target(records, None, record, *reference)?.map(|dependency| map[dependency]) {
                    Some(State::Found(index)) => Le::put_at::<u32>(&mut bytes, reference.at as usize, index.value),
                    _ => found = false,
                }
            }
            map[index] = if found {
                pad_record(&mut bytes);
                let length = u16::try_from(bytes.len() - 2)?;
                Le::put_at::<u16>(&mut bytes, 0, length);
                let table = if record.space == Space::Type { tpi } else { ipi };
                match table.lookup(&bytes) {
                    Some(value) => State::Found(Index { space: record.space, value }),
                    None => State::Missing,
                }
            } else {
                State::Missing
            };
        }
    }
    Ok(map.into_iter().map(|state| if let State::Found(index) = state { Some(index) } else { None }).collect())
}
