//! The records of a changed type graph the tables already hold, found
//! without changing them, so that many graphs can be searched in parallel
//! before they are merged in turn (`merge_records_known`).
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{
    FIRST, Index, Map, Record, Reference, Space, Table, is_precompiled_end, merge_records, merge_records_known,
    pad_record, parse_record, record_iter, target, u32_at,
};

/// An object's embedded type graph, parsed (`.debug$T`).
pub struct Parsed<'a> {
    records: Vec<Record<'a>>,
    references: Vec<Reference>,
}

impl Parsed<'_> {
    pub(super) fn merge(self, tpi: &mut Table, ipi: &mut Table) -> Result<Map> {
        Ok(Map::embedded(merge_records(&self.records, &self.references, None, tpi, ipi)?))
    }
}

/// A parsed graph together with its matches in the existing type streams.
/// Even graphs with the same record count cannot exchange matches.
///
/// ```compile_fail,E0616
/// use bald_codeview_incremental::known::PreparedGraph;
/// fn swap(left: &mut PreparedGraph<'_>, right: &mut PreparedGraph<'_>) {
///     std::mem::swap(&mut left.matches, &mut right.matches);
/// }
/// ```
pub struct PreparedGraph<'a> {
    graph: Parsed<'a>,
    matches: Vec<Option<Index>>,
}

impl PreparedGraph<'_> {
    /// Merge in module order into the same tables used for lookup. Other
    /// graphs may have appended records in the meantime.
    pub fn merge(self, tpi: &mut Table, ipi: &mut Table) -> Result<Map> {
        let graph = self.graph;
        Ok(Map::embedded(merge_records_known(&graph.records, &graph.references, None, tpi, ipi, &self.matches)?))
    }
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

/// Look up each record whose remapped dependencies are already known.
/// New records, cycles and anything that reaches them wait for the ordered
/// merge. A match stays valid as the tables grow.
pub fn prepare<'a>(graph: Parsed<'a>, tpi: &Table, ipi: &Table) -> Result<PreparedGraph<'a>> {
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
    let matches =
        map.into_iter().map(|state| if let State::Found(index) = state { Some(index) } else { None }).collect();
    Ok(PreparedGraph { graph, matches })
}

#[cfg(test)]
mod tests {
    use super::{Parsed, Record, Space, Table, parse, prepare};

    #[test]
    fn a_foreign_reference_vector_must_cover_the_parsed_ranges() {
        let raw = [4, 0, 0, 0, 10, 0, 1, 0x12, 1, 0, 0, 0, 0x74, 0, 0, 0];
        let mut graph = parse(&raw).unwrap();
        graph.references.clear();
        let err = prepare(graph, &Table::default(), &Table::default()).err().unwrap();
        assert_eq!(err.to_string(), "invalid parsed CodeView reference range");
    }

    #[test]
    fn precompiled_end_is_only_valid_after_pch_parsing_and_has_no_output_record() {
        let end = [6, 0, 0x14, 0, 42, 0, 0, 0];
        let raw = [&4u32.to_le_bytes()[..], &end].concat();
        assert_eq!(parse(&raw).err().unwrap().to_string(), "LF_ENDPRECOMP requires the PCH object merger");
        let graph = Parsed {
            records: vec![Record { bytes: &end, refs_start: 0, refs_len: 0, space: Space::Type }],
            references: Vec::new(),
        };
        let (mut tpi, mut ipi) = (Table::default(), Table::default());
        let prepared = prepare(graph, &tpi, &ipi).unwrap();
        assert_eq!(prepared.matches[0].unwrap().value, u32::MAX);
        assert_eq!(prepared.merge(&mut tpi, &mut ipi).unwrap().records[0].value, u32::MAX);
        assert!(tpi.records.is_empty() && ipi.records.is_empty());
    }
}
