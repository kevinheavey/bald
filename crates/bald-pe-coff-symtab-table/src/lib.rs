//! The records and strings of a PE image's COFF symbol table, as they are
//! written: one by one, or from the rows that each run of input objects
//! gathered on its own thread.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_parallel_write::UninitVec;
use bald_pe_warning::Warning;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicU32, Ordering};

const RECORD: usize = 18;

/// Symbol records being written, with their string table.
pub struct Table<'a> {
    pub warnings: Vec<Warning>,
    pub records: Vec<u8>,
    pub strings: Vec<u8>,
    pub count: u32,
    /// `--retain-symbols-file`'s names; the rest are left out.
    pub retain: Option<&'a FxHashSet<&'a [u8]>>,
}

/// Which of the rows for one symbol the table lists.
#[derive(Clone, Copy)]
pub enum Claim {
    /// The only one.
    Own,
    /// The first of those that name the definition at `slot`.
    Definition { slot: u32, at: u32 },
    /// The first with this name.
    Name,
}

/// One symbol, not yet known to be listed. The name is not empty.
pub struct Row<'a> {
    pub name: &'a [u8],
    pub value: u64,
    pub section: i16,
    pub kind: u16,
    pub class: u8,
    pub claim: Claim,
}

/// The first row for each definition, as `Table::extend` lists it: rows on
/// several threads compete for it by their place in the input.
pub struct Claims {
    /// Where each object's symbols start among all symbols.
    starts: Vec<u32>,
    first: Vec<AtomicU32>,
}

impl Claims {
    /// For objects with these symbol counts.
    pub fn new(par: &bald_par::Par, counts: impl Iterator<Item = usize>) -> Self {
        let mut total = 0u32;
        let starts = counts
            .map(|count| {
                let start = total;
                let next = u32::try_from(count).ok().and_then(|count| total.checked_add(count));
                total = next.expect("fewer than 2^32 symbols");
                start
            })
            .collect();
        Claims { starts, first: par.into_iter(0..total).map(|_| AtomicU32::new(u32::MAX)).collect() }
    }

    /// Claim `definition` for the symbol at `row`, both (object, symbol).
    /// None if an earlier row has it already.
    pub fn claim(&self, definition: (usize, usize), row: (usize, usize)) -> Option<Claim> {
        let place = |(object, symbol)| self.starts[object] + symbol as u32;
        let (slot, at) = (place(definition), place(row));
        (self.first[slot as usize].fetch_min(at, Ordering::Relaxed) > at).then_some(Claim::Definition { slot, at })
    }

    fn holds(&self, slot: u32, at: u32) -> bool {
        self.first[slot as usize].load(Ordering::Relaxed) == at
    }
}

impl<'a> Table<'a> {
    pub fn new(strings: Vec<u8>, retain: Option<&'a FxHashSet<&'a [u8]>>) -> Self {
        Table { warnings: Vec::new(), records: Vec::new(), strings, count: 0, retain }
    }

    fn retains(&self, name: &[u8]) -> bool {
        self.retain.is_none_or(|keep| keep.contains(name))
    }

    /// Give the records' long names, in order, these offsets.
    pub fn set_name_offsets(&mut self, par: &bald_par::Par, offsets: &[u32]) {
        const CHUNK: usize = 4096 * RECORD;
        let long = |record: &[u8]| record[..4] == [0; 4];
        let counts: Vec<usize> = (par.chunks(&self.records, CHUNK))
            .map(|records| records.as_chunks::<RECORD>().0.iter().filter(|record| long(&record[..])).count())
            .collect();
        let mut rest = offsets;
        let own: Vec<&[u32]> =
            counts.into_iter().map(|count| rest.split_off(..count).expect("an offset for each long name")).collect();
        par.chunks_mut(&mut self.records, CHUNK).zip(own).for_each(|(records, offsets)| {
            let records = records.as_chunks_mut::<RECORD>().0.iter_mut().filter(|record| long(&record[..]));
            for (record, &offset) in records.zip(offsets) {
                Le::put_at::<u32>(record, 4, offset);
            }
        });
    }

    pub fn push(&mut self, name: &[u8], value: u64, section: i16, kind: u16, class: u8) {
        if self.retains(name) {
            self.push_kept(name, value, section, kind, class);
        }
    }

    /// `push` for a name that the retain-symbols filter keeps.
    pub fn push_kept(&mut self, name: &[u8], value: u64, section: i16, kind: u16, class: u8) {
        if value > u64::from(u32::MAX) {
            self.warnings.push(unrepresentable(name, value));
            return;
        }
        let row = Row { name, value, section, kind, class, claim: Claim::Own };
        self.records.extend_from_slice(&row.record(self.strings.len()));
        if name.len() > 8 {
            self.strings.extend_from_slice(name);
            self.strings.push(0);
        }
        self.count += 1;
    }

    /// Push the rows of `parts` in order, but for those whose claim is lost.
    /// Names claimed here are added to `names`.
    pub fn extend<'r>(
        &mut self,
        par: &bald_par::Par,
        mut parts: Vec<Vec<Row<'r>>>,
        claims: Option<&Claims>,
        names: &mut FxHashSet<&'r [u8]>,
    ) {
        if claims.is_some() {
            let named: Vec<Vec<usize>> = (par.iter(&parts))
                .map(|rows| {
                    let named = |row: &Row<'_>| matches!(row.claim, Claim::Name);
                    rows.iter().enumerate().filter(|(_, row)| named(row)).map(|(at, _)| at).collect()
                })
                .collect();
            for (rows, named) in parts.iter_mut().zip(named) {
                for at in named {
                    if !names.insert(rows[at].name) {
                        rows[at].name = &[];
                    }
                }
            }
        }
        let sizes: Vec<(usize, Vec<Warning>)> = par
            .iter_mut(&mut parts)
            .map(|rows| {
                let (mut strings, mut warnings) = (0, Vec::new());
                rows.retain(|row| {
                    let won = match row.claim {
                        Claim::Own => true,
                        Claim::Definition { slot, at } => claims.is_some_and(|claims| claims.holds(slot, at)),
                        Claim::Name => !row.name.is_empty(),
                    };
                    if !won || !self.retains(row.name) {
                        return false;
                    }
                    if row.value > u64::from(u32::MAX) {
                        warnings.push(unrepresentable(row.name, row.value));
                        return false;
                    }
                    strings += row.string_len();
                    true
                });
                (strings, warnings)
            })
            .collect();
        let rows: usize = parts.iter().map(Vec::len).sum();
        let strings: usize = sizes.iter().map(|&(strings, _)| strings).sum();
        let mut base = self.strings.len();
        let mut records = joined(&self.records, rows * RECORD);
        let mut text = joined(&self.strings, strings);
        let mut record_room = &mut records.slots_mut()[self.records.len()..];
        let mut string_room = &mut text.slots_mut()[base..];
        let mut jobs = Vec::with_capacity(parts.len());
        for (rows, (strings, mut warnings)) in parts.iter().zip(sizes) {
            let records = record_room.split_off_mut(..rows.len() * RECORD).expect("room for every record");
            let text = string_room.split_off_mut(..strings).expect("room for every string");
            jobs.push((rows, records, text, base));
            base += strings;
            self.warnings.append(&mut warnings);
        }
        par.into_iter(jobs).for_each(|(rows, records, text, base)| {
            let mut at = 0;
            for (row, record) in rows.iter().zip(records.as_chunks_mut::<RECORD>().0) {
                record.write_copy_of_slice(&row.record(base + at));
                let end = at + row.string_len();
                if let Some((nul, name)) = text[at..end].split_last_mut() {
                    name.write_copy_of_slice(row.name);
                    nul.write(0);
                }
                at = end;
            }
            assert_eq!(at, text.len());
        });
        // SAFETY: `joined` copied the old bytes, and the jobs, which divide
        // the rest, each wrote a record per row and its strings (asserted).
        (self.records, self.strings) = unsafe { (records.assume_init(), text.assume_init()) };
        self.count += rows as u32;
    }
}

impl Row<'_> {
    /// Its bytes in the string table, with the NUL.
    fn string_len(&self) -> usize {
        if self.name.len() > 8 { self.name.len() + 1 } else { 0 }
    }

    fn record(&self, string: usize) -> [u8; RECORD] {
        let mut record = [0u8; RECORD];
        if self.name.len() <= 8 {
            record[..self.name.len()].copy_from_slice(self.name);
        } else {
            Le::put_at(&mut record, 4, string as u32);
        }
        Le::put_at(&mut record, 8, self.value as u32);
        Le::put_at(&mut record, 12, self.section);
        Le::put_at::<u16>(&mut record, 14, self.kind);
        record[16] = self.class;
        record
    }
}

fn unrepresentable(name: &[u8], value: u64) -> Warning {
    format!("stripping non-representable symbol '{}' (value {value:#x})", String::from_utf8_lossy(name)).into()
}

/// `bytes`, then `more` that are for the caller to write.
fn joined(bytes: &[u8], more: usize) -> UninitVec<u8> {
    let mut joined = UninitVec::new(bytes.len() + more);
    joined.slots_mut()[..bytes.len()].write_copy_of_slice(bytes);
    joined
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rows gathered in any order of parts give the table that pushing the
    /// first row for each definition and name gives.
    #[test]
    fn extended_rows_match_a_serial_table() {
        let names: Vec<String> = (0..40).map(|i| format!("{}{i}", ["n", "a_long_symbol_name"][i % 2])).collect();
        let kept: FxHashSet<&[u8]> = names.iter().step_by(3).map(|name| name.as_bytes()).collect();
        // (definition's symbol, name's index); 30 symbols in each of 9 objects.
        let symbols: Vec<Vec<usize>> = (0..9).map(|o| (0..30).map(|s| (o * 17 + s * s * 7) % 40).collect()).collect();
        let class = |id: usize| [2, 3, 2, 2][id % 4];
        let value = |id: usize| if id == 7 { 1 << 33 } else { id as u64 };
        for retain in [None, Some(&kept)] {
            let mut serial = Table::new(vec![0; 4], retain);
            serial.push(b"first_long_name", 1, 1, 0, 2);
            let mut seen = FxHashSet::default();
            for &id in symbols.iter().flatten() {
                if id % 4 == 1 || seen.insert(id) {
                    serial.push(names[id].as_bytes(), value(id), 1, id as u16, class(id));
                }
            }
            bald_test_support_par::par(|par| {
                for part in [1, 4, 9] {
                    let mut table = Table::new(vec![0; 4], retain);
                    table.push(b"first_long_name", 1, 1, 0, 2);
                    let claims = Claims::new(par, symbols.iter().map(Vec::len).chain([40]));
                    let mut parts: Vec<Vec<Row<'_>>> = Vec::new();
                    // Later objects claim first.
                    for at in (0..9).step_by(part).rev() {
                        let mut rows = Vec::new();
                        for (o, ids) in symbols.iter().enumerate().skip(at).take(part) {
                            for (s, &id) in ids.iter().enumerate() {
                                let claim = match id % 4 {
                                    1 => Some(Claim::Own),
                                    2 => Some(Claim::Name),
                                    _ => claims.claim((9, id), (o, s)),
                                };
                                let Some(claim) = claim else { continue };
                                let (value, class) = (value(id), class(id));
                                let name = names[id].as_bytes();
                                rows.push(Row { name, value, section: 1, kind: id as u16, class, claim });
                            }
                        }
                        parts.insert(0, rows);
                    }
                    let mut claimed = FxHashSet::default();
                    table.extend(par, parts, Some(&claims), &mut claimed);
                    assert_eq!(claimed.len(), seen.iter().filter(|&id| id % 4 == 2).count());
                    assert_eq!(table.records, serial.records);
                    assert_eq!(table.strings, serial.strings);
                    assert_eq!(table.count, serial.count);
                    assert_eq!(table.warnings.len(), serial.warnings.len());
                }
            });
        }
    }
}
