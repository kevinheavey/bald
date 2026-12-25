use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff_types::PdataRecord;
/// The base relocations in `table`: (site RVA, IMAGE_REL_BASED_* kind),
/// without the ABSOLUTE padding entries.
pub fn parse_relocs(table: &[u8]) -> Option<Vec<(u64, u16)>> {
    let mut sites = Vec::new();
    let mut at = 0;
    while at + 8 <= table.len() {
        let page = u32::from_le_bytes(table[at..at + 4].try_into().ok()?);
        let size = u32::from_le_bytes(table[at + 4..at + 8].try_into().ok()?) as usize;
        if size < 8 || at + size > table.len() {
            return None;
        }
        for entry in table[at + 8..at + size].as_chunks::<2>().0 {
            let entry = u16::from_le_bytes(*entry);
            if entry >> 12 != 0 {
                sites.push((u64::from(page) + u64::from(entry & 0xfff), entry >> 12));
            }
        }
        at += size;
    }
    Some(sites)
}

/// Whether `rva` lies in one of the sorted, disjoint `ranges`.
fn in_ranges(ranges: &[(u64, u64)], rva: u64) -> bool {
    let at = ranges.partition_point(|range| range.1 <= rva);
    ranges.get(at).is_some_and(|range| range.0 <= rva)
}

/// `old` less the sites in `removed`, plus `added`, encoded as `.reloc`.
pub fn rebuild_relocs(
    par: &bald_par::Par,
    old: &[(u64, u16)],
    removed: &[(u64, u64)],
    added: &[(u64, u16)],
) -> Option<Vec<u8>> {
    let mut sites: Vec<_> =
        old.iter().copied().filter(|&(rva, _)| !in_ranges(removed, rva)).chain(added.iter().copied()).collect();
    // The old sites are in order, and the added ones nearly: a stable sort merges such runs.
    sites.sort();
    sites.dedup();
    bald_pe_write_reloc::build_reloc(par, &sites).ok()
}

/// The sorted exception table after a patch: `old`'s records whose function
/// lies outside `removed`, plus `added`.
pub fn rebuild_pdata(old: &[u8], format: PdataRecord, removed: &[(u64, u64)], added: &[u8]) -> Option<Vec<u8>> {
    let width = format.width();
    if !old.len().is_multiple_of(width) || !added.len().is_multiple_of(width) {
        return None;
    }
    let begin = |record: &[u8]| u64::from(Le::get_at::<u32>(record, 0));
    let mut added_records: Vec<&[u8]> = added.chunks_exact(width).collect();
    added_records.sort_by_key(|record| begin(record));
    let n = old.len() / width;
    let at = |i: usize| begin(&old[i * width..]);
    // A sorted table keeps runs of old records whole between the removed
    // ranges and the added records' places: copied a run at a time.
    if (1..n).all(|i| at(i - 1) <= at(i)) && removed.is_sorted() {
        let below = |rva: u64| {
            let (mut lo, mut hi) = (0, n);
            while lo < hi {
                let mid = (lo + hi) / 2;
                if at(mid) < rva { lo = mid + 1 } else { hi = mid }
            }
            lo
        };
        let mut spans = removed.iter().map(|r| (below(r.0), below(r.1))).peekable();
        let mut out = Vec::with_capacity(old.len() + added.len());
        let mut copy = |out: &mut Vec<u8>, mut from: usize, to: usize| {
            while let Some(&(start, end)) = spans.peek().filter(|span| span.0 < to) {
                if start > from {
                    out.extend_from_slice(&old[from * width..start * width]);
                }
                from = from.max(end);
                if end > to {
                    break;
                }
                spans.next();
            }
            if from < to {
                out.extend_from_slice(&old[from * width..to * width]);
            }
        };
        let mut from = 0;
        for record in added_records {
            // After the kept records of its key, as a stable sort puts it.
            let to = below(begin(record) + 1).max(from);
            copy(&mut out, from, to);
            out.extend_from_slice(record);
            from = to;
        }
        copy(&mut out, from, n);
        return Some(out);
    }
    let mut records: Vec<&[u8]> = old
        .chunks_exact(width)
        .filter(|record| !in_ranges(removed, begin(record)))
        .chain(added.chunks_exact(width))
        .collect();
    records.sort_by_key(|record| begin(record));
    Some(records.concat())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relocs_round_trip_and_drop_ranges() {
        let sites = vec![(0x1008, 10), (0x1010, 10), (0x3000, 10)];
        let (table, rebuilt) = bald_test_support_par::par(|par| {
            let table = bald_pe_write_reloc::build_reloc(par, &sites).unwrap();
            (table, rebuild_relocs(par, &sites, &[(0x1000, 0x100c)], &[(0x2000, 10)]).unwrap())
        });
        assert_eq!(parse_relocs(&table).unwrap(), sites);
        assert_eq!(parse_relocs(&rebuilt).unwrap(), vec![(0x1010, 10), (0x2000, 10), (0x3000, 10)]);
    }

    #[test]
    fn pdata_keeps_order_and_replaces_ranges() {
        let record = |begin: u32| {
            let mut r = begin.to_le_bytes().to_vec();
            r.extend_from_slice(&(begin + 8).to_le_bytes());
            r.extend_from_slice(&0u32.to_le_bytes());
            r
        };
        let old = [record(0x1000), record(0x2000), record(0x3000)].concat();
        let new = rebuild_pdata(&old, PdataRecord::X64, &[(0x2000, 0x2100)], &record(0x9000)).unwrap();
        assert_eq!(new, [record(0x1000), record(0x3000), record(0x9000)].concat());
    }

    /// Runs copied whole give what filtering and sorting every record did.
    #[test]
    fn pdata_runs_match_a_full_sort() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut random = move |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % n
        };
        for sorted in [true, false] {
            let record = |begin: u64, tag: u64| [(begin as u32).to_le_bytes(), (tag as u32).to_le_bytes()].concat();
            let mut begins: Vec<u64> = (0..5000).map(|_| random(20_000)).collect();
            if sorted {
                begins.sort_unstable();
            }
            let old: Vec<u8> = begins.iter().enumerate().flat_map(|(i, &b)| record(b, i as u64)).collect();
            let mut removed: Vec<(u64, u64)> = (0..30)
                .map(|_| {
                    let lo = random(20_000);
                    (lo, lo + random(300))
                })
                .collect();
            removed.sort_unstable();
            removed.dedup_by(|b, a| b.0 <= a.1);
            let added: Vec<u8> = (0..400).flat_map(|i| record(random(21_000), 100_000 + i)).collect();
            let expected = {
                let begin = |r: &[u8]| u64::from(Le::get_at::<u32>(r, 0));
                let mut records: Vec<&[u8; 8]> = old
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .filter(|r| !in_ranges(&removed, begin(&r[..])))
                    .chain(added.as_chunks::<8>().0)
                    .collect();
                records.sort_by_key(|r| begin(&r[..]));
                records.into_iter().flatten().copied().collect::<Vec<u8>>()
            };
            assert_eq!(rebuild_pdata(&old, PdataRecord::Arm64, &removed, &added).unwrap(), expected, "sorted={sorted}");
        }
    }
}
