#![forbid(unsafe_op_in_unsafe_fn)]

//! The symbol records that a PDB's modules share, and the indexes over them.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_hash_groups::{Groups, List};
use bald_parallel_write::{SharedMut, runs};
use bald_pdb_index::index::{
    Hashed, bucket, global_records, hash_stream_of, named_record_size, record_name, scope_free_records,
};
use bald_pdb_model::{Module, PublicSymbol, Scan, ScannedRecord};
use rayon::prelude::*;
use std::borrow::Cow;
use std::mem::MaybeUninit;
use std::sync::Arc;

/// The shared symbol records' stream: the publics', and then the others'.
pub struct Records {
    /// All of them, or each kind apart.
    parts: Vec<Arc<Vec<u8>>>,
    public_end: usize,
}
impl Records {
    /// The publics' records, and the others'.
    pub fn kinds(&self) -> [&[u8]; 2] {
        match &self.parts[..] {
            [publics, others] => [publics, others],
            [all, ..] => all.split_at(self.public_end).into(),
            [] => [&[], &[]],
        }
    }

    pub fn len(&self) -> usize {
        self.parts.iter().map(|part| part.len()).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Add the records' stream to `streams`, without its first `placed` bytes,
    /// which the file has a place for already.
    pub fn install(mut self, placed: usize, streams: &mut Vec<Vec<u8>>) -> InstalledRecords {
        let slot = streams.len();
        let (stream, parts) = if placed == 0 && self.parts.len() == 1 {
            let all = self.parts.remove(0);
            (Arc::try_unwrap(all).unwrap_or_else(|all| all.to_vec()), Vec::new())
        } else {
            let [publics, others] = self.kinds();
            let rest = [&publics[placed.min(publics.len())..], &others[placed.saturating_sub(publics.len())..]];
            (rest.concat(), self.parts)
        };
        streams.push(stream);
        InstalledRecords { slot, parts, public_end: self.public_end }
    }
}

/// The records, once their stream is among the PDB's.
pub struct InstalledRecords {
    slot: usize,
    /// All of them, where their stream is only the rest.
    parts: Vec<Arc<Vec<u8>>>,
    public_end: usize,
}
impl InstalledRecords {
    /// All in one, if they are.
    pub fn whole<'a>(&'a self, streams: &'a [Vec<u8>]) -> Option<&'a [u8]> {
        match &self.parts[..] {
            [] => Some(&streams[self.slot]),
            [all] => Some(all),
            _ => None,
        }
    }

    /// The publics' records, which come first.
    pub fn publics<'a>(&'a self, streams: &'a [Vec<u8>]) -> &'a [u8] {
        let first = self.parts.first().map_or(&streams[self.slot], |first| first);
        &first[..self.public_end]
    }
}

/// Is given the records as soon as they are final, beside the rest of the
/// work: the publics' alone, and later those and the others'.
pub type RecordsReady<'a> = dyn Fn(&bald_par::Par, &[Arc<Vec<u8>>]) + Sync + 'a;

pub struct Streams {
    pub records: Records,
    pub globals: Vec<u8>,
    pub publics: Vec<u8>,
    /// Per module, the global-record offsets of its file-scope S_UDT and
    /// S_CONSTANT records, in the module's order: its global references.
    pub module_refs: Vec<Vec<u32>>,
    /// Whether every name in the globals and publics hashes is ASCII.
    pub names_ascii: bool,
}
/// Whether equal records of `kind` in modules' streams are kept once.
fn shared(kind: u16) -> bool {
    matches!(kind, 0x1107 | 0x1108)
}

/// `global_records` and `scope_free_records` of a module, kept without its
/// stream. Equal ones are found by their hashes alone: XXH3's 128 bits.
pub fn scan(stream: &[u8], size: u32, globals: &[u8]) -> Result<Scan> {
    let mut scan = Scan::default();
    let mut hashes = Vec::new();
    let place = |bytes: &[u8]| -> Result<std::ops::Range<u32>> {
        let start = u32::try_from(bytes.as_ptr().addr() - globals.as_ptr().addr())?;
        Ok(start..start + u32::try_from(bytes.len())?)
    };
    for row in scope_free_records(globals)? {
        let (record, name) = (place(row.record)?, place(row.name)?);
        hashes.push(twox_hash::XxHash3_128::oneshot(row.record));
        scan.scope_free.push(ScannedRecord { record, name, offset: 0, kind: row.kind, bucket: bucket(row.name) });
    }
    for row in global_records(stream, size)? {
        let mut keep = |bytes: &[u8]| -> Result<std::ops::Range<u32>> {
            let start = u32::try_from(scan.bytes.len())?;
            scan.bytes.extend_from_slice(bytes);
            Ok(start..u32::try_from(scan.bytes.len())?)
        };
        // A procedure is named by an S_PROCREF; others are copied.
        let (record, name) = if matches!(row.kind, 0x110f | 0x1110) {
            (0..0, keep(row.name)?)
        } else {
            let record = keep(row.record)?;
            let at = record.start + (row.name.as_ptr().addr() - row.record.as_ptr().addr()) as u32;
            (record, at..at + row.name.len() as u32)
        };
        if shared(row.kind) {
            hashes.push(twox_hash::XxHash3_128::oneshot(row.record));
        }
        let bucket = bucket(row.name);
        scan.selected.push(ScannedRecord { record, name, offset: row.offset, kind: row.kind, bucket });
    }
    scan.hashes = List::new(hashes.len(), |at| hashes[at]);
    Ok(scan)
}

/// Write an S_PUB32 or S_PROCREF record: its fixed bytes, its name, and zeros
/// to the end of `out`.
fn write_named(out: &mut [MaybeUninit<u8>], kind: u16, [flags, offset]: [u32; 2], section: u16, name: &[u8]) {
    let mut head = [0; 14];
    Le::put_at(&mut head, 0, (out.len() - 2) as u16);
    Le::put_at::<u16>(&mut head, 2, kind);
    Le::put_at::<u32>(&mut head, 4, flags);
    Le::put_at::<u32>(&mut head, 8, offset);
    Le::put_at::<u16>(&mut head, 12, section);
    let name = record_name(name);
    let (start, rest) = out.split_at_mut(head.len());
    let (text, padding) = rest.split_at_mut(name.len());
    start.write_copy_of_slice(&head);
    text.write_copy_of_slice(name);
    padding.fill(MaybeUninit::new(0));
}

/// A buffer of `size` bytes, all of which `write` writes, and what that gives.
fn written<T>(size: usize, write: impl FnOnce(&mut [MaybeUninit<u8>]) -> T) -> (Vec<u8>, T) {
    let mut bytes = Vec::with_capacity(size);
    let result = write(&mut bytes.spare_capacity_mut()[..size]);
    // SAFETY: private callers' `write`s place consecutive records from zero to
    // `size`, by the prefix sums that made it, and write each whole.
    unsafe { bytes.set_len(size) };
    (bytes, result)
}

/// Write the publics' records, of `lists`, which start at `bases`.
fn write_publics(
    par: &bald_par::Par,
    lists: &[&[PublicSymbol<'_>]],
    bases: &[u32],
    out: &SharedMut<'_, MaybeUninit<u8>>,
) {
    par.iter(lists).zip(bases).for_each(|(list, &base)| {
        let mut at = base as usize;
        for p in *list {
            let size = named_record_size(p.name);
            // SAFETY: the checked prefix sum of the lists' sizes gives each
            // record an exclusive range.
            let out = unsafe { out.range(at..at + size) };
            write_named(out, 0x110e, [if p.function { 2 } else { 0 }, p.offset], p.section, p.name);
            at += size;
        }
    });
}

/// The publics stream: the hash index of the public symbols in `lists`, whose
/// records start at `bases`, and their order by address.
fn public_index(
    par: &bald_par::Par,
    lists: &[&[PublicSymbol<'_>]],
    bases: &[u32],
    counts: &[usize],
) -> Result<(Vec<u8>, bool)> {
    let laid = || {
        par.iter(lists).zip(bases).map(|(list, &base)| {
            let mut next = base;
            list.iter().map(move |p| {
                let offset = next;
                next += named_record_size(p.name) as u32;
                (p, offset)
            })
        })
    };
    let start = |list: usize| counts[list];
    let entries = runs::collect(laid().map(|run| run.map(|(p, offset)| Hashed::new(p.name, offset))), start);
    let (hash, ascii) = hash_stream_of(par, entries)?;
    let mut addresses =
        runs::collect(laid().map(|run| run.map(|(p, offset)| (p.section, p.offset, p.name, offset))), start);
    let mut psi = vec![0; 28];
    Le::put_at::<u32>(&mut psi, 0, u32::try_from(hash.len())?);
    let size = addresses.len().checked_mul(4).context("PDB address map overflow")?;
    Le::put_at::<u32>(&mut psi, 4, u32::try_from(size)?);
    psi.extend(hash);
    par.sort_unstable(&mut addresses);
    let at = psi.len();
    psi.resize(at + size, 0);
    (par.chunks_mut(&mut psi[at..], 4).zip(&addresses))
        .for_each(|(slot, &(_, _, _, offset))| slot.copy_from_slice(&offset.to_le_bytes()));
    Ok((psi, ascii))
}

/// The stream indexes over `modules`' symbols, and the records of those: all
/// in one, unless `ready` takes them.
#[expect(clippy::too_many_arguments)]
pub fn build(
    par: &bald_par::Par,
    modules: &[Module<'_>],
    linker_publics: &[PublicSymbol<'_>],
    streams: &[Vec<u8>],
    sizes: &[u32],
    (module_globals, scans): (&[Vec<u8>], &[Option<Scan>]),
    ready: Option<&RecordsReady<'_>>,
    phase: &mut dyn FnMut(&str),
) -> Result<Streams> {
    ensure!(sizes.len() == streams.len(), "symbol sizes do not match the module streams");
    ensure!(module_globals.len() == streams.len(), "global-only record lists do not match the module streams");
    // The record stream has no sorting requirement. Its PSI hash and address
    // indexes supply their own required order; the publics keep module order.
    let lists: Vec<&[PublicSymbol<'_>]> =
        modules.iter().map(|module| &module.symbols[..]).chain([linker_publics]).collect();
    let bytes_of = |list: &&[PublicSymbol<'_>]| list.iter().map(|p| named_record_size(p.name)).sum::<usize>();
    let sizes_of: Vec<usize> = par.iter(&lists).map(bytes_of).collect();
    // How many publics, and their records' bytes, come before each list's.
    let (mut counts, mut public_bases) = (vec![0], Vec::with_capacity(lists.len()));
    let mut public_size = 0usize;
    for (list, size) in lists.iter().zip(sizes_of) {
        counts.push(counts[counts.len() - 1] + list.len());
        public_bases.push(u32::try_from(public_size)?);
        public_size = public_size.checked_add(size).context("PDB public stream overflow")?;
    }
    // Every public's offset fits as the last one's does.
    u32::try_from(public_size)?;
    phase("pe-pdb-public-plan");
    // The publics' index needs nothing of the globals: it takes the workers
    // that the narrow parts of laying those out leave idle.
    let mut publics = None;
    let globals = par.in_place_scope(|par, scope| {
        scope.spawn(|par, _| publics = Some(public_index(par, &lists, &public_bases, &counts)));
        global_index(par, (&lists, &public_bases, public_size), streams, sizes, (module_globals, scans), ready, phase)
    });
    let (publics, publics_ascii) = publics.expect("the scope waits for the publics' index")?;
    let (records, globals, module_refs, globals_ascii) = globals?;
    phase("pe-pdb-public-index");
    Ok(Streams {
        records: Records { parts: records, public_end: public_size },
        globals,
        publics,
        module_refs,
        names_ascii: publics_ascii && globals_ascii,
    })
}

/// Every record, the globals' hash index, each module's references to them
/// and whether their names are ASCII.
type Globals = (Vec<Arc<Vec<u8>>>, Vec<u8>, Vec<Vec<u32>>, bool);

fn global_index(
    par: &bald_par::Par,
    (publics, public_bases, public_size): (&[&[PublicSymbol<'_>]], &[u32], usize),
    streams: &[Vec<u8>],
    sizes: &[u32],
    (module_globals, scans): (&[Vec<u8>], &[Option<Scan>]),
    ready: Option<&RecordsReady<'_>>,
    phase: &mut dyn FnMut(&str),
) -> Result<Globals> {
    // The publics' records go ahead of all that the others take to find out.
    let mut parts = Vec::with_capacity(2);
    if let Some(ready) = ready {
        let write = |out: &mut [MaybeUninit<u8>]| write_publics(par, publics, public_bases, &SharedMut::new(out));
        parts.push(Arc::new(written(public_size, write).0));
        ready(par, &parts);
    }
    // Most modules' were found when their streams were built.
    let scans: Vec<Cow<'_, Scan>> = (par.iter(streams).zip(sizes).zip(module_globals).enumerate())
        .map(|(module, ((stream, &size), globals))| {
            Ok(match scans.get(module) {
                Some(Some(scan)) => Cow::Borrowed(scan),
                _ => Cow::Owned(scan(stream, size, globals)?),
            })
        })
        .collect::<Result<_>>()?;
    phase("pe-pdb-global-scan");
    // Type and constant records that repeat an earlier one share its offset.
    let groups = Groups::new(par, scans.iter().map(|scan| &scan.hashes).collect());
    let groups = groups.context("too many PDB symbol records")?;
    phase("pe-pdb-global-dedup");
    // Each module's records that are the first of their kind, in its order:
    // the file-scope ones that its stream omits, then those in it.
    let firsts = |module: usize| {
        let Scan { bytes, selected, scope_free, .. } = &*scans[module];
        let globals = &module_globals[module][..];
        // All of a module's file-scope records are shared, of the others only
        // types and constants.
        let omitted = scope_free.iter().map(move |row| (row, globals, true));
        let rows = omitted.chain(selected.iter().map(move |row| (row, &bytes[..], shared(row.kind))));
        let mut members = groups.of(module, 0);
        rows.filter_map(move |(row, bytes, shared)| {
            let member = shared.then(|| members.next().expect("a hash for each shared record"));
            let group = member.map(|(group, _)| group);
            let kept = member.is_none_or(|(_, first)| first);
            let part = |range: &std::ops::Range<u32>| &bytes[range.start as usize..range.end as usize];
            kept.then(|| (row, part(&row.record), part(&row.name), group))
        })
    };
    let referred = |row: &ScannedRecord| matches!(row.kind, 0x110f | 0x1110);
    // Lay the records out in module order: each module's bytes and records are
    // counted in parallel, prefix sums place the modules, and each module then
    // places its own records in parallel.
    let counted: Vec<Result<(usize, usize)>> = (par.into_iter(0..scans.len()))
        .map(|module| {
            let (mut count, mut bytes) = (0, 0usize);
            for (row, record, name, _) in firsts(module) {
                let size = if referred(row) {
                    u16::try_from(module + 1)?;
                    named_record_size(name)
                } else {
                    record.len()
                };
                count += 1;
                bytes = bytes.checked_add(size).context("PDB symbols size overflow")?;
            }
            Ok((count, bytes))
        })
        .collect();
    let (mut counts, mut bases) = (Vec::with_capacity(counted.len()), Vec::with_capacity(counted.len()));
    let mut total_size = public_size;
    for counted in counted {
        let (count, size) = counted?;
        counts.push(count);
        bases.push(total_size);
        total_size = total_size.checked_add(size).context("PDB symbols size overflow")?;
    }
    u32::try_from(total_size)?;
    let offsets = groups.values(par);
    phase("pe-pdb-global-layout");
    // Offsets are final, so populate one allocation in parallel rather than
    // growing (and faulting in) the large globals stream on one thread. Each
    // byte is written once: zeroed first, the stream took 17 ms more.
    let first = if parts.is_empty() { 0 } else { public_size };
    let write = |out: &mut [MaybeUninit<u8>]| -> Vec<Vec<Hashed<'_>>> {
        let shared = SharedMut::new(out);
        if first == 0 {
            write_publics(par, publics, public_bases, &shared);
        }
        (par.iter(&bases).zip(&counts).enumerate())
            .map(|(module, (&base, &count))| {
                let mut at = base;
                let mut globals = Vec::with_capacity(count);
                for (row, record, name, group) in firsts(module) {
                    let size = if referred(row) { named_record_size(name) } else { record.len() };
                    // SAFETY: the checked prefix sum of the modules' sizes, each
                    // the sum of these, gives every record one disjoint range
                    // within the allocation, after the public-record prefix.
                    let out = unsafe { shared.range(at - first..at - first + size) };
                    if referred(row) {
                        let kind = if row.kind == 0x110f { 0x1127 } else { 0x1125 };
                        write_named(out, kind, [0, row.offset], (module + 1) as u16, name);
                    } else {
                        out.write_copy_of_slice(record);
                    }
                    if let Some(group) = group {
                        offsets.set(group, at as u32);
                    }
                    let (bucket, ascii) = row.bucket;
                    globals.push(Hashed { name, offset: at as u32, bucket, ascii });
                    at += size;
                }
                globals
            })
            .collect()
    };
    let (records, globals) = written(total_size - first, write);
    parts.push(Arc::new(records));
    phase("pe-pdb-global-records");
    // A file-scope record names its first occurrence, which may be another
    // module's: read once every module has placed its own.
    let refs_of = |module: usize| -> Vec<u32> {
        let members = groups.of(module, 0).take(scans[module].scope_free.len());
        members.map(|(group, _)| offsets.get(group)).collect()
    };
    let hand_over = |par: &bald_par::Par| {
        if let Some(ready) = ready {
            ready(par, &parts);
        }
    };
    let (hashed, (module_refs, ())) = par.join(
        |par| hash_stream_of(par, bald_parallel_write::par_flatten(par, globals)),
        |par| par.join(|par| par.into_iter(0..scans.len()).map(refs_of).collect(), hand_over),
    );
    let (globals, globals_ascii) = hashed?;
    phase("pe-pdb-global-index");
    Ok((parts, globals, module_refs, globals_ascii))
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_codeview_types::{record_iter, u16_at, u32_at};
    use bald_pdb_model::{begin_symbol_record, finish_symbol_record};

    fn records(bytes: &[u8]) -> Result<Vec<&[u8]>> {
        record_iter(bytes).collect()
    }

    fn fixture_record<const KIND: u16>(prefix: usize, name: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let start = begin_symbol_record::<KIND>(&mut out);
        out.resize(4 + prefix, 0);
        out.extend_from_slice(name);
        if !name.is_empty() {
            out.push(0);
        }
        finish_symbol_record(&mut out, start).unwrap();
        out
    }

    #[test]
    fn shared_record_allocation_preserves_public_prefix_and_global_offsets() {
        let module = Module {
            name: "public.obj".into(),
            symbols: vec![bald_pdb_model::PublicSymbol { name: b"entry", section: 2, offset: 17, function: true }],
            ..Module::default()
        };
        let udt = fixture_record::<0x1108>(4, b"Type");
        let mut stream = 4u32.to_le_bytes().to_vec();
        stream.extend_from_slice(&udt);
        let size = stream.len() as u32;
        let indexes = bald_test_support_par::par(|par| {
            build(par, &[module], &[], &[stream], &[size], (&[Vec::new()], &[]), None, &mut |_| {})
        })
        .unwrap();
        let output = indexes.records.kinds().concat();
        let output = records(&output).unwrap();
        assert_eq!(output.len(), 2);
        assert_eq!(u16_at(output[0], 2).unwrap(), 0x110e);
        assert_eq!(u32_at(output[0], 4).unwrap(), 2);
        assert_eq!(u32_at(output[0], 8).unwrap(), 17);
        assert_eq!(u16_at(output[0], 12).unwrap(), 2);
        assert_eq!(&output[0][14..], b"entry\0");
        assert_eq!(output[1], udt);
        // The GSI offset is one-based and includes the complete public prefix.
        assert_eq!(u32_at(&indexes.globals, 16).unwrap(), output[0].len() as u32 + 1);
    }

    #[test]
    fn scope_free_records_are_shared_and_referenced_by_every_module() {
        let udt = fixture_record::<0x1108>(4, b"Type");
        let other = fixture_record::<0x1108>(4, b"Other");
        let constant = fixture_record::<0x1107>(6, b"constant");
        let proc = fixture_record::<0x1110>(35, b"procedure");
        let end = fixture_record::<0x0006>(0, b"");
        let mut stream = 4u32.to_le_bytes().to_vec();
        stream.extend_from_slice(&proc);
        stream.extend_from_slice(&end);
        let streams = vec![stream.clone(), stream];
        let sizes: Vec<_> = streams.iter().map(|s| s.len() as u32).collect();
        let globals = vec![[udt.clone(), constant].concat(), [other, udt.clone()].concat()];
        let indexes = bald_test_support_par::par(|par| {
            build(par, &[], &[], &streams, &sizes, (&globals, &[]), None, &mut |_| {})
        })
        .unwrap();
        let output = indexes.records.kinds().concat();
        let output = records(&output).unwrap();
        // Each distinct record appears once; procedures still get references.
        assert_eq!(
            output.iter().map(|r| u16_at(r, 2).unwrap()).collect::<Vec<_>>(),
            [0x1108, 0x1107, 0x1125, 0x1108, 0x1125]
        );
        let offsets: Vec<u32> = output
            .iter()
            .scan(0u32, |at, r| {
                let here = *at;
                *at += r.len() as u32;
                Some(here)
            })
            .collect();
        assert_eq!(indexes.module_refs, [vec![offsets[0], offsets[1]], vec![offsets[3], offsets[0]]]);
        let mixed = [udt.as_slice(), &proc].concat();
        assert!(scope_free_records(&mixed).is_err(), "procedure records must stay in module streams");
    }

    #[test]
    fn data_that_streams_omit_is_shared_and_other_data_is_not() {
        let data = fixture_record::<0x110d>(10, b"data");
        let udt = fixture_record::<0x1108>(4, b"Type");
        let stream = [&4u32.to_le_bytes()[..], &data, &udt].concat();
        let streams = vec![stream.clone(), stream];
        let sizes = [streams[0].len() as u32; 2];
        let globals = vec![data.clone(), [udt.clone(), data.clone()].concat()];
        let indexes = bald_test_support_par::par(|par| {
            build(par, &[], &[], &streams, &sizes, (&globals, &[]), None, &mut |_| {})
        })
        .unwrap();
        let output = indexes.records.kinds().concat();
        let output = records(&output).unwrap();
        // The first module's omitted data, then its stream's data and type;
        // of the second, only its stream's data.
        assert_eq!(output, [&data[..], &data, &udt, &data]);
        assert_eq!(indexes.module_refs, [vec![0], vec![2 * data.len() as u32, 0]]);
    }

    #[test]
    fn parallel_global_scan_preserves_scopes_deduplication_and_module_references() {
        let udt = fixture_record::<0x1108>(4, b"Type");
        let constant = fixture_record::<0x1107>(6, b"constant");
        let local = fixture_record::<0x110c>(10, b"local");
        let global = fixture_record::<0x110d>(10, b"global");
        let proc = fixture_record::<0x1110>(35, b"procedure");
        let local_proc = fixture_record::<0x110f>(35, b"static_procedure");
        let end = fixture_record::<0x0006>(0, b"");
        let mut first = 4u32.to_le_bytes().to_vec();
        for record in [&udt, &udt, &proc, &udt, &local, &global, &end, &local, &constant] {
            first.extend_from_slice(record);
        }
        let mut second = 4u32.to_le_bytes().to_vec();
        for record in [&udt, &constant, &local, &local_proc, &end] {
            second.extend_from_slice(record);
        }
        let streams = vec![first, second];
        let sizes = streams.iter().map(|stream| stream.len() as u32).collect::<Vec<_>>();
        let indexes = bald_test_support_par::par(|par| {
            build(par, &[], &[], &streams, &sizes, (&[Vec::new(), Vec::new()], &[]), None, &mut |_| {})
        })
        .unwrap();
        let output = indexes.records.kinds().concat();
        let output = records(&output).unwrap();
        assert_eq!(
            output.iter().map(|record| u16_at(record, 2).unwrap()).collect::<Vec<_>>(),
            [0x1108, 0x1125, 0x110d, 0x110c, 0x1107, 0x110c, 0x1127]
        );
        assert_eq!(output[0], udt);
        assert_eq!(output[2], global);
        assert_eq!(output[3], local);
        assert_eq!(output[4], constant);
        assert_eq!(u32_at(output[1], 8).unwrap(), (4 + udt.len() * 2) as u32);
        assert_eq!(u16_at(output[1], 12).unwrap(), 1);
        assert_eq!(u32_at(output[6], 8).unwrap(), (4 + udt.len() + constant.len() + local.len()) as u32);
        assert_eq!(u16_at(output[6], 12).unwrap(), 2);
        assert_eq!(u32_at(&indexes.globals, 8).unwrap(), 7 * 8);
        let invalid = vec![4, 0, 0, 0, 2, 0, 6, 0];
        assert!(global_records(&invalid, invalid.len() as u32).is_err());
    }
}

#[test]
fn module_symbol_ranges_must_exist() {
    let stream = vec![4, 0, 0, 0, 0, 0, 0, 0];
    for sizes in [&[][..], &[4, 4][..]] {
        assert!(
            bald_test_support_par::par(|par| build(
                par,
                &[],
                &[],
                std::slice::from_ref(&stream),
                sizes,
                (&[Vec::new()], &[]),
                None,
                &mut |_| {}
            ))
            .is_err()
        );
    }
}
