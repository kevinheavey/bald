//! Merge GOT demands while retaining the target's IFUNC resolver policy.
use bald_elf_types::Arch;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::GotTable;
use bald_input_types::{FileId, FileRef, GlobalId, SectionRelocationId};
use bald_iplt_table::IpltTable;
use bald_resolve_types::Resolution;

pub fn merge(
    got: &mut GotTable,
    entries: &[GotEntry],
    deferred: bool,
    (files, resolution, flags, iplt): (&[FileRef<'_>], &Resolution<'_>, &[u8], &IpltTable),
    (arch, lld, pic, canonical, has_ifuncs): (Arch, bool, bool, bool, bool),
    imported: impl Fn(GlobalId) -> bool,
) -> anyhow::Result<()> {
    let retain = |target| {
        super::retain_got_address((files, flags, iplt), target, (arch, lld, pic, canonical), has_ifuncs, &imported)
    };
    if deferred
        && got.extend_global_targets(
            entries.iter().map(|entry| {
                let GotEntry::Addr(GotTarget::Global(global)) = *entry else { unreachable!() };
                global
            }),
            |global| retain(GotTarget::Global(global)),
        )
    {
        return Ok(());
    }
    if got.extend_global_addresses(entries, |id| flags[id.index()] & bald_reloc_scan::GF_IFUNC == 0) {
        return Ok(());
    }
    add_each(got, entries, (files, resolution), retain)
}

/// Enter what every file of the link asks for, in the order of the files.
pub fn merge_files(
    got: &mut GotTable,
    scans: &[bald_reloc_scan::ScanResult],
    tables: (&[FileRef<'_>], &Resolution<'_>, &[u8], &IpltTable),
    policy: (Arch, bool, bool, bool, bool),
    imported: impl Fn(GlobalId) -> bool,
) -> anyhow::Result<()> {
    for scan in scans {
        if !scan.got.is_empty() {
            merge(got, &scan.got, scan.deferred_global_addresses, tables, policy, &imported)?;
        }
    }
    Ok(())
}

/// Enter each demand in turn, apart from those whose address is in an IFUNC's own slot.
fn add_each(
    got: &mut GotTable,
    entries: &[GotEntry],
    (files, resolution): (&[FileRef<'_>], &Resolution<'_>),
    retain: impl Fn(GotTarget) -> bool,
) -> anyhow::Result<()> {
    for &key in entries {
        let dropped = matches!(key, GotEntry::Addr(target) if !retain(target));
        if dropped {
            continue;
        }
        if let GotEntry::AddrAt(file, site) | GotEntry::DtpOffAt(file, site) | GotEntry::TpOffAt(file, site) = key {
            add_site(got, (files, resolution), key, file, site)?;
        } else {
            got.add(key);
        }
    }
    Ok(())
}

/// Enter a slot whose value has the addend of one relocation.
fn add_site(
    got: &mut GotTable,
    (files, resolution): (&[FileRef<'_>], &Resolution<'_>),
    key: GotEntry,
    file: FileId,
    site: SectionRelocationId,
) -> anyhow::Result<()> {
    let object = &files[file.index()];
    let relocation = object.relas_for(site.section().index())?.at(site.relocation().index());
    let symbol = bald_input_types::SymbolId::from_u32(relocation.sym());
    let target = if symbol.index() < object.first_global {
        GotTarget::Local(file, symbol)
    } else {
        GotTarget::Global(resolution.file_globals[file.index()][symbol.index() - object.first_global])
    };
    if matches!(key, GotEntry::DtpOffAt(..)) {
        got.add_dtpoff_at(key, target, relocation.r_addend);
    } else if matches!(key, GotEntry::TpOffAt(..)) {
        got.add_tpoff_at(key, target, relocation.r_addend);
    } else {
        got.add_address_at(key, target, relocation.r_addend);
    }
    Ok(())
}

/// GOT demands across files before one merge is worth all workers: a Rust
/// debug link has two million, as rustc's `-Z plt=no` sends every call to
/// another crate through the GOT.
const PARALLEL_DEMANDS: usize = 1 << 18;

/// Every file's demands at once, when each is a plain global address the
/// dense table holds (what [`merge`]'s first fast path takes file by file).
/// Each global's slot goes to its first demand in file order, as the serial
/// merge would place it. Returns false, changing nothing, otherwise.
pub fn merge_all_global_addresses(
    par: &bald_par::Par,
    got: &mut GotTable,
    tables: &[&[GotEntry]],
    flags: &[u8],
) -> bool {
    if tables.iter().map(|table| table.len()).sum::<usize>() < PARALLEL_DEMANDS || tables.len() >= 1 << 31 {
        return false;
    }
    merge_all_global_addresses_in(par, got, tables, flags)
}

/// A batch of ordinary global addresses indexed by both the slot and flag tables.
struct PlainTables<'a>(&'a [&'a [GotEntry]]);

impl<'a> PlainTables<'a> {
    fn check(par: &bald_par::Par, tables: &'a [&'a [GotEntry]], globals: usize, flags: &[u8]) -> Option<Self> {
        use rayon::prelude::*;
        let limit = globals.min(flags.len());
        let plain = |entry: &GotEntry| {
            matches!(entry, GotEntry::Addr(GotTarget::Global(global))
                if global.index() < limit && flags[global.index()] & bald_reloc_scan::GF_IFUNC == 0)
        };
        par.iter(tables).all(|table| table.len() < 1 << 32 && table.iter().all(plain)).then_some(Self(tables))
    }

    fn iter(
        &self,
        par: &bald_par::Par,
    ) -> impl rayon::iter::IndexedParallelIterator<Item = impl Iterator<Item = GlobalId> + Send> {
        use rayon::prelude::*;
        par.iter(self.0).map(|table| {
            table.iter().map(|entry| {
                let GotEntry::Addr(GotTarget::Global(global)) = entry else { unreachable!("validated global address") };
                *global
            })
        })
    }
}

fn merge_all_global_addresses_in(
    par: &bald_par::Par,
    got: &mut GotTable,
    tables: &[&[GotEntry]],
    flags: &[u8],
) -> bool {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    let word = got.word;
    let Some((slots, entries, size)) = got.dense_global_parts() else { return false };
    let Some(plain) = PlainTables::check(par, tables, slots.len(), flags) else { return false };
    // Each unset global's first demand, as (file, position); then its slot.
    let point = |file: usize, position: usize| ((file as u64) << 32) | position as u64;
    let first: Vec<AtomicU64> = par.iter(&*slots).map(|&slot| AtomicU64::new(slot.word())).collect();
    let taken: Vec<bool> = par.iter(&*slots).map(|&slot| slot.occupied()).collect();
    plain.iter(par).enumerate().for_each(|(file, table)| {
        for (position, entry) in table.enumerate() {
            let index = entry.index();
            let here = point(file, position);
            if !taken[index] && here < first[index].load(Relaxed) {
                first[index].fetch_min(here, Relaxed);
            }
        }
    });
    let owns = |file: usize, position: usize, entry: GlobalId| {
        let index = entry.index();
        !taken[index] && first[index].load(Relaxed) == point(file, position)
    };
    let counts: Vec<usize> = (plain.iter(par).enumerate())
        .map(|(file, table)| table.enumerate().filter(|&(position, entry)| owns(file, position, entry)).count())
        .collect();
    let base = entries.len();
    let total: usize = counts.iter().sum();
    entries.resize(base + total, (GotEntry::TlsLdIndex, 0));
    let start = *size;
    // Each file's new entries, in their own slice of `entries`.
    let mut parts = Vec::with_capacity(tables.len());
    let mut rest = &mut entries[base..];
    let mut next = 0u64;
    for &count in &counts {
        let (part, tail) = rest.split_at_mut(count);
        parts.push((part, start + next * word));
        next += count as u64;
        rest = tail;
    }
    // Every file fills its own entries; `owns` still reads `first` here.
    par.into_iter(parts).zip(plain.iter(par).enumerate()).for_each(|((part, mut offset), (file, table))| {
        let mut out = part.iter_mut();
        for (position, entry) in table.enumerate() {
            if owns(file, position, entry) {
                *out.next().expect("counted") = (GotEntry::Addr(GotTarget::Global(entry)), offset);
                offset += word;
            }
        }
    });
    // Then each new slot's offset replaces its global's first demand.
    par.iter(&entries[base..]).for_each(|(entry, offset)| {
        let GotEntry::Addr(GotTarget::Global(global)) = entry else { unreachable!("only global addresses emitted") };
        first[global.index()].store(*offset, Relaxed);
    });
    par.iter_mut(&mut *slots)
        .zip(par.iter(&first))
        .for_each(|(slot, value)| *slot = bald_got_types::AddressSlot::from_word(value.load(Relaxed)));
    *size = start + total as u64 * word;
    true
}

#[test]
fn plain_tables_require_ordinary_addresses_in_both_tables() {
    bald_test_support_par::par(|par| {
        let global = GotEntry::Addr(GotTarget::Global(GlobalId::from_u32(1)));
        let tables: &[&[GotEntry]] = &[&[global]];
        assert!(PlainTables::check(par, tables, 2, &[0; 2]).is_some());
        assert!(PlainTables::check(par, tables, 1, &[0; 2]).is_none());
        assert!(PlainTables::check(par, tables, 2, &[0]).is_none());
        assert!(PlainTables::check(par, tables, 2, &[0, bald_reloc_scan::GF_IFUNC]).is_none());
        assert!(PlainTables::check(par, &[&[GotEntry::TlsLdIndex]], 2, &[0; 2]).is_none());
    });
}
