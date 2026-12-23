mod decoded;
pub mod lazy;
use anyhow::{Context, Result};
use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{SHF_ALLOC, SHT_CREL, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_NOBITS, SHT_REL, SHT_RELA, SHT_SYMTAB};
use bald_error::implementation::message as msg;
use bald_input_storage::LinkStorage;
use bald_par::Par;
use bald_reloc_records::Relocations;
use lazy::{LazyEncoding, LazyRelocations};
use rayon::iter::IndexedParallelIterator;
/// Parsed relocation tables: per-section slices, allocated/note GC capacity,
/// and non-allocated explicit CREL/profile REL tables left encoded
/// (sorted by target; their `relas` slot is empty).
pub struct Parsed<'link> {
    pub relas: RelaTables<'link>,
    pub alloc_rela_count: usize,
    pub lazy: &'link [LazyRelocations<'link>],
    pub allocated_ordered: bool,
}
/// Each section's decoded relocations. Most sections have none (the RELA
/// sections themselves, groups, data), so a four-byte slot per section names
/// one of the few tables instead of every section holding a 16-byte slice.
#[derive(Clone, Copy)]
pub struct RelaTables<'link> {
    /// Per section: 0 for none, else one past its index in `tables`.
    slots: &'link [u32],
    tables: &'link [Relocations<'link>],
    /// Allocated targets' tables are not proved in range yet: section GC's
    /// precompute reads every one of them anyway and proves them there (see
    /// [`Walked::check_deferred`]) before any scan or applier indexes by them.
    deferred: bool,
}
impl<'link> RelaTables<'link> {
    pub const fn empty() -> Self {
        Self { slots: &[], tables: &[], deferred: false }
    }
    /// A cold scanner probe with the original module and exactly one relocation.
    pub fn singleton(storage: &'link LinkStorage, count: usize, section: usize, rela: Rela) -> Self {
        Self::section(storage, count, section, &[rela])
    }
    /// An arena-owned replacement for one section in a cold, temporary module view.
    pub fn section(storage: &'link LinkStorage, count: usize, section: usize, rows: &[Rela]) -> Self {
        storage.with_arena(|arena| {
            let slots = arena.slice(count, 0u32);
            slots[section] = 1;
            let rows = arena.copy_slice(rows);
            let tables = arena.copy_slice(&[Relocations::Full(rows)]);
            Self { slots, tables, deferred: false }
        })
    }
    /// Replace a cold edited section while retaining every other table.
    pub fn replaced(self, storage: &'link LinkStorage, count: usize, section: usize, rows: &[Rela]) -> Self {
        storage.with_arena(|arena| {
            let slots = arena.slice(count, 0u32);
            let tables = self.replace_into(slots, section, arena.copy_slice(rows));
            Self { slots, tables: arena.copy_slice(&tables), deferred: self.deferred }
        })
    }
    #[inline(always)]
    fn replace_into(self, slots: &mut [u32], section: usize, rows: &'link [Rela]) -> Vec<Relocations<'link>> {
        slots[..self.slots.len()].copy_from_slice(self.slots);
        let mut tables = Vec::with_capacity(self.tables.len() + 1);
        tables.extend_from_slice(self.tables);
        slots[section] = tables.len() as u32 + 1;
        tables.push(Relocations::Full(rows));
        tables
    }
    /// Whether allocated targets' tables still need [`Walked::check_deferred`].
    #[inline]
    pub fn deferred_checks(self) -> bool {
        self.deferred
    }
    #[inline]
    pub fn get(self, section: usize) -> &'link Relocations<'link> {
        match self.slots.get(section) {
            Some(&slot) if slot != 0 => &self.tables[slot as usize - 1],
            _ => &Relocations::Full(&[]),
        }
    }
}
/// Consumed by installation. Empty and deferred tables claim a target too.
struct VacantTarget(usize);
impl VacantTarget {
    #[inline(always)]
    fn check(slots: &[u32], target: usize) -> Option<Self> {
        (slots[target] == 0).then_some(Self(target))
    }
}
/// Section tables written into an arena slice bounded by the table count.
/// Its unused tail is never touched.
struct TableBuilder<'link> {
    buf: &'link mut [std::mem::MaybeUninit<Relocations<'link>>],
    len: usize,
}
impl<'link> TableBuilder<'link> {
    /// Set `target`'s table after proving no earlier section installed one.
    fn install(&mut self, slots: &mut [u32], VacantTarget(target): VacantTarget, table: Relocations<'link>) {
        debug_assert_eq!(slots[target], 0);
        self.buf[self.len].write(table);
        self.len += 1;
        slots[target] = self.len as u32;
    }
    fn finish(self) -> &'link [Relocations<'link>] {
        let written = &self.buf[..self.len];
        // SAFETY: `install` initialized every entry below `len`.
        unsafe { written.assume_init_ref() }
    }
}
fn is_relocation_table(sh_type: u32) -> bool {
    matches!(sh_type, SHT_RELA | SHT_CREL | SHT_REL)
}
/// `relocation_tables` counts REL, RELA and CREL headers in the caller's
/// validated section scan, including empty and deferred tables.
pub fn parse<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    name: &str,
    data: &'link [u8],
    sections: &'link [Shdr],
    (symbol_count, symbol_table): (usize, Option<usize>),
    relocation_tables: usize,
) -> Result<Parsed<'link>> {
    parse_impl::<false>(par, storage, name, data, sections, (symbol_count, symbol_table), relocation_tables)
}
#[expect(clippy::too_many_arguments, reason = "the caller's `Par` joins the parser's inputs")]
pub fn parse_with_mode<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    name: &str,
    data: &'link [u8],
    sections: &'link [Shdr],
    (symbol_count, symbol_table): (usize, Option<usize>),
    relocation_tables: usize,
    lld: bool,
) -> Result<Parsed<'link>> {
    if lld {
        parse_impl::<true>(par, storage, name, data, sections, (symbol_count, symbol_table), relocation_tables)
    } else {
        parse_impl::<false>(par, storage, name, data, sections, (symbol_count, symbol_table), relocation_tables)
    }
}
fn parse_impl<'link, const LLD: bool>(
    par: &Par,
    storage: &'link LinkStorage,
    name: &str,
    data: &'link [u8],
    sections: &'link [Shdr],
    (symbol_count, symbol_table): (usize, Option<usize>),
    relocation_tables: usize,
) -> Result<Parsed<'link>> {
    // Map each section to its RELA section so relocation application can
    // find relocations in O(1) per section. Symbol indices are validated
    // up front only for relocations targeting SHF_ALLOC sections: those
    // feed the scan/layout fast paths that index `symbols`/`values` by
    // `rela.sym()` without bounds checks. Non-alloc targets (mostly DWARF
    // relocations on a -g link) are exempt: their consumers
    // (`apply_relocations`, gc's `target_of`, the -r rewriter) each
    // bounds-check per relocation anyway.
    // Written with zeros rather than trusted to be zero: `install` reads a
    // slot before writing it, and reading a fresh page first maps the shared
    // zero page, so the write then copies it and flushes every CPU's TLB.
    let slots: &'link mut [u32] = storage.with_arena(|arena| arena.slice(sections.len(), 0u32));
    let mut tables = TableBuilder {
        buf: if relocation_tables != 0 {
            storage.with_arena(|arena| arena.slice_uninit(relocation_tables))
        } else {
            &mut []
        },
        len: 0,
    };
    let mut alloc_rela_count = 0usize;
    let mut lazy: Vec<LazyRelocations<'link>> = Vec::new();
    let nsyms = symbol_count as u32;
    // With --gc-sections, the GC precompute reads every allocated table
    // right after this and proves it in range on the way (one cold read of
    // the relocations instead of two).
    let defer_allocated = storage.gc_names_enabled();
    let mut deferred_any = false;
    // The normalized ELF header is little-endian. Only these relaxers need
    // ordered records, so other targets retain the vectorized maxima pass.
    let machine = data.get(18..20).map_or(0, |bytes| u16::from_le_bytes([bytes[0], bytes[1]]));
    let mut allocated_ordered = matches!(machine, bald_elf_types::EM_RISCV | bald_elf_types::EM_LOONGARCH);
    // A huge object's allocated tables (a fat-LTO crate's) are checked in
    // parallel once every header is read. A header error is reported only
    // after the earlier tables' checks pass, as a serial pass would.
    let defer = !allocated_ordered && relocation_tables >= 1024;
    let mut deferred: Vec<(Relocations<'link>, bool, u64)> = Vec::new();
    // A transcoded image keeps some tables in its input's form.
    let kind = bald_reloc_wire::image_kind(data);
    let wire_form = |shdr: &Shdr| bald_reloc_wire::form(kind, shdr.sh_type, shdr.sh_entsize);
    let mut header_pass = || -> Result<()> {
        for shdr in sections {
            if !is_relocation_table(shdr.sh_type) {
                continue;
            }
            // Validate before the lazy CREL path too: neither an empty nor
            // a deferred table may bypass its target/symbol-table contract.
            let target = shdr.sh_info as usize;
            let Some(target_header) = sections
                .get(target)
                .filter(|header| target != 0 && !std::ptr::eq(*header, shdr) && !is_relocation_table(header.sh_type))
            else {
                return Err(msg(format!("{name}: relocation section names invalid target section {target}")));
            };
            let graph_source = bald_section_class::gc_source_header(target_header);
            let Some(vacant) = VacantTarget::check(slots, target) else {
                return Err(msg(format!(
                    "{name}: multiple relocation sections for target section {target} are not supported"
                )));
            };
            let link = shdr.sh_link as usize;
            if !(LLD && shdr.sh_type == SHT_RELA)
                && !(symbol_table == Some(link)
                    && sections.get(link).is_some_and(|linked| linked.sh_type == SHT_SYMTAB))
            {
                return Err(msg(format!("{name}: relocation section does not link to the object's symbol table")));
            }
            // A table a transcoded image keeps in its input's form, for a
            // section the loader never maps: decoded when it is applied.
            if let Some(wire) = wire_form(shdr) {
                if target_header.sh_flags & SHF_ALLOC != 0 || target_header.sh_type == SHT_NOBITS {
                    return Err(msg(format!("{name}: input-form relocations for a loaded section")));
                }
                let bytes = bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size)
                    .with_context(|| format!("{name}: bad relocation section"))?;
                let target_bytes = bald_binary_read::slice_u64(data, target_header.sh_offset, target_header.sh_size)
                    .with_context(|| format!("{name}: bad relocated section"))?;
                let count =
                    wire.count(bytes.len()).ok_or_else(|| msg(format!("{name}: truncated relocation table")))?;
                tables.install(slots, vacant, Relocations::Full(&[]));
                // A GC source (a link-order or note section) still has its
                // edges scanned from the decoded rows: size the edge column.
                if graph_source {
                    alloc_rela_count += count;
                }
                if count > 0 {
                    let encoding = LazyEncoding::Wire { bytes, count, wire, machine, target: target_bytes };
                    lazy.push(LazyRelocations::new(storage, target as u32, encoding));
                }
                continue;
            }
            if shdr.sh_type == SHT_REL {
                if storage.lld_input_validation() && target_header.sh_type != SHT_LLVM_CALL_GRAPH_PROFILE {
                    let rows = decoded::implicit(storage, data, shdr, target_header, nsyms, machine)?;
                    if graph_source {
                        alloc_rela_count += rows.len();
                    }
                    allocated_ordered = false;
                    tables.install(slots, vacant, rows);
                    continue;
                }
                // LLVM profiles use raw symbol pairs, decoded by the ordering
                // reader rather than applied to section contents.
                if target_header.sh_type != SHT_LLVM_CALL_GRAPH_PROFILE || target_header.sh_flags & SHF_ALLOC != 0 {
                    return Err(msg(format!("{name}: ELF64 REL relocations are not supported (use RELA or CREL)")));
                }
                if shdr.sh_entsize != 16 {
                    return Err(msg(format!("{name}: invalid call-graph profile REL entry size (expected 16)")));
                }
                let bytes = bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size)
                    .with_context(|| format!("{name}: bad call-graph profile REL section"))?;
                if !(bytes.len().is_multiple_of(16)) {
                    return Err(msg(format!("{name}: truncated profile REL record")));
                };
                tables.install(slots, vacant, Relocations::Full(&[]));
                if !bytes.is_empty() {
                    let Some(nsyms) = std::num::NonZeroU32::new(nsyms) else {
                        return Err(msg(format!("{name}: profile REL has no symbol table entries")));
                    };
                    lazy.push(LazyRelocations::new(storage, target as u32, LazyEncoding::Profile(bytes, nsyms)));
                }
                continue;
            }
            // Whether the arm already proved every symbol index in range.
            let (secrelas, symbols_checked): (Relocations<'link>, bool) = match shdr.sh_type {
                SHT_RELA => {
                    if !LLD && shdr.sh_entsize != size_of::<Rela>() as u64 {
                        let size = shdr.sh_entsize;
                        return Err(msg(format!(
                            "{name}: invalid RELA entry size {size} (expected {})",
                            size_of::<Rela>()
                        )));
                    }
                    let bytes = bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size)
                        .with_context(|| format!("{name}: bad relocation section"))?;
                    let relocations = bald_reloc_records::rela_records(bytes)
                        .ok_or_else(|| msg(format!("{name}: truncated RELA record")))?;
                    (Relocations::Full(relocations), false)
                }
                SHT_CREL => {
                    let bytes = bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size)
                        .with_context(|| format!("{name}: bad CREL section"))?;
                    let invalid = || format!("{name}: invalid CREL relocation table");
                    let table = bald_elf_crel::CrelTable::parse(bytes).with_context(invalid)?;
                    let count = table.count();
                    let elf32 = data.get(bald_elf_types::EI_WIDENED_ELF32) == Some(&bald_elf_types::ELFCLASS32);
                    let (decoded, max_symbol) = if elf32 {
                        decoded::retained32(storage, bytes)
                    } else if table.explicit().is_none() {
                        table
                            .decode()
                            .and_then(|rows| decoded::addends(storage, data, target_header, machine, LLD, rows))
                    } else if count > 0 && !graph_source {
                        // Only explicit CREL is independent of the target's bytes.
                        tables.install(slots, vacant, Relocations::Full(&[]));
                        lazy.push(LazyRelocations::new(storage, target as u32, LazyEncoding::Crel(table)));
                        continue;
                    } else {
                        decoded::retained(storage, table)
                    }
                    .with_context(invalid)?;
                    if count > 0 && max_symbol >= nsyms && target_header.sh_flags & SHF_ALLOC != 0 {
                        return Err(msg(format!(
                            "{name}: relocation references symbol {} but the table has {}",
                            decoded.iter().find(|r| r.sym() >= nsyms).map_or(max_symbol, |record| record.sym()),
                            nsyms
                        )));
                    }
                    (decoded, true)
                }
                _ => continue,
            };
            if target_header.sh_flags & SHF_ALLOC != 0 && defer_allocated && !allocated_ordered {
                deferred_any = true;
            } else if target_header.sh_flags & SHF_ALLOC != 0 {
                // Allocated targets' offsets are proved here, once, so the
                // relocation scans and appliers can index by them unchecked.
                // A branch-free pass of maxima vectorizes; only a failure
                // searches for the culprit.
                let size = target_header.sh_size;
                if defer {
                    deferred.push((secrelas, symbols_checked, size));
                } else if allocated_ordered {
                    let (symbol, offset, _, ordered) =
                        secrelas.iter().fold((0, 0, 0, true), |(symbol, offset, previous, ordered), r| {
                            (
                                r.sym().max(symbol),
                                offset.max(r.r_offset),
                                r.r_offset,
                                ordered & (previous <= r.r_offset),
                            )
                        });
                    allocated_ordered = ordered;
                    check_allocated(name, nsyms, secrelas, symbols_checked, size, (symbol, offset))?;
                } else {
                    check_allocated(name, nsyms, secrelas, symbols_checked, size, Walked::scan(&secrelas, |_| {}).1)?;
                }
            }
            if graph_source {
                alloc_rela_count += secrelas.len();
            }
            tables.install(slots, vacant, secrelas);
        }
        Ok(())
    };
    let pass = if relocation_tables != 0 { header_pass() } else { Ok(()) };
    let total: usize = deferred.iter().map(|(table, _, _)| table.len()).sum();
    let check = |&(table, checked, size): &(Relocations<'link>, bool, u64)| {
        check_allocated(name, nsyms, table, checked, size, Walked::scan(&table, |_| {}).1)
    };
    let first_bad = if total >= 1 << 16 && rayon::current_num_threads() > 1 {
        par.iter(&deferred).with_min_len(64).position_first(|table| check(table).is_err())
    } else {
        deferred.iter().position(|table| check(table).is_err())
    };
    if let Some(index) = first_bad {
        check(&deferred[index])?;
    }
    pass?;
    lazy.sort_unstable_by_key(|table| table.target());
    let lazy: &'link [LazyRelocations<'link>] = if lazy.is_empty() { &[] } else { storage.retain_no_drop_slice(lazy) };
    let tables = tables.finish();
    let relas = RelaTables { slots, tables, deferred: deferred_any };
    Ok(Parsed { relas, alloc_rela_count, lazy, allocated_ordered })
}

/// The maxima and the original table used for an exact error on failure.
pub struct Walked<'a>(&'a Relocations<'a>, (u32, u64));

impl<'a> Walked<'a> {
    #[inline]
    pub fn scan(table: &'a Relocations<'a>, mut visit: impl FnMut(Rela)) -> Self {
        let maxima = table
            .iter()
            .inspect(|&r| visit(r))
            .fold((0, 0), |(symbol, offset), r| (r.sym().max(symbol), offset.max(r.r_offset)));
        Self(table, maxima)
    }

    /// A table that the caller has walked, with the largest symbol index and
    /// offset that it met.
    #[inline]
    pub fn scanned(table: &'a Relocations<'a>, maxima: (u32, u64)) -> Self {
        Self(table, maxima)
    }

    pub fn check_deferred(self, name: &str, nsyms: usize, size: u64) -> Result<()> {
        check_allocated(name, u32::try_from(nsyms).unwrap_or(u32::MAX), *self.0, false, size, self.1)
    }
}

/// Prove every deferred allocated table of an object, for readers that do
/// not walk them (a GC precompute served from the relink cache).
pub fn check_all_deferred(name: &str, nsyms: usize, sections: &[Shdr], relas: RelaTables<'_>) -> Result<()> {
    if !relas.deferred {
        return Ok(());
    }
    for (index, header) in sections.iter().enumerate() {
        let table = *relas.get(index);
        if header.sh_flags & SHF_ALLOC != 0 && !table.is_empty() {
            Walked::scan(&table, |_| {}).check_deferred(name, nsyms, header.sh_size)?;
        }
    }
    Ok(())
}

/// Prove an allocated target's offsets (and, unless already checked, its
/// symbol indices) in range, so the scans and appliers can index unchecked.
/// Only a failure searches for the culprit.
fn check_allocated(
    name: &str,
    nsyms: u32,
    table: Relocations<'_>,
    symbols_checked: bool,
    size: u64,
    (max_symbol, max_offset): (u32, u64),
) -> Result<()> {
    if ((!symbols_checked && max_symbol >= nsyms) || max_offset > size)
        && let Some(bad) = table.iter().find(|r| (!symbols_checked && r.sym() >= nsyms) || r.r_offset > size)
    {
        let offset = bad.r_offset;
        if offset > size {
            return Err(msg(format!("{name}: relocation offset {offset:#x} is outside its {size}-byte section")));
        }
        return Err(msg(format!("{name}: relocation references symbol {} but the table has {}", bad.sym(), nsyms)));
    }
    Ok(())
}
