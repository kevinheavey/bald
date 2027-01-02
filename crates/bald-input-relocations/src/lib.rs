use bald_input_relocation_rows as decoded;
use std::mem::MaybeUninit;
mod short;
use bald_input_relocation_rows::short::ShortRows;
pub mod lazy;
#[cfg(test)]
mod short_tests;
use anyhow::{Context, Result};
use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{
    SHF_ALLOC, SHT_CREL, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_NOBITS, SHT_NULL, SHT_REL, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
    SHT_SYMTAB_SHNDX,
};
use bald_error::implementation::message as msg;
use bald_input_storage::LinkStorage;
use bald_par::Par;
use bald_reloc_records::bounds::{Walked, check_allocated};
use bald_reloc_records::{CompactRela, Relocations};
use lazy::{LazyEncoding, LazyRelocations};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
type Pending<'link> = (Relocations<'link>, bool, u64);
/// Parsed relocation tables: per-section slices, allocated/note GC capacity,
/// and non-allocated explicit CREL/profile REL tables left encoded
/// (sorted by target; their `relas` slot is empty).
pub struct Parsed<'link> {
    pub relas: RelaTables<'link>,
    pub alloc_rela_count: usize,
    pub lazy: &'link [LazyRelocations<'link>],
    pub allocated_ordered: bool,
}
/// Each section has one slot. Zero means no relocation section. A positive
/// index up to `tables.len()` names an individually stored table (one based).
/// Short ranges begin above every such index. They address a file-wide
/// array of decoded compact rows.
#[derive(Clone, Copy)]
pub struct RelaTables<'link> {
    slots: &'link [u32],
    tables: &'link [Relocations<'link>],
    /// Allocated targets still need the bounds check in [`Walked::check_deferred`]
    /// when the GC precompute walks their rows.
    deferred: bool,
    compact: &'link [CompactRela],
}

// A nonzero eight-bit row count and a 24-bit start.
const LENGTH_SHIFT: u32 = 24;
const FIRST_RANGE: usize = 1 << LENGTH_SHIFT;

/// Cold views of one section after another, which share their slots: one table
/// of zeros around a one, of which each view starts where its section needs it.
#[derive(Default)]
pub struct OneSection<'link>(&'link [u32]);
impl<'link> OneSection<'link> {
    /// The tables of an object of which only `section` has relocations.
    pub fn tables(&mut self, storage: &'link LinkStorage, section: usize) -> RelaTables<'link> {
        if self.0.len() <= 2 * section {
            let middle = section.next_power_of_two();
            self.0 = storage.with_arena(|arena| {
                let slots = arena.slice(2 * middle + 1, 0u32);
                slots[middle] = 1;
                slots
            });
        }
        RelaTables {
            slots: &self.0[self.0.len() / 2 - section..],
            tables: &[Relocations::Full(&[])],
            ..RelaTables::empty()
        }
    }
}
impl<'link> RelaTables<'link> {
    pub const fn empty() -> Self {
        Self { compact: &[], slots: &[], tables: &[], deferred: false }
    }
    /// A cold scanner probe's tables, from the caller's own storage.
    pub const fn probe(slots: &'link [u32], tables: &'link [Relocations<'link>]) -> Self {
        Self { slots, tables, ..Self::empty() }
    }
    /// An arena-owned replacement for one section in a cold, temporary module view.
    /// There can be one for each section, so views share their slots as
    /// [`OneSection`]'s do, in a table for each power of two.
    pub fn section(storage: &'link LinkStorage, section: usize, rows: &[Rela]) -> Self {
        static SLOTS: [bald_par::Once<Vec<u32>>; usize::BITS as usize] =
            [const { bald_par::Once::new() }; usize::BITS as usize];
        let middle = section.next_power_of_two();
        let slots = SLOTS[middle.trailing_zeros() as usize].get_or_init(|| {
            let mut slots = vec![0; 2 * middle + 1];
            slots[middle] = 1;
            slots
        });
        let tables = storage.with_arena(|arena| {
            let rows = arena.copy_slice(rows);
            arena.copy_slice(&[Relocations::Full(rows)])
        });
        Self { slots: &slots[middle - section..], tables, ..Self::empty() }
    }
    /// This cold view, made with [`OneSection`], with other rows.
    pub fn with_rows(self, storage: &'link LinkStorage, rows: Relocations<'link>) -> Self {
        Self { tables: storage.with_arena(|arena| arena.copy_slice(&[rows])), ..self }
    }
    /// Replace a cold edited section while retaining every other table.
    pub fn replaced(self, storage: &'link LinkStorage, count: usize, section: usize, rows: &[Rela]) -> Self {
        storage.with_arena(|arena| {
            let slots = arena.slice(count, 0u32);
            // Rebuild a plain directory on the cold edit path. Repeated edits
            // cannot grow the index space into the encodings of short ranges.
            let mut tables = Vec::new();
            for (i, &slot) in self.slots.iter().enumerate() {
                if slot != 0 && i != section {
                    tables.push(self.get(i));
                    slots[i] = tables.len() as u32;
                }
            }
            tables.push(Relocations::Full(arena.copy_slice(rows)));
            slots[section] = tables.len() as u32;
            Self { slots, tables: arena.copy_slice(&tables), deferred: self.deferred, ..Self::empty() }
        })
    }
    /// Whether allocated targets' tables still need [`Walked::check_deferred`].
    #[inline]
    pub fn deferred_checks(self) -> bool {
        self.deferred
    }
    /// Return a view into the original storage without decoding any row.
    #[inline(always)]
    pub fn get(&self, section: usize) -> Relocations<'link> {
        let slot = self.slots.get(section).copied().unwrap_or(0);
        if slot == 0 {
            return Relocations::Full(&[]);
        }
        if slot as usize <= self.tables.len() {
            return self.tables[slot as usize - 1];
        }
        let start = slot as usize & (FIRST_RANGE - 1);
        let count = (slot >> LENGTH_SHIFT) as usize;
        Relocations::Compact(&self.compact[start..start + count])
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
/// Store the table of `target` after proving that no earlier section stored
/// one. Empty and deferred tables still need a directory entry.
#[inline(always)]
fn install<'link>(
    tables: &mut [MaybeUninit<Relocations<'link>>],
    stored: &mut usize,
    slots: &mut [u32],
    VacantTarget(target): VacantTarget,
    table: Relocations<'link>,
) {
    debug_assert_eq!(slots[target], 0);
    tables[*stored].write(table);
    *stored += 1;
    slots[target] = *stored as u32;
}
/// What the pass over the section headers reads.
#[derive(Clone, Copy)]
struct Inputs<'a, 'link> {
    storage: &'link LinkStorage,
    name: &'a str,
    data: &'link [u8],
    sections: &'link [Shdr],
    symbols: u32,
    symbol_table: Option<usize>,
    machine: u16,
    /// A transcoded image keeps some tables in its input's form.
    image: Option<(bool, bool)>,
    /// With --gc-sections, the GC precompute reads every allocated table
    /// right after this and proves it in range on the way (one cold read of
    /// the relocations instead of two).
    defer_allocated: bool,
    /// A huge object's allocated tables (a fat-LTO crate's) are checked in
    /// parallel once every header is read. A header error is reported only
    /// after the earlier tables' checks pass, as a serial pass would.
    defer: bool,
}
/// What it finds, besides the tables themselves. The counters stay in registers,
/// so they are apart from the vectors.
struct Found {
    /// How many tables are stored.
    stored: usize,
    alloc_rela_count: usize,
    allocated_ordered: bool,
}
/// Tables that are read or checked later.
struct Later<'link> {
    ranges: bool,
    short: ShortRows,
    deferred_any: bool,
    lazy: Vec<LazyRelocations<'link>>,
    /// Whether the symbols are checked already, and the size of the target.
    deferred: Vec<Pending<'link>>,
    /// The last section that [`repeats_symbol_table`] accepted. Every relocation section can link to it.
    repeated: Option<usize>,
}
/// Whether a linker writes a section of this type itself, so that no relocation can apply to it.
fn is_table(sh_type: u32) -> bool {
    is_relocation_table(sh_type) || matches!(sh_type, SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_SYMTAB_SHNDX)
}
fn is_relocation_table(sh_type: u32) -> bool {
    matches!(sh_type, SHT_RELA | SHT_CREL | SHT_REL)
}
/// Whether section `link` is a second symbol table with the same symbols as
/// the object's own, so that an index into one names the same symbol in the
/// other. GNU ld reads the table that the relocations link to.
#[cold]
fn repeats_symbol_table(data: &[u8], sections: &[Shdr], symbol_table: Option<usize>, link: usize) -> bool {
    let own = symbol_table.and_then(|own| sections.get(own));
    let (Some(own), Some(other)) = (own, sections.get(link)) else { return false };
    let symbols = |table: &Shdr| bald_binary_read::slice_u64(data, table.sh_offset, table.sh_size);
    own.sh_type == SHT_SYMTAB
        && other.sh_type == SHT_SYMTAB
        && own.sh_link == other.sh_link
        && own.sh_entsize == other.sh_entsize
        && symbols(own).is_some_and(|own| symbols(other) == Some(own))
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
/// Read the tables that the section headers name, in the order of the headers.
#[inline(always)]
fn read_headers<'link, const LLD: bool>(
    inputs: Inputs<'_, 'link>,
    slots: &mut [u32],
    tables: &mut [MaybeUninit<Relocations<'link>>],
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<()> {
    for shdr in inputs.sections {
        if is_relocation_table(shdr.sh_type) {
            read_table::<LLD>(inputs, shdr, slots, tables, found, later)?;
        }
    }
    Ok(())
}
/// A table and the section that it relocates.
#[derive(Clone, Copy)]
struct Table<'link> {
    header: &'link Shdr,
    target: usize,
    target_header: &'link Shdr,
    /// The garbage collector scans the edges of the target.
    graph_source: bool,
}
/// Validate a header and store its table.
#[inline(always)]
fn read_table<'link, const LLD: bool>(
    inputs: Inputs<'_, 'link>,
    shdr: &'link Shdr,
    slots: &mut [u32],
    tables: &mut [MaybeUninit<Relocations<'link>>],
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<()> {
    let Inputs { name, sections, symbol_table, image, .. } = inputs;
    // Validate before the lazy CREL path too: neither an empty nor
    // a deferred table may bypass its target/symbol-table contract.
    let target = shdr.sh_info as usize;
    let Some(target_header) = sections.get(target).filter(|header| target != 0 && !is_table(header.sh_type)) else {
        return Err(msg(format!("{name}: relocation section names invalid target section {target}")));
    };
    let graph_source = bald_section_class::gc_source_header(target_header);
    let Some(vacant) = VacantTarget::check(slots, target) else {
        return Err(msg(format!("{name}: multiple relocation sections for target section {target} are not supported")));
    };
    let link = shdr.sh_link as usize;
    if !(LLD && shdr.sh_type == SHT_RELA) && symbol_table != Some(link) && later.repeated != Some(link) {
        if !repeats_symbol_table(inputs.data, sections, symbol_table, link) {
            return Err(msg(format!("{name}: relocation section does not link to the object's symbol table")));
        }
        later.repeated = Some(link);
    }
    let table = Table { header: shdr, target, target_header, graph_source };
    // A table a transcoded image keeps in its input's form, for a
    // section the loader never maps: decoded when it is applied.
    let rows = if let Some(image) = image
        && let Some(wire) = bald_reloc_wire::form(image, shdr.sh_type, shdr.sh_entsize)
    {
        wire_table(inputs, table, wire, found, later)?
    } else if shdr.sh_type == SHT_REL {
        implicit_table(inputs, table, found, later)?
    } else if shdr.sh_type == SHT_RELA {
        rela_table::<LLD>(inputs, table, found, later)?
    } else if let Some(slot) = short::read(inputs, table, found, later) {
        slots[vacant.0] = slot;
        return Ok(());
    } else {
        crel_table::<LLD>(inputs, table, found, later)?
    };
    install(tables, &mut found.stored, slots, vacant, rows);
    Ok(())
}
/// Keep a table in its input's form.
#[inline(always)]
fn wire_table<'link>(
    inputs: Inputs<'_, 'link>,
    table: Table<'link>,
    wire: bald_reloc_wire::Wire,
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<Relocations<'link>> {
    let Inputs { storage, name, data, machine, .. } = inputs;
    let Table { header, target, target_header, graph_source } = table;
    if target_header.sh_flags & SHF_ALLOC != 0 || target_header.sh_type == SHT_NOBITS {
        return Err(msg(format!("{name}: input-form relocations for a loaded section")));
    }
    let bytes = bald_binary_read::slice_u64(data, header.sh_offset, header.sh_size)
        .with_context(|| format!("{name}: bad relocation section"))?;
    let target_bytes = bald_binary_read::slice_u64(data, target_header.sh_offset, target_header.sh_size)
        .with_context(|| format!("{name}: bad relocated section"))?;
    let count = wire.count(bytes.len()).ok_or_else(|| msg(format!("{name}: truncated relocation table")))?;
    // A GC source (a link-order or note section) still has its
    // edges scanned from the decoded rows: size the edge column.
    if graph_source {
        found.alloc_rela_count += count;
    }
    if count > 0 {
        let encoding = LazyEncoding::Wire { bytes, count, wire, machine, target: target_bytes };
        later.lazy.push(LazyRelocations::new(storage, target as u32, encoding));
    }
    Ok(Relocations::Full(&[]))
}
/// Read a REL table: the addends are in the contents of the section, or it is an LLVM profile.
#[inline(always)]
fn implicit_table<'link>(
    inputs: Inputs<'_, 'link>,
    table: Table<'link>,
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<Relocations<'link>> {
    let Inputs { storage, name, data, symbols, machine, .. } = inputs;
    let Table { header, target, target_header, graph_source } = table;
    if storage.lld_input_validation() && target_header.sh_type != SHT_LLVM_CALL_GRAPH_PROFILE {
        let rows = decoded::implicit(storage, data, header, target_header, symbols, machine)?;
        if graph_source {
            found.alloc_rela_count += rows.len();
        }
        found.allocated_ordered = false;
        return Ok(rows);
    }
    // LLVM profiles use raw symbol pairs, decoded by the ordering
    // reader rather than applied to section contents.
    if target_header.sh_type != SHT_LLVM_CALL_GRAPH_PROFILE || target_header.sh_flags & SHF_ALLOC != 0 {
        return Err(msg(format!("{name}: ELF64 REL relocations are not supported (use RELA or CREL)")));
    }
    if header.sh_entsize != 16 {
        return Err(msg(format!("{name}: invalid call-graph profile REL entry size (expected 16)")));
    }
    let bytes = bald_binary_read::slice_u64(data, header.sh_offset, header.sh_size)
        .with_context(|| format!("{name}: bad call-graph profile REL section"))?;
    if !bytes.len().is_multiple_of(16) {
        return Err(msg(format!("{name}: truncated profile REL record")));
    }
    if !bytes.is_empty() {
        let Some(symbols) = std::num::NonZeroU32::new(symbols) else {
            return Err(msg(format!("{name}: profile REL has no symbol table entries")));
        };
        later.lazy.push(LazyRelocations::new(storage, target as u32, LazyEncoding::Profile(bytes, symbols)));
    }
    Ok(Relocations::Full(&[]))
}
/// Read a RELA table, whose rows are used as they are in the file.
#[inline(always)]
fn rela_table<'link, const LLD: bool>(
    inputs: Inputs<'_, 'link>,
    table: Table<'link>,
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<Relocations<'link>> {
    let Inputs { name, data, .. } = inputs;
    let Table { header, .. } = table;
    if !LLD && header.sh_entsize != size_of::<Rela>() as u64 {
        let size = header.sh_entsize;
        return Err(msg(format!("{name}: invalid RELA entry size {size} (expected {})", size_of::<Rela>())));
    }
    let bytes = bald_binary_read::slice_u64(data, header.sh_offset, header.sh_size)
        .with_context(|| format!("{name}: bad relocation section"))?;
    let rows = bald_reloc_records::rela_records(bytes).ok_or_else(|| msg(format!("{name}: truncated RELA record")))?;
    let rows = Relocations::Full(rows);
    check_table(inputs, table, rows, false, found, later)?;
    Ok(rows)
}
/// Decode a CREL table, or keep it for later.
#[inline(always)]
fn crel_table<'link, const LLD: bool>(
    inputs: Inputs<'_, 'link>,
    table: Table<'link>,
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<Relocations<'link>> {
    let Inputs { storage, name, data, symbols, machine, .. } = inputs;
    let Table { header, target, target_header, graph_source } = table;
    let bytes = bald_binary_read::slice_u64(data, header.sh_offset, header.sh_size)
        .with_context(|| format!("{name}: bad CREL section"))?;
    let invalid = || format!("{name}: invalid CREL relocation table");
    let crel = bald_elf_crel::CrelTable::parse(bytes).with_context(invalid)?;
    let count = crel.count();
    let elf32 = data.get(bald_elf_types::EI_WIDENED_ELF32) == Some(&bald_elf_types::ELFCLASS32);
    if !elf32 && crel.explicit().is_some() && count > 0 && !graph_source {
        // Only explicit CREL is independent of the target's bytes.
        later.lazy.push(LazyRelocations::new(storage, target as u32, LazyEncoding::Crel(crel)));
        return Ok(Relocations::Full(&[]));
    }
    let (rows, max_symbol, offset) = if elf32 {
        decoded::retained32(storage, bytes).map(|(r, m)| (r, m, None))
    } else if crel.explicit().is_none() {
        crel.decode()
            .and_then(|rows| decoded::addends(storage, data, target_header, machine, LLD, rows))
            .map(|(r, m)| (r, m, None))
    } else {
        decoded::retained(storage, crel).map(|(r, m, o)| (r, m, Some(o)))
    }
    .with_context(invalid)?;
    if count > 0 && max_symbol >= symbols && target_header.sh_flags & SHF_ALLOC != 0 {
        return Err(msg(format!(
            "{name}: relocation references symbol {} but the table has {}",
            rows.iter().find(|r| r.sym() >= symbols).map_or(max_symbol, |record| record.sym()),
            symbols
        )));
    }
    // The decoder already proved every symbol index in range.
    if offset.is_some_and(|o| o <= target_header.sh_size) && !found.allocated_ordered {
        found.alloc_rela_count += usize::from(graph_source) * rows.len();
    } else {
        check_table(inputs, table, rows, true, found, later)?;
    }
    Ok(rows)
}
/// Prove that the rows of an allocated target lie inside it, or leave that for later, and count the rows for the GC.
#[inline(always)]
fn check_table<'link>(
    inputs: Inputs<'_, 'link>,
    table: Table<'link>,
    rows: Relocations<'link>,
    symbols_checked: bool,
    found: &mut Found,
    later: &mut Later<'link>,
) -> Result<()> {
    let Inputs { name, symbols, defer_allocated, defer, .. } = inputs;
    let Table { target_header, graph_source, .. } = table;
    if target_header.sh_flags & SHF_ALLOC != 0 && defer_allocated && !found.allocated_ordered {
        later.deferred_any = true;
    } else if target_header.sh_flags & SHF_ALLOC != 0 {
        // Allocated targets' offsets are proved here, once, so the
        // relocation scans and appliers can index by them unchecked.
        // A branch-free pass of maxima vectorizes; only a failure
        // searches for the culprit.
        let size = target_header.sh_size;
        if defer {
            later.deferred.push((rows, symbols_checked, size));
        } else if found.allocated_ordered {
            let (symbol, offset, _, ordered) =
                rows.iter().fold((0, 0, 0, true), |(symbol, offset, previous, ordered), r| {
                    (r.sym().max(symbol), offset.max(r.r_offset), r.r_offset, ordered & (previous <= r.r_offset))
                });
            found.allocated_ordered = ordered;
            check_allocated(name, symbols, rows, symbols_checked, size, (symbol, offset))?;
        } else {
            Walked::scan(&rows, |_| {}).check(name, symbols, symbols_checked, size)?;
        }
    }
    if graph_source {
        found.alloc_rela_count += rows.len();
    }
    Ok(())
}
/// Keep the tables that are read later. Most objects have none.
#[inline(always)]
fn keep_lazy<'link>(
    storage: &'link LinkStorage,
    mut lazy: Vec<LazyRelocations<'link>>,
) -> &'link [LazyRelocations<'link>] {
    if lazy.is_empty() {
        return &[];
    }
    lazy.sort_unstable_by_key(|table| table.target());
    storage.retain_no_drop_slice(lazy)
}
/// Check the tables that the pass left for later: the first error in the order of the headers.
#[inline(always)]
fn check_deferred(par: &Par, name: &str, symbols: u32, tables: &[Pending<'_>]) -> Result<()> {
    match first_bad(par, name, symbols, tables) {
        Some(index) => check_one(name, symbols, &tables[index]),
        None => Ok(()),
    }
}
#[inline(always)]
fn check_one(name: &str, symbols: u32, &(table, checked, size): &Pending<'_>) -> Result<()> {
    Walked::scan(&table, |_| {}).check(name, symbols, checked, size)
}
fn threads() -> usize {
    rayon::current_num_threads()
}
/// The first table with a bad row.
#[inline(always)]
fn first_bad(par: &Par, name: &str, symbols: u32, tables: &[Pending<'_>]) -> Option<usize> {
    let mut total = 0usize;
    for (table, _, _) in tables {
        // Tables can share rows, so nothing bounds the sum. It only chooses how to search.
        total = total.wrapping_add(table.len());
    }
    let many = total >= 1 << 16 && threads() > 1;
    if many {
        return first_bad_in_parallel(par, name, symbols, tables);
    }
    for (i, table) in tables.iter().enumerate() {
        if check_one(name, symbols, table).is_err() {
            return Some(i);
        }
    }
    None
}
fn first_bad_in_parallel(par: &Par, name: &str, symbols: u32, tables: &[Pending<'_>]) -> Option<usize> {
    let bad =
        par.iter(tables).with_min_len(64).enumerate().find_first(|(_, table)| check_one(name, symbols, table).is_err());
    bad.map(|(i, _)| i)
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
    let slots: &'link mut [u32] = storage.relocation_slots(sections.len());
    // The normalized ELF header is little-endian. Only these relaxers need
    // ordered records, so other targets retain the vectorized maxima pass.
    let machine = data.get(18..20).map_or(0, |bytes| u16::from_le_bytes([bytes[0], bytes[1]]));
    let allocated_ordered = matches!(machine, bald_elf_types::EM_RISCV | bald_elf_types::EM_LOONGARCH);
    if relocation_tables == 0 {
        let relas = RelaTables { compact: &[], slots, tables: &[], deferred: false };
        return Ok(Parsed { relas, alloc_rela_count: 0, lazy: &[], allocated_ordered });
    }
    let tables = storage.slice_uninit(relocation_tables);
    let nsyms = symbol_count as u32;
    let inputs = Inputs {
        storage,
        name,
        data,
        sections,
        symbols: nsyms,
        symbol_table: symbol_table.filter(|&own| sections.get(own).is_some_and(|own| own.sh_type == SHT_SYMTAB)),
        machine,
        image: Some(bald_reloc_wire::image_kind(data)).filter(|&(elf32, big)| elf32 || big),
        defer_allocated: storage.gc_names_enabled(),
        defer: !allocated_ordered && relocation_tables >= 1024,
    };
    let mut found = Found { stored: 0, alloc_rela_count: 0, allocated_ordered };
    let mut later = Later {
        ranges: sections.len() < FIRST_RANGE,
        short: ShortRows::default(),
        deferred_any: false,
        lazy: Vec::new(),
        deferred: Vec::new(),
        repeated: None,
    };
    let pass = read_headers::<LLD>(inputs, slots, tables, &mut found, &mut later);
    let Found { stored, alloc_rela_count, allocated_ordered } = found;
    let Later { short, deferred_any, lazy, deferred, .. } = later;
    check_deferred(par, name, nsyms, &deferred)?;
    pass?;
    let lazy = keep_lazy(storage, lazy);
    let written = &tables[..stored];
    // SAFETY: `install` wrote every table below `stored`.
    let tables = unsafe { written.assume_init_ref() };
    let relas = RelaTables { compact: short.finish(storage), slots, tables, deferred: deferred_any };
    Ok(Parsed { relas, alloc_rela_count, lazy, allocated_ordered })
}
