mod decoded;
pub mod lazy;
use anyhow::{Context, Result};
use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{
    SHF_ALLOC, SHT_CREL, SHT_LLVM_CALL_GRAPH_PROFILE, SHT_NOBITS, SHT_NULL, SHT_REL, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
    SHT_SYMTAB_SHNDX,
};
use bald_error::implementation::message as msg;
use bald_input_storage::LinkStorage;
use bald_par::Par;
use bald_reloc_records::Relocations;
use bald_reloc_records::bounds::{Walked, check_allocated};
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
    tables: &'link [Table<'link>],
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
            let tables = arena.copy_slice(&[Table::new(rows)]);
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
    fn replace_into(self, slots: &mut [u32], section: usize, rows: &'link [Rela]) -> Vec<Table<'link>> {
        slots[..self.slots.len()].copy_from_slice(self.slots);
        let mut tables = Vec::with_capacity(self.tables.len() + 1);
        tables.extend_from_slice(self.tables);
        slots[section] = tables.len() as u32 + 1;
        tables.push(Table::new(rows));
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
            Some(&slot) if slot != 0 => &self.tables[slot as usize - 1].rows,
            _ => &Relocations::Full(&[]),
        }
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
/// The object that the relocation tables belong to.
#[derive(Clone, Copy)]
struct Source<'link, 'a> {
    storage: &'link LinkStorage,
    name: &'a str,
    data: &'link [u8],
    sections: &'link [Shdr],
    symbols: u32,
    symbol_table: Option<usize>,
    machine: u16,
    /// Whether the image came from ELF32 and from big-endian input.
    kind: (bool, bool),
}
/// One table and the section that it relocates.
#[derive(Clone, Copy)]
struct Header<'link> {
    table: &'link Shdr,
    target_header: &'link Shdr,
    /// Section GC scans the target's edges.
    graph_source: bool,
}
/// When to prove the tables of allocated targets.
#[derive(Clone, Copy)]
struct Policy {
    /// With --gc-sections, the GC precompute reads every allocated table
    /// right after this and proves it in range on the way (one cold read of
    /// the relocations instead of two).
    gc_proves: bool,
    /// Only the relaxers of these targets need ordered records, so others
    /// retain the vectorized maxima pass.
    ordered_machine: bool,
    /// A huge object's allocated tables (a fat-LTO crate's) are checked in
    /// parallel once every one is read.
    postpone: bool,
}
impl Policy {
    fn new(source: Source<'_, '_>, relocation_tables: usize) -> Self {
        let ordered_machine = matches!(source.machine, bald_elf_types::EM_RISCV | bald_elf_types::EM_LOONGARCH);
        let gc_proves = !ordered_machine && source.storage.gc_names_enabled();
        Self { gc_proves, ordered_machine, postpone: !ordered_machine && relocation_tables >= 1024 }
    }
}
/// What is known about a table that was read, one bit for each fact. No bit
/// is set if its rows are proved and in order.
type Verdict = u8;
/// The offsets are not in order.
const UNORDERED: Verdict = 1;
/// Section GC has to prove the table.
const UNPROVED: Verdict = 2;
/// No rows yet: `encoding` finds them again.
const LAZY: Verdict = 4;
/// `check_postponed` has to prove the table.
const POSTPONED: Verdict = 8;
/// The symbols of a postponed table are proved already.
const SYMBOLS_CHECKED: Verdict = 16;
/// Allocated targets' offsets are proved here, once, so the relocation
/// scans and appliers can index by them unchecked. A branch-free pass of
/// maxima vectorizes; only a failure searches for the culprit.
#[inline(always)]
fn check_rows(
    source: Source<'_, '_>,
    header: Header<'_>,
    rows: Relocations<'_>,
    symbols_checked: bool,
    policy: Policy,
) -> Result<Verdict> {
    if header.target_header.sh_flags & SHF_ALLOC == 0 {
        return Ok(0);
    }
    if policy.gc_proves {
        return Ok(UNPROVED);
    }
    prove_rows(source, header, rows, symbols_checked, policy)
}
#[inline(always)]
fn prove_rows(
    source: Source<'_, '_>,
    header: Header<'_>,
    rows: Relocations<'_>,
    symbols_checked: bool,
    policy: Policy,
) -> Result<Verdict> {
    let size = header.target_header.sh_size;
    if policy.postpone {
        return Ok(if symbols_checked { POSTPONED | SYMBOLS_CHECKED } else { POSTPONED });
    }
    if !policy.ordered_machine {
        Walked::scan(&rows, |_| {}).check(source.name, source.symbols, symbols_checked, size)?;
        return Ok(0);
    }
    let (symbol, offset, _, ordered) = rows.iter().fold((0, 0, 0, true), |(symbol, offset, previous, ordered), r| {
        (r.sym().max(symbol), offset.max(r.r_offset), r.r_offset, ordered & (previous <= r.r_offset))
    });
    check_allocated(source.name, source.symbols, rows, symbols_checked, size, (symbol, offset))?;
    Ok(if ordered { 0 } else { UNORDERED })
}
fn check_postponed(par: &Par, source: Source<'_, '_>, tables: &[Table<'_>]) -> Result<()> {
    let check = |table: &Table<'_>| {
        if table.verdict & POSTPONED == 0 {
            return Ok(());
        }
        let symbols_checked = table.verdict & SYMBOLS_CHECKED != 0;
        let size = source.sections[table.target as usize].sh_size;
        Walked::scan(&table.rows, |_| {}).check(source.name, source.symbols, symbols_checked, size)
    };
    let total: usize = tables.iter().map(|table| table.rows.len()).sum();
    let first_bad = if total >= 1 << 16 && rayon::current_num_threads() > 1 {
        par.iter(tables).with_min_len(64).position_first(|table| check(table).is_err())
    } else {
        tables.iter().position(|table| check(table).is_err())
    };
    first_bad.map_or(Ok(()), |index| check(&tables[index]))
}
/// One table that was read.
#[derive(Clone, Copy)]
struct Table<'link> {
    rows: Relocations<'link>,
    target: u32,
    verdict: Verdict,
    /// Section GC scans the target's edges.
    graph_source: bool,
}
impl<'link> Table<'link> {
    fn new(rows: &'link [Rela]) -> Self {
        Self { rows: Relocations::Full(rows), target: 0, verdict: 0, graph_source: false }
    }
    #[inline(always)]
    fn edges(&self) -> usize {
        if self.graph_source { self.rows.len() } else { 0 }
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
    // Written with zeros rather than trusted to be zero: `claim_targets` reads
    // a slot before writing it, and reading a fresh page first maps the shared
    // zero page, so the write then copies it and flushes every CPU's TLB.
    let slots = storage.slice(sections.len(), 0u32);
    let (machine, kind) = (object_machine(data), bald_reloc_wire::image_kind(data));
    let source = Source { storage, name, data, sections, symbols: symbol_count as u32, symbol_table, machine, kind };
    let policy = Policy::new(source, relocation_tables);
    let (order, claimed) = claim_targets::<LLD>(source, relocation_tables, slots);
    let tables = read_tables::<LLD>(source, &order, policy)?;
    if policy.postpone {
        check_postponed(par, source, tables)?;
    }
    // A header error is reported only after those of the tables before it.
    claimed?;
    let (edges, seen) = totals(tables);
    let allocated_ordered = policy.ordered_machine && seen & UNORDERED == 0;
    let relas = RelaTables { slots, tables, deferred: seen & UNPROVED != 0 };
    let (lazy, more) = if seen & LAZY != 0 { lazy_tables(source, &order)? } else { (&[][..], 0) };
    Ok(Parsed { relas, alloc_rela_count: edges + more, lazy, allocated_ordered })
}
/// The number of rows that GC may scan, and every fact about some table.
fn totals(tables: &[Table<'_>]) -> (usize, Verdict) {
    let (mut edges, mut seen) = (0, 0);
    for table in tables {
        edges += table.edges();
        seen |= table.verdict;
    }
    (edges, seen)
}
/// The tables that are decoded later, sorted by target, and the rows of
/// those among them that section GC may scan.
#[cold]
fn lazy_tables<'link>(source: Source<'link, '_>, order: &[usize]) -> Result<(&'link [LazyRelocations<'link>], usize)> {
    let mut lazy = Vec::new();
    let mut edges = 0;
    for &index in order {
        let header = Header::at(source, index);
        if let Some(encoding) = encoding(source, header)? {
            // A GC source (a link-order or note section) still has its
            // edges scanned from the decoded rows: size the edge column.
            if let LazyEncoding::Wire { count, .. } = encoding
                && header.graph_source
            {
                edges += count;
            }
            lazy.push(LazyRelocations::new(source.storage, header.table.sh_info, encoding));
        }
    }
    lazy.sort_unstable_by_key(|table| table.target());
    Ok((if lazy.is_empty() { &[] } else { source.storage.retain_no_drop_slice(lazy) }, edges))
}
fn object_machine(data: &[u8]) -> u16 {
    data.get(18..20).map_or(0, |bytes| u16::from_le_bytes([bytes[0], bytes[1]]))
}
/// The relocation sections in order. Each one's slot gets its number,
/// counted from one. Stops at the first malformed header.
fn claim_targets<const LLD: bool>(
    source: Source<'_, '_>,
    relocation_tables: usize,
    slots: &mut [u32],
) -> (Vec<usize>, Result<()>) {
    let mut order = Vec::with_capacity(relocation_tables);
    if relocation_tables == 0 {
        return (order, Ok(()));
    }
    for (index, table) in source.sections.iter().enumerate() {
        if is_relocation_table(table.sh_type) {
            // Validate before the lazy CREL path too: neither an empty nor
            // a deferred table may bypass its target/symbol-table contract.
            if let Err(error) = check_header::<LLD>(source, index, slots) {
                return (order, Err(error));
            }
            order.push(index);
            slots[table.sh_info as usize] = order.len() as u32;
        }
    }
    (order, Ok(()))
}
fn check_header<const LLD: bool>(source: Source<'_, '_>, index: usize, slots: &[u32]) -> Result<()> {
    let table = &source.sections[index];
    let (name, target) = (source.name, table.sh_info as usize);
    if !relocates(source.sections, index, target) {
        return Err(msg(format!("{name}: relocation section names invalid target section {target}")));
    }
    // An empty or lazy table claims its target too.
    if slots[target] != 0 {
        return Err(msg(format!("{name}: multiple relocation sections for target section {target} are not supported")));
    }
    if !(LLD && table.sh_type == SHT_RELA || links_symbols(source, table)) {
        return Err(msg(format!("{name}: relocation section does not link to the object's symbol table")));
    }
    Ok(())
}
/// Read the tables at these sections. The error is that of the first table
/// with one, also if a check was postponed.
fn read_tables<'link, const LLD: bool>(
    source: Source<'link, '_>,
    order: &[usize],
    policy: Policy,
) -> Result<&'link [Table<'link>]> {
    let tables = read_each::<LLD>(source, order, policy);
    if tables.is_err() && policy.postpone {
        return read_each::<LLD>(source, order, Policy { postpone: false, ..policy });
    }
    tables
}
#[inline(never)]
fn read_each<'link, const LLD: bool>(
    source: Source<'link, '_>,
    order: &[usize],
    policy: Policy,
) -> Result<&'link [Table<'link>]> {
    source.storage.try_fill(order.len(), |n| read_table::<LLD>(source, order[n], policy))
}
impl<'link> Header<'link> {
    #[inline(always)]
    fn at(source: Source<'link, '_>, index: usize) -> Self {
        let table = &source.sections[index];
        let target_header = &source.sections[table.sh_info as usize];
        Header { table, target_header, graph_source: bald_section_class::gc_source_header(target_header) }
    }
    #[inline(always)]
    fn read(self, rows: Relocations<'link>, verdict: Verdict) -> Table<'link> {
        Table { rows, target: self.table.sh_info, verdict, graph_source: self.graph_source }
    }
}
#[inline(always)]
fn read_table<'link, const LLD: bool>(source: Source<'link, '_>, index: usize, policy: Policy) -> Result<Table<'link>> {
    let header = Header::at(source, index);
    if header.table.sh_type != SHT_RELA || wire(source, header).is_some() {
        return read_other::<LLD>(source, index, policy);
    }
    let rows = Relocations::Full(read_rela::<LLD>(source, header.table)?);
    let verdict = check_rows(source, header, rows, false, policy)?;
    Ok(header.read(rows, verdict))
}
/// Whether the table at `index` can name `target`, a section whose bytes a linker copies.
fn relocates(sections: &[Shdr], index: usize, target: usize) -> bool {
    let kind = sections.get(target).map_or(SHT_NULL, |header| header.sh_type);
    let table = is_relocation_table(kind) || matches!(kind, SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_SYMTAB_SHNDX);
    target != 0 && target != index && !table
}
fn links_symbols(source: Source<'_, '_>, table: &Shdr) -> bool {
    let link = table.sh_link as usize;
    source.symbol_table == Some(link) && source.sections.get(link).is_some_and(|linked| linked.sh_type == SHT_SYMTAB)
}
#[inline(never)]
fn read_other<'link, const LLD: bool>(source: Source<'link, '_>, index: usize, policy: Policy) -> Result<Table<'link>> {
    let header = Header::at(source, index);
    if encoding(source, header)?.is_some() || wire(source, header).is_some() || is_profile(header) {
        return Ok(header.read(Relocations::Full(&[]), LAZY));
    }
    if header.table.sh_type != SHT_CREL {
        // The reader proved the fields, which hold the addends.
        return Ok(header.read(read_rel(source, header)?, UNORDERED));
    }
    let rows = read_crel::<LLD>(source, header)?;
    let verdict = check_rows(source, header, rows, true, policy)?;
    Ok(header.read(rows, verdict))
}
/// The form of a table that a transcoded image keeps as its input had it.
#[inline(always)]
fn wire(source: Source<'_, '_>, header: Header<'_>) -> Option<bald_reloc_wire::Wire> {
    bald_reloc_wire::form(source.kind, header.table.sh_type, header.table.sh_entsize)
}
/// LLVM profiles use raw symbol pairs, decoded by the ordering
/// reader rather than applied to section contents.
fn is_profile(header: Header<'_>) -> bool {
    header.table.sh_type == SHT_REL && header.target_header.sh_type == SHT_LLVM_CALL_GRAPH_PROFILE
}
/// The table's bytes, if it is decoded when a consumer asks for its rows.
fn encoding<'link>(source: Source<'link, '_>, header: Header<'link>) -> Result<Option<LazyEncoding<'link>>> {
    if let Some(wire) = wire(source, header) {
        return wire_encoding(source, header, wire);
    }
    if is_profile(header) {
        return profile_encoding(source, header);
    }
    if header.table.sh_type != SHT_CREL || header.graph_source || source.kind.0 {
        return Ok(None);
    }
    // Only explicit CREL is independent of the target's bytes.
    let table = parse_crel(source, header)?.1;
    if table.explicit().is_none() || table.count() == 0 {
        return Ok(None);
    }
    Ok(Some(LazyEncoding::Crel(table)))
}
fn wire_encoding<'link>(
    source: Source<'link, '_>,
    header: Header<'link>,
    wire: bald_reloc_wire::Wire,
) -> Result<Option<LazyEncoding<'link>>> {
    let Source { name, data, machine, .. } = source;
    let Header { table, target_header, .. } = header;
    if target_header.sh_flags & SHF_ALLOC != 0 || target_header.sh_type == SHT_NOBITS {
        return Err(msg(format!("{name}: input-form relocations for a loaded section")));
    }
    let bytes = bald_binary_read::slice_u64(data, table.sh_offset, table.sh_size)
        .with_context(|| format!("{name}: bad relocation section"))?;
    let target = bald_binary_read::slice_u64(data, target_header.sh_offset, target_header.sh_size)
        .with_context(|| format!("{name}: bad relocated section"))?;
    let count = wire.count(bytes.len()).ok_or_else(|| msg(format!("{name}: truncated relocation table")))?;
    Ok((count > 0).then_some(LazyEncoding::Wire { bytes, count, wire, machine, target }))
}
fn profile_encoding<'link>(source: Source<'link, '_>, header: Header<'link>) -> Result<Option<LazyEncoding<'link>>> {
    let (name, table) = (source.name, header.table);
    if header.target_header.sh_flags & SHF_ALLOC != 0 {
        return Err(msg(format!("{name}: ELF64 REL relocations are not supported (use RELA or CREL)")));
    }
    if table.sh_entsize != 16 {
        return Err(msg(format!("{name}: invalid call-graph profile REL entry size (expected 16)")));
    }
    let bytes = bald_binary_read::slice_u64(source.data, table.sh_offset, table.sh_size)
        .with_context(|| format!("{name}: bad call-graph profile REL section"))?;
    if !bytes.len().is_multiple_of(16) {
        return Err(msg(format!("{name}: truncated profile REL record")));
    }
    if bytes.is_empty() {
        return Ok(None);
    }
    let Some(symbols) = std::num::NonZeroU32::new(source.symbols) else {
        return Err(msg(format!("{name}: profile REL has no symbol table entries")));
    };
    Ok(Some(LazyEncoding::Profile(bytes, symbols)))
}
fn read_rel<'link>(source: Source<'link, '_>, header: Header<'link>) -> Result<Relocations<'link>> {
    let Source { storage, name, data, symbols, machine, .. } = source;
    if !storage.lld_input_validation() {
        return Err(msg(format!("{name}: ELF64 REL relocations are not supported (use RELA or CREL)")));
    }
    decoded::implicit(storage, data, header.table, header.target_header, symbols, machine)
}
#[inline(always)]
fn read_rela<'link, const LLD: bool>(source: Source<'link, '_>, table: &Shdr) -> Result<&'link [Rela]> {
    if !LLD && table.sh_entsize != size_of::<Rela>() as u64 {
        return Err(bad_rela::<LLD>(source, table));
    }
    let Some(bytes) = bald_binary_read::slice_u64(source.data, table.sh_offset, table.sh_size) else {
        return Err(bad_rela::<LLD>(source, table));
    };
    let Some(rows) = bald_reloc_records::rela_records(bytes) else {
        return Err(bad_rela::<LLD>(source, table));
    };
    Ok(rows)
}
/// What `read_rela` refuses, in the order of its tests.
#[cold]
#[inline(never)]
fn bad_rela<const LLD: bool>(source: Source<'_, '_>, table: &Shdr) -> anyhow::Error {
    let (name, size) = (source.name, table.sh_entsize);
    if !LLD && size != size_of::<Rela>() as u64 {
        return msg(format!("{name}: invalid RELA entry size {size} (expected {})", size_of::<Rela>()));
    }
    if bald_binary_read::slice_u64(source.data, table.sh_offset, table.sh_size).is_none() {
        return msg(format!("{name}: bad relocation section"));
    }
    msg(format!("{name}: truncated RELA record"))
}
fn parse_crel<'link>(
    source: Source<'link, '_>,
    header: Header<'link>,
) -> Result<(&'link [u8], bald_elf_crel::CrelTable<'link>)> {
    let (name, table) = (source.name, header.table);
    let bytes = bald_binary_read::slice_u64(source.data, table.sh_offset, table.sh_size)
        .with_context(|| format!("{name}: bad CREL section"))?;
    let crel = bald_elf_crel::CrelTable::parse(bytes).with_context(|| invalid_crel(name))?;
    Ok((bytes, crel))
}
fn invalid_crel(name: &str) -> String {
    format!("{name}: invalid CREL relocation table")
}
fn read_crel<'link, const LLD: bool>(source: Source<'link, '_>, header: Header<'link>) -> Result<Relocations<'link>> {
    let (bytes, crel) = parse_crel(source, header)?;
    let (rows, max_symbol) =
        decode_crel::<LLD>(source, header, bytes, crel).with_context(|| invalid_crel(source.name))?;
    if crel.count() > 0 && max_symbol >= source.symbols && header.target_header.sh_flags & SHF_ALLOC != 0 {
        return Err(missing_symbol(source, rows, max_symbol));
    }
    Ok(rows)
}
fn decode_crel<'link, const LLD: bool>(
    source: Source<'link, '_>,
    header: Header<'link>,
    bytes: &[u8],
    crel: bald_elf_crel::CrelTable<'_>,
) -> Result<(Relocations<'link>, u32)> {
    let Source { storage, data, machine, .. } = source;
    if source.kind.0 {
        return decoded::retained32(storage, bytes);
    }
    if crel.explicit().is_some() {
        return decoded::retained(storage, crel);
    }
    decoded::addends(storage, data, header.target_header, machine, LLD, crel.decode()?)
}
#[cold]
fn missing_symbol(source: Source<'_, '_>, rows: Relocations<'_>, max_symbol: u32) -> anyhow::Error {
    let (name, symbols) = (source.name, source.symbols);
    let symbol = rows.iter().find(|r| r.sym() >= symbols).map_or(max_symbol, |record| record.sym());
    msg(format!("{name}: relocation references symbol {symbol} but the table has {symbols}"))
}
