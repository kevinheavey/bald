#![forbid(unsafe_code)]
//! One input section's garbage-collection findings: its edges, pins,
//! referenced globals and unwind streams, written to a [`Sink`].

use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_elf_abi::{Rela, Sym};
use bald_elf_types::STT_SECTION;
use bald_gc_edges::GcEdge;
use bald_input_types::{ObjectFile, SymbolId};
use bald_reloc_records::bounds::Walked;
use bald_reloc_records::{CompactRela, Relocations};
use bald_section_class::is_pinned;

/// Per-section edge deduplicator.
enum EdgeFilter {
    Pair(Option<GcEdge>),
    Table([GcEdge; 32]),
}

impl EdgeFilter {
    #[inline]
    const fn slot(word: u32) -> usize {
        ((word as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 59) as usize
    }

    #[inline]
    fn new(relocations: usize) -> Self {
        // With at most two edges, only consecutive duplicates are possible.
        if relocations <= 2 {
            return Self::Pair(None);
        }
        // Every word can be an edge. Seed each slot with a key that hashes
        // elsewhere so the first insert always succeeds, even for zero.
        const { assert!(Self::slot(0) != Self::slot(1)) }
        let mut keys = [GcEdge(0); 32];
        keys[Self::slot(0)] = GcEdge(1);
        Self::Table(keys)
    }

    #[inline]
    fn insert(&mut self, edge: GcEdge) -> bool {
        let key = match self {
            Self::Pair(previous) => return previous.replace(edge) != Some(edge),
            Self::Table(keys) => &mut keys[Self::slot(edge.word())],
        };
        if *key == edge {
            return false;
        }
        *key = edge;
        true
    }
}

/// Whether a relocation against a local symbol names an unsigned offset in
/// its SHF_MERGE section.
#[inline]
fn names_offset(sym: &Sym, addend: i64) -> bool {
    let addend = if sym.sym_type() == STT_SECTION { addend } else { 0 };
    let offset = sym.st_value as i128 + addend as i128;
    offset >= 0 && offset <= u64::MAX as i128
}

/// The edge of a relocation against `symbol`: the symbol itself if it is
/// global, else the section that defines it, if any. Section IDs keep the
/// cached edges independent of file order. GC keeps or drops a merge section
/// whole, so a reference into one is an ordinary section edge.
#[inline]
fn symbol_edge(obj: &ObjectFile<'_>, symbol: u32) -> Option<GcEdge> {
    let index = symbol as usize;
    if index >= obj.symbols.len() {
        None
    } else if index >= obj.first_global {
        Some(GcEdge::global_symbol(SymbolId::from_u32(symbol)))
    } else {
        obj.sym_real_section(index).map(GcEdge::local)
    }
}

/// Where `scan_section` records one file's findings.
pub trait Sink {
    fn edge(&mut self, edge: GcEdge);
    fn referenced(&mut self, symbol: usize);
    fn collectable(&mut self, section: usize);
    fn pin(&mut self, section: u32);
    fn fde(&mut self, word: u32);
    fn fdes(&mut self, words: &[u32]);
    fn personality(&mut self, symbol: u32);
}
/// A parallel chunk's findings, replayed in order into the file's tables.
#[derive(Default)]
pub struct Chunk {
    pub starts: Vec<u32>,
    pub edges: Vec<GcEdge>,
    pub referenced: Vec<u32>,
    pub collectable: Vec<u32>,
    pub pinned: Vec<u32>,
    pub fdes: Vec<u32>,
    pub personalities: Vec<u32>,
}
impl Sink for Chunk {
    fn edge(&mut self, edge: GcEdge) {
        self.edges.push(edge);
    }
    fn referenced(&mut self, symbol: usize) {
        self.referenced.push(symbol as u32);
    }
    fn collectable(&mut self, section: usize) {
        self.collectable.push(section as u32);
    }
    fn pin(&mut self, section: u32) {
        self.pinned.push(section);
    }
    fn fde(&mut self, word: u32) {
        self.fdes.push(word);
    }
    fn fdes(&mut self, words: &[u32]) {
        self.fdes.extend_from_slice(words);
    }
    fn personality(&mut self, symbol: u32) {
        self.personalities.push(symbol);
    }
}
/// Scan one section's GC facts, in section order, into `sink`: its edges,
/// pins, referenced globals and unwind streams. With the parse's allocated
/// relocation checks deferred to here, prove this section's table too.
#[inline(always)]
pub fn scan_section<S: Sink>(obj: &ObjectFile<'_>, si: usize, sink: &mut S) -> Result<()> {
    let walked = scan_section_walk(obj, si, sink)?;
    let header = &obj.sections[si];
    if obj.relas.deferred_checks() && header.sh_flags & bald_elf_types::SHF_ALLOC != 0 {
        let walked = match walked {
            Some(walked) => walked,
            None => {
                let table = obj.relas_for(si)?;
                if table.is_empty() {
                    return Ok(());
                }
                Walked::scan(table, |_| {})
            }
        };
        walked.check_deferred(obj.name, obj.symbols.len(), header.sh_size)?;
    }
    Ok(())
}

/// The section's scan proper: its relocations with the largest symbol index
/// and offset among them, when it walked all of them.
#[inline]
fn scan_section_walk<'a, S: Sink>(obj: &ObjectFile<'a>, si: usize, sink: &mut S) -> Result<Option<Walked<'a>>> {
    let walk = start_section(obj, si, sink);
    if let Walk::Nothing = walk {
        return Ok(None);
    }
    let table = obj.relas_for(si)?;
    let maxima = match (walk, table) {
        (Walk::Frames, _) => scan_frames(obj, si, table, sink)?,
        (_, Relocations::Full([]) | Relocations::Compact([])) => return Ok(None),
        (Walk::Rows { note }, Relocations::Full(rows)) => scan_rows(obj, rows, note, sink),
        (Walk::Rows { note }, Relocations::Compact(rows)) => scan_rows(obj, rows, note, sink),
        (Walk::Nothing, _) => return Ok(None),
    };
    Ok(Some(Walked::scanned(table, maxima)))
}

/// What a section's relocations are to GC.
#[derive(Clone, Copy)]
enum Walk {
    Nothing,
    /// `.eh_frame`.
    Frames,
    /// Each one is an edge. `note` marks an unloaded section.
    Rows {
        note: bool,
    },
}

/// Notes whether a section is pinned and whether GC can collect it.
#[inline]
fn start_section<S: Sink>(obj: &ObjectFile<'_>, si: usize, sink: &mut S) -> Walk {
    let class = obj.sec_class[si];
    // Compact flags skip unneeded metadata before decoding names.
    if !class.gc_source()
        && !(obj.may_have_link_order && obj.sections[si].sh_flags & bald_elf_types::SHF_LINK_ORDER != 0)
    {
        return Walk::Nothing;
    }
    let (pinned_name, is_eh_frame, is_sframe) = section_facts(obj, si);
    if pinned_name || obj.name_flags.binary_root() && class.alloc() {
        sink.pin(si as u32);
    }
    // Like `.eh_frame`, `.sframe` describes functions without
    // keeping them: never swept, and no edges. The merged
    // table (`bald-sframe`) drops the dead functions' FDEs.
    if is_sframe {
        return Walk::Nothing;
    }
    if is_eh_frame {
        return Walk::Frames;
    }
    // Merge sections are swept whole, like any section; a
    // live one keeps all its strings (no fragment GC).
    if class.alloc() {
        sink.collectable(si);
    }
    // Debug relocations never fire as roots; ungrouped notes
    // are the intentional non-allocated exception above.
    Walk::Rows { note: !class.alloc() }
}

/// As [`name_facts`]. The parse records them for GC links, so most sections'
/// headers and names stay unread here.
#[inline]
fn section_facts(obj: &ObjectFile<'_>, si: usize) -> (bool, bool, bool) {
    match obj.sec_class[si].gc_name() {
        Some(facts) => facts,
        None => name_facts(obj, si),
    }
}

/// Whether the section's name or flags pin it, and whether it is `.eh_frame`
/// or `.sframe`, for a file whose parse did not record that.
fn name_facts(obj: &ObjectFile<'_>, si: usize) -> (bool, bool, bool) {
    let name = obj.section_name_at(si);
    (is_pinned(name, &obj.sections[si]), is_frame_name(name), name == b".sframe")
}

fn is_frame_name(name: &[u8]) -> bool {
    name == b".eh_frame" || name.starts_with(b".eh_frame.")
}

/// One `.eh_frame` section: its records, and the edges that do not depend on
/// a function.
fn scan_frames<S: Sink>(obj: &ObjectFile<'_>, si: usize, relas: &Relocations<'_>, sink: &mut S) -> Result<(u32, u64)> {
    // The fixpoint applies FDE edges conditionally. Only
    // a relocation in a zero terminator adds an ordinary
    // retaining edge. Local merge-root records below share
    // this edge slice only so the persistent cache retains
    // them; their container mark is harmless because merge
    // sections are never swept as whole sections.
    let data = obj.section_bytes(si)?;
    // Fragment GC's roots from unwind relocations, taken
    // while the stream is hot. Deliberately conservative
    // over every input FDE; dead-FDE filtering happens
    // independently in the unwind rebuilder.
    let maxima = match *relas {
        Relocations::Full(rows) => merge_edges(obj, rows, sink),
        Relocations::Compact(rows) => merge_edges(obj, rows, sink),
    };
    // A tool may reorder relocations. Sort that rare
    // stream once: partitioning an unsorted view can
    // attach another FDE's edges and retain dead code.
    let mut reordered = Vec::new();
    let relas = relas.in_offset_order(&mut reordered);
    let endian = if obj.big_endian { Endian::Big } else { Endian::Little };
    let records = bald_eh_frame_read::records(data, endian);
    match relas {
        Relocations::Full(rows) => scan_records(obj, si, records, rows, sink),
        Relocations::Compact(rows) => scan_records(obj, si, records, rows, sink),
    }
    Ok(maxima)
}

/// Notes what each record refers to, with `rows` in the order of offsets.
fn scan_records<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    si: usize,
    mut records: bald_eh_frame_read::Records<'_>,
    rows: &[R],
    sink: &mut S,
) {
    let mut cursor = 0;
    let mut cies = Personalities::default();
    while let Some(Ok(entry)) = records.next() {
        match entry {
            bald_eh_frame_read::Entry::Terminator { offset } => {
                terminator_edges(obj, si, offset, rows, cursor, sink);
                return;
            }
            bald_eh_frame_read::Entry::Record(record) => {
                cursor = scan_record(obj, record, rows, cursor, &mut cies, sink);
            }
        }
    }
}

/// Notes one record, and returns the first relocation after it.
fn scan_record<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    record: bald_eh_frame_read::Record<'_>,
    rows: &[R],
    cursor: usize,
    cies: &mut Personalities,
    sink: &mut S,
) -> usize {
    // An FDE's first field to relocate is its function's address. SH's
    // `as --relax` puts alignment markers in front of it.
    let fields = if record.is_fde() { record.id_offset() + 4 } else { record.offset() };
    let from = first_from(rows, cursor, fields);
    let to = first_from(rows, from, record.end());
    if record.is_cie() {
        scan_cie(obj, rows, from, to, record.offset(), cies, sink);
    } else if from < to {
        let (start, end) = cies.of(record);
        scan_fde(obj, rows, from, to, &cies.symbols[start..end], sink);
    }
    to
}

/// The first relocation from `index` on that is not below `offset`.
#[inline]
fn first_from<R: Row>(rows: &[R], mut index: usize, offset: usize) -> usize {
    while index < rows.len() && rows[index].rela().r_offset < offset as u64 {
        index += 1;
    }
    index
}

/// The symbols that each CIE refers to, in the order of the records.
#[derive(Default)]
struct Personalities {
    /// Each CIE that has any, with the start of its run in `symbols`.
    cies: Vec<(usize, u32)>,
    symbols: Vec<u32>,
}

impl Personalities {
    fn add(&mut self, cie: usize, symbol: u32) {
        let known = match self.cies.last() {
            Some(&(last, _)) => last == cie,
            None => false,
        };
        if !known {
            self.cies.push((cie, self.symbols.len() as u32));
        }
        self.symbols.push(symbol);
    }

    /// The run of the CIE of this FDE, which names it by the distance back.
    fn of(&self, record: bald_eh_frame_read::Record<'_>) -> (usize, usize) {
        match (record.id_offset() as u64).checked_sub(record.id()) {
            Some(cie) => self.range(cie as usize),
            None => (0, 0),
        }
    }

    /// The run of the CIE at this offset. It is empty if the CIE has none.
    fn range(&self, cie: usize) -> (usize, usize) {
        let mut low = 0;
        let mut high = self.cies.len();
        while low < high {
            let middle = low + (high - low) / 2;
            if self.cies[middle].0 < cie {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        if low == self.cies.len() || self.cies[low].0 != cie {
            return (0, 0);
        }
        let end = if low + 1 < self.cies.len() { self.cies[low + 1].1 as usize } else { self.symbols.len() };
        (self.cies[low].1 as usize, end)
    }
}

/// GNU follows personalities only from live FDEs; LLD additionally roots
/// direct CIE references.
fn scan_cie<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    rows: &[R],
    from: usize,
    to: usize,
    offset: usize,
    cies: &mut Personalities,
    sink: &mut S,
) {
    let mut index = from;
    while index < to {
        let symbol = rows[index].rela().sym();
        if (symbol as usize) < obj.symbols.len() {
            if symbol as usize >= obj.first_global {
                sink.referenced(symbol as usize);
            }
            cies.add(offset, symbol);
            sink.personality(symbol);
        }
        index += 1;
    }
}

/// One FDE with relocations `from..to`: its function, how many more symbols
/// follow, its own, then those of its CIE.
fn scan_fde<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    rows: &[R],
    from: usize,
    to: usize,
    personality: &[u32],
    sink: &mut S,
) {
    sink.fde(rows[from].rela().sym());
    sink.fde((to - from - 1 + personality.len()) as u32);
    let mut index = from + 1;
    while index < to {
        sink.fde(rows[index].rela().sym());
        index += 1;
    }
    sink.fdes(personality);
    index = from;
    while index < to {
        let symbol = rows[index].rela().sym() as usize;
        if symbol < obj.symbols.len() && symbol >= obj.first_global {
            sink.referenced(symbol);
        }
        index += 1;
    }
}

/// A relocation in either format.
trait Row: Copy {
    fn rela(self) -> Rela;
}
impl Row for Rela {
    #[inline(always)]
    fn rela(self) -> Rela {
        self
    }
}
impl Row for CompactRela {
    #[inline(always)]
    fn rela(self) -> Rela {
        self.decode()
    }
}

/// Notes the merge sections that relocations against local symbols reach, and
/// returns the largest symbol index and offset in the table.
fn merge_edges<R: Row, S: Sink>(obj: &ObjectFile<'_>, rows: &[R], sink: &mut S) -> (u32, u64) {
    let mut maxima = (0, 0);
    for row in rows {
        let rela = row.rela();
        merge_edge(obj, rela, sink);
        maxima = widen(maxima, rela);
    }
    maxima
}

#[inline]
fn merge_edge<S: Sink>(obj: &ObjectFile<'_>, rela: Rela, sink: &mut S) {
    let index = rela.sym() as usize;
    if index < obj.first_global
        && index < obj.symbols.len()
        && let Some(section) = obj.sym_real_section(index)
        && obj.sec_class[section.index()].merge()
        && names_offset(&obj.symbols[index], rela.r_addend)
    {
        sink.edge(GcEdge::local(section));
    }
}

/// The edges of one table, each noted at least once and seldom twice, and
/// the largest symbol index and offset in it. `note` skips relocations of
/// type 0, which an unloaded section can have.
#[inline]
fn scan_rows<R: Row, S: Sink>(obj: &ObjectFile<'_>, rows: &[R], note: bool, sink: &mut S) -> (u32, u64) {
    // Exact comparisons retain colliding edges. Each section
    // needs its own edges, whichever section eventually lives.
    let mut filter = EdgeFilter::new(rows.len());
    let mut maxima = (0, 0);
    for row in rows {
        let rela = row.rela();
        scan_row(obj, rela, note, &mut filter, sink);
        maxima = widen(maxima, rela);
    }
    maxima
}

#[inline(always)]
fn widen(maxima: (u32, u64), rela: Rela) -> (u32, u64) {
    (maxima.0.max(rela.sym()), maxima.1.max(rela.r_offset))
}

#[inline(always)]
fn scan_row<S: Sink>(obj: &ObjectFile<'_>, rela: Rela, note: bool, filter: &mut EdgeFilter, sink: &mut S) {
    if note && rela.rtype() == 0 {
        return;
    }
    let symbol = rela.sym();
    if let Some(edge) = symbol_edge(obj, symbol)
        && filter.insert(edge)
    {
        if symbol as usize >= obj.first_global {
            sink.referenced(symbol as usize);
        }
        sink.edge(edge);
    }
}

/// GNU ld conservatively retains the targets of a relocated zero length
/// word. GCC checks this when deciding whether to emit separate LSDAs.
/// The output still has a zero terminator. Do not follow records after it:
/// even a live table must not resurrect the code those FDEs describe.
#[cold]
fn terminator_edges<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    section: usize,
    offset: usize,
    rows: &[R],
    from: usize,
    sink: &mut S,
) {
    let mut pinned = false;
    let mut index = from;
    while index < rows.len() && rows[index].rela().r_offset < (offset + 4) as u64 {
        let rela = rows[index].rela();
        index += 1;
        if rela.rtype() != 0
            && let Some(edge) = symbol_edge(obj, rela.sym())
        {
            if rela.sym() as usize >= obj.first_global {
                sink.referenced(rela.sym() as usize);
            }
            sink.edge(edge);
            if !pinned {
                // Pin the source, not its targets. A replacement script can
                // discard the whole table, and the cache serves both drivers.
                sink.pin(section as u32);
                pinned = true;
            }
        }
    }
}

#[test]
fn zero_edge_is_new_until_seen_and_after_eviction() {
    let mut filter = EdgeFilter::new(6);
    assert!(filter.insert(GcEdge(0)));
    assert!(!filter.insert(GcEdge(0)));
    assert!(filter.insert(GcEdge(1)));
    assert_eq!(EdgeFilter::slot(34), EdgeFilter::slot(0));
    assert!(filter.insert(GcEdge(34)));
    assert!(!filter.insert(GcEdge(34)));
    assert!(filter.insert(GcEdge(0)));
    let mut pair = EdgeFilter::new(2);
    assert!(pair.insert(GcEdge(0)));
    assert!(!pair.insert(GcEdge(0)));
}
