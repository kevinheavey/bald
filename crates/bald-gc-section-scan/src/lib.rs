#![forbid(unsafe_code)]
//! One input section's garbage-collection findings: its edges, pins,
//! referenced globals and unwind streams, written to a [`Sink`].

use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_elf_abi::Rela;
use bald_elf_types::SHF_ALLOC;
use bald_gc_edges::GcEdge;
use bald_input_types::{FileRef, InputSectionId, ObjectFile, SymbolId};
use bald_reloc_records::bounds::Walked;
use bald_reloc_records::{CompactRela, Relocations};
use bald_section_class::is_pinned;
use rayon::prelude::*;
use std::ops::Range;

/// Explicit KEEP roots; GNU ordinary metadata also roots allocated targets.
pub fn script_keep_roots(
    par: &bald_par::Par,
    files: &[FileRef],
    sc: &bald_script_sections::Sections,
) -> Vec<InputSectionId> {
    script_kept(par, files, sc, |_| true)
}

/// The [`script_keep_roots`] among the sections that `asked` is true of.
pub fn script_kept(
    par: &bald_par::Par,
    files: &[FileRef],
    sc: &bald_script_sections::Sections,
    asked: impl Fn(&bald_elf_abi::Shdr) -> bool + Sync,
) -> Vec<InputSectionId> {
    let asked = &asked;
    use bald_script_claim::{AnyOfFile, FileClaims};
    use bald_script_sections::{Command, Place};
    if !sc.has_keep() {
        return Vec::new();
    }
    let keeps: Vec<_> = (sc.commands().iter().enumerate())
        // GNU's lang_gc_sections_1 and lld's shouldKeep root every KEEP,
        // one inside /DISCARD/ too, whichever statement places the section.
        .filter(|(_, c)| matches!(c, Command::Output(_) | Command::Discard(_)))
        .flat_map(|(_, c)| c.input_specs().filter(|spec| spec.keep))
        .collect();
    let keeps = bald_script_claim::AnySpec::new(keeps);
    let keeps_section =
        |claims: &mut FileClaims<'_, '_>, kept: &AnyOfFile, obj: &FileRef, shdr: &bald_elf_abi::Shdr| {
            let name = obj.section_name(shdr);
            keeps.may_match(name)
                && (kept.matches(name, shdr.sh_flags)
                    || matches!(claims.place(name, shdr.sh_flags), Some(Place::Into { keep: true, .. })))
        };
    par.iter(files)
        .enumerate()
        .flat_map_iter(|(fi, obj)| {
            let file = obj.origin.source(obj.name);
            let (mut claims, kept) = (FileClaims::new(sc, file), keeps.of_file(file));
            let keeps_section = &keeps_section;
            obj.sections.iter().enumerate().filter_map(move |(si, shdr)| {
                (asked(shdr)
                    && (shdr.sh_flags & SHF_ALLOC != 0
                        || !sc.lld
                            && obj.name_flags.gc_metadata()
                            && obj.sec_class[si].named()
                            && obj.name_flags.gc_metadata_section(obj.section_name(shdr), shdr.sh_type))
                    && !(sc.lld && shdr.sh_flags & bald_elf_types::SHF_LINK_ORDER != 0)
                    && keeps_section(&mut claims, &kept, obj, shdr))
                .then_some(InputSectionId::from_usize_unchecked(fi, si))
            })
        })
        .collect()
}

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

/// The dense slot of each ordinary global edge, in materialized order.
/// Marker discovery also needs the references of dead sections.
pub fn visit_globals(obj: &ObjectFile<'_>, section: usize, mut visit: impl FnMut(usize)) {
    let rows = obj.relas.get(section);
    let mut filter = EdgeFilter::new(rows.len());
    for row in rows {
        if let Some(edge) = symbol_edge(obj, row.sym())
            && filter.insert(edge)
            && let Some(symbol) = edge.global_index()
        {
            visit(symbol - obj.first_global);
        }
    }
}

/// Without a walk to discover referenced symbols, target lookup uses
/// one slot per global, including unreferenced ones.
pub fn all_globals(referenced: &mut [u64], first: usize, end: usize) {
    for (i, word) in referenced.iter_mut().enumerate().skip(first / 64) {
        let lo = first.saturating_sub(i * 64);
        let hi = (end - i * 64).min(64);
        *word = (u64::MAX << lo) & (u64::MAX >> (64 - hi));
    }
}

/// Where `scan_section` records one file's findings.
pub trait Sink {
    /// The next section starts here.
    fn begin(&mut self);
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
    fn begin(&mut self) {
        self.starts.push(self.edges.len() as u32);
    }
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
/// Scan these sections of a file, in order, into `sink`.
#[inline(always)]
pub fn scan_sections<S: Sink>(obj: &ObjectFile<'_>, sections: Range<usize>, sink: &mut S) -> Result<()> {
    for si in sections {
        sink.begin();
        scan_section(obj, si, sink)?;
    }
    Ok(())
}

/// Retain the parallel chunk scan of giant individual objects and all
/// deferred checks. The stored form has less overhead for very small files.
pub fn can_borrow(obj: &ObjectFile<'_>) -> bool {
    let n = obj.sections.len();
    let symbols = obj.symbols.len();
    obj.alloc_rela_count >= 16
        && !obj.relas.deferred_checks()
        && obj.lazy_relas.is_empty()
        && !(n >= 4096 && obj.alloc_rela_count >= 1 << 17 && rayon::current_num_threads() > 1)
        && obj.first_global <= symbols
        && n < bald_gc_edges::EDGE_INDEX_LIMIT
        && symbols < bald_gc_edges::EDGE_INDEX_LIMIT
}

/// Only references from unwind terminators need ordinary edge storage.
/// Grow the edge buffer on demand instead of reserving one slot per input row.
#[derive(Default)]
pub struct FrameFacts {
    pub edges: Vec<GcEdge>,
    pub pinned: Vec<u32>,
    pub fdes: Vec<u32>,
    pub personalities: Vec<u32>,
}

struct FrameSink<'a> {
    facts: FrameFacts,
    collectable: &'a mut [u64],
}

impl Sink for FrameSink<'_> {
    // The scan below writes offsets on each iteration. All globals have slots.
    fn begin(&mut self) {}
    fn referenced(&mut self, _: usize) {}
    fn edge(&mut self, edge: GcEdge) {
        self.facts.edges.push(edge);
    }
    fn collectable(&mut self, section: usize) {
        self.collectable[section / 64] |= 1 << (section % 64);
    }
    fn pin(&mut self, section: u32) {
        self.facts.pinned.push(section);
    }
    fn fde(&mut self, word: u32) {
        self.facts.fdes.push(word);
    }
    fn fdes(&mut self, words: &[u32]) {
        self.facts.fdes.extend_from_slice(words);
    }
    fn personality(&mut self, symbol: u32) {
        self.facts.personalities.push(symbol);
    }
}

/// Retain section policy, pins and unwind dependencies. Only ordinary
/// sources can read the original relocations during marking.
pub fn borrow(
    obj: &ObjectFile<'_>,
    ordinary: &mut [u64],
    collectable: &mut [u64],
    offsets: &mut [u32],
) -> Result<FrameFacts> {
    assert!(!obj.relas.deferred_checks() && obj.lazy_relas.is_empty());
    let mut sink = FrameSink { facts: FrameFacts::default(), collectable };
    for si in 0..obj.sections.len() {
        match start_section(obj, si, &mut sink) {
            Walk::Nothing => (),
            Walk::Frames => {
                scan_frames(obj, si, &obj.relas_for(si)?, &mut sink)?;
            }
            Walk::Rows => ordinary[si / 64] |= 1 << (si % 64),
        }
        offsets[si + 1] = u32::try_from(sink.facts.edges.len())?;
    }
    Ok(sink.facts)
}

/// Scan a file's chunk of sections, for a parallel scan of the file.
pub fn scan_chunk(obj: &ObjectFile<'_>, sections: Range<usize>) -> Result<Chunk> {
    let mut chunk = Chunk::default();
    scan_sections(obj, sections, &mut chunk)?;
    Ok(chunk)
}

/// Scan one section's GC facts, in section order, into `sink`: its edges,
/// pins, referenced globals and unwind streams. With the parse's allocated
/// relocation checks deferred to here, prove this section's table too.
#[inline(always)]
fn scan_section<S: Sink>(obj: &ObjectFile<'_>, si: usize, sink: &mut S) -> Result<()> {
    let walked = scan_section_walk(obj, si, sink)?;
    let header = &obj.sections[si];
    if obj.relas.deferred_checks() && header.sh_flags & bald_elf_types::SHF_ALLOC != 0 {
        let table;
        let walked = match walked {
            Some((rows, maxima)) => {
                table = rows;
                Walked::scanned(&table, maxima)
            }
            None => {
                table = obj.relas_for(si)?;
                if table.is_empty() {
                    return Ok(());
                }
                Walked::scan(&table, |_| {})
            }
        };
        walked.check_deferred(obj.name, obj.symbols.len(), header.sh_size)?;
    }
    Ok(())
}

/// The section's scan proper: its relocations with the largest symbol index
/// and offset among them, when it walked all of them.
#[inline]
fn scan_section_walk<'a, S: Sink>(
    obj: &ObjectFile<'a>,
    si: usize,
    sink: &mut S,
) -> Result<Option<(Relocations<'a>, (u32, u64))>> {
    let walk = start_section(obj, si, sink);
    if let Walk::Nothing = walk {
        return Ok(None);
    }
    let table = obj.relas_for(si)?;
    let maxima = match (walk, table) {
        (Walk::Frames, _) => scan_frames(obj, si, &table, sink)?,
        (_, Relocations::Full([]) | Relocations::Compact([])) => return Ok(None),
        (Walk::Rows, Relocations::Full(rows)) => scan_rows(obj, rows, sink),
        (Walk::Rows, Relocations::Compact(rows)) => scan_rows(obj, rows, sink),
        (Walk::Nothing, _) => return Ok(None),
    };
    Ok(Some((table, maxima)))
}

/// What a section's relocations are to GC.
#[derive(Clone, Copy)]
enum Walk {
    Nothing,
    /// `.eh_frame`.
    Frames,
    /// Each one is an edge, also one of type 0 that writes nothing.
    Rows,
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
    // live one keeps all its strings (but see `bald-layout-string-gc`).
    if class.alloc() {
        sink.collectable(si);
    }
    // Debug relocations never fire as roots; ungrouped notes
    // are the intentional non-allocated exception above.
    Walk::Rows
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
    (is_pinned(name, &obj.sections[si]), obj.is_eh_frame(name), name == b".sframe")
}

/// One unrelocated CIE followed by FDEs with one local PC each gives
/// the sink no work. Matching every row in record order also proves
/// the table is sorted. Keep the bounds used by the cache, and leave
/// terminators, dependencies and any mismatches to the full scan.
#[inline]
fn local_pc_run<R: Row>(mut records: bald_eh_frame_read::Records<'_>, rows: &[R], global: usize) -> Option<(u32, u64)> {
    let Some(Ok(bald_eh_frame_read::Entry::Record(cie))) = records.next() else { return None };
    if !cie.is_cie() {
        return None;
    }
    let mut end = cie.end() as u64;
    let mut bounds = (0, 0);
    let mut i = 0;
    while i < rows.len() {
        let Some(Ok(bald_eh_frame_read::Entry::Record(fde))) = records.next() else { return None };
        let row = rows[i].rela();
        if !fde.is_fde()
            || row.r_offset != (fde.id_offset() + 4) as u64
            || row.r_offset < end
            || row.r_offset >= fde.end() as u64
            || row.sym() as usize >= global
        {
            return None;
        }
        bounds = widen(bounds, row);
        end = fde.end() as u64;
        i += 1;
    }
    if records.next().is_some() {
        return None;
    }
    Some(bounds)
}

/// One `.eh_frame` section: its records, and the edges that do not depend on
/// a function. A file has few of these: the scan of the others stays small.
#[inline(never)]
fn scan_frames<S: Sink>(obj: &ObjectFile<'_>, si: usize, relas: &Relocations<'_>, sink: &mut S) -> Result<(u32, u64)> {
    // The fixpoint applies FDE edges conditionally. Only a relocation in a
    // zero terminator adds an ordinary edge: a script can keep `.eh_frame`
    // itself, which must not keep what the records of dead functions name.
    let data = obj.section_bytes(si)?;
    if let Some(run) = obj.frame_run(si, data, relas) {
        return Ok(run.bounds);
    }
    let relas = *relas;
    let input = bald_eh_frame_read::records(data, byte_order(obj));
    let local = match relas {
        Relocations::Full(rows) => local_pc_run(input, rows, obj.first_global),
        Relocations::Compact(rows) => local_pc_run(input, rows, obj.first_global),
    };
    if let Some(bounds) = local {
        return Ok(bounds);
    }
    let maxima = maxima(relas);
    // A tool may reorder relocations. Sort that rare
    // stream once: partitioning an unsorted view can
    // attach another FDE's edges and retain dead code.
    let mut reordered = Vec::new();
    let relas = relas.in_offset_order(&mut reordered);
    let records = bald_eh_frame_read::records(data, byte_order(obj));
    match relas {
        Relocations::Full(rows) => scan_records(obj, si, records, rows, sink),
        Relocations::Compact(rows) => scan_records(obj, si, records, rows, sink),
    }
    Ok(maxima)
}

#[inline]
fn byte_order(obj: &ObjectFile<'_>) -> Endian {
    if obj.big_endian { Endian::Big } else { Endian::Little }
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

/// Record an FDE for GC when it has a global PC or dependencies. Its
/// function and dependency count precede its own symbols and those of its CIE.
fn scan_fde<R: Row, S: Sink>(
    obj: &ObjectFile<'_>,
    rows: &[R],
    from: usize,
    to: usize,
    personality: &[u32],
    sink: &mut S,
) {
    let function = rows[from].rela().sym();
    // A lone local PC names neither a dependent section nor a global.
    // Keep global PCs even with no dependencies. An undefined one
    // can root its resolved function in GNU mode.
    let dependencies = to - from - 1 + personality.len();
    let local_pc_only = dependencies == 0 && (function as usize) < obj.first_global;
    if local_pc_only {
        return;
    }
    sink.fde(function);
    sink.fde(dependencies as u32);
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

/// The largest symbol index and offset in the table.
fn maxima(relas: Relocations<'_>) -> (u32, u64) {
    match relas {
        Relocations::Full(rows) => table_maxima(rows),
        Relocations::Compact(rows) => table_maxima(rows),
    }
}

fn table_maxima<R: Row>(rows: &[R]) -> (u32, u64) {
    let mut maxima = (0, 0);
    for row in rows {
        maxima = widen(maxima, row.rela());
    }
    maxima
}

/// The edges of one table, each noted at least once and seldom twice, and
/// the largest symbol index and offset in it.
#[inline]
fn scan_rows<R: Row, S: Sink>(obj: &ObjectFile<'_>, rows: &[R], sink: &mut S) -> (u32, u64) {
    // Exact comparisons retain colliding edges. Each section
    // needs its own edges, whichever section eventually lives.
    let mut filter = EdgeFilter::new(rows.len());
    let mut maxima = (0, 0);
    for row in rows {
        let rela = row.rela();
        scan_row(obj, rela, &mut filter, sink);
        maxima = widen(maxima, rela);
    }
    maxima
}

#[inline(always)]
fn widen(maxima: (u32, u64), rela: Rela) -> (u32, u64) {
    (maxima.0.max(rela.sym()), maxima.1.max(rela.r_offset))
}

#[inline(always)]
fn scan_row<S: Sink>(obj: &ObjectFile<'_>, rela: Rela, filter: &mut EdgeFilter, sink: &mut S) {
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

#[test]
fn local_pc_run_accounts_for_all_rows_and_records() {
    // One CIE, then two FDEs of different sizes. The highest symbol and
    // the highest offset belong to different rows.
    let words = [4u32, 0, 8, 12, 0, 12, 24, 0, 0];
    let row = |r_offset, symbol: u32| Rela { r_offset, r_info: (u64::from(symbol) << 32) | 2, r_addend: -1 };
    let rows = [row(16, 5), row(28, 2)];
    let compact = rows.map(|r| CompactRela::encode(r).unwrap());
    for endian in [Endian::Little, Endian::Big] {
        let bytes: Vec<_> = words
            .into_iter()
            .flat_map(|w| match endian {
                Endian::Little => w.to_le_bytes(),
                Endian::Big => w.to_be_bytes(),
            })
            .collect();
        let input = || bald_eh_frame_read::records(&bytes, endian);
        let expected = Some(table_maxima(&rows));
        assert_eq!(local_pc_run(input(), &rows, 6), expected);
        assert_eq!(local_pc_run(input(), &compact, 6), expected);
        assert_eq!(local_pc_run(input(), &rows, 5), None);
        assert_eq!(local_pc_run(input(), &[rows[0], row(28, 6)], 6), None);
        assert_eq!(local_pc_run(input(), &[rows[1], rows[0]], 6), None);
        assert_eq!(local_pc_run(input(), &rows[..1], 6), None);
        assert_eq!(local_pc_run(input(), &[row(4, 1), rows[0], rows[1]], 6), None);
        assert_eq!(local_pc_run(input(), &[rows[0], rows[1], row(32, 1)], 6), None);
        assert_eq!(local_pc_run(input(), &[row(15, 5), rows[1]], 6), None);
        let mut tail = bytes;
        tail.extend_from_slice(&[0; 4]);
        let scan = |data: &[u8]| local_pc_run(bald_eh_frame_read::records(data, endian), &rows, 6);
        assert_eq!(scan(&tail), None); // The terminator might carry edges.
        assert_eq!(scan(&tail[..35]), None);
        tail[24..28].fill(0);
        assert_eq!(scan(&tail[..36]), None); // The last record became another CIE.
    }
}
