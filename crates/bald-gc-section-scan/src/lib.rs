#![forbid(unsafe_code)]
//! One input section's garbage-collection findings: its edges, pins,
//! referenced globals and unwind streams, written to a [`Sink`].

use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_elf_abi::{Rela, Sym};
use bald_elf_types::STT_SECTION;
use bald_gc_edges::{GcEdge, MergeOffset};
use bald_input_types::{ObjectFile, SymbolId};
use bald_reloc_records::Relocations;
use bald_reloc_records::bounds::Walked;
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

/// The offset a relocation against a local symbol names in its SHF_MERGE
/// section, or `None` when S+A is not even an unsigned input offset.
#[inline]
fn merge_offset(sym: &Sym, addend: i64) -> Option<MergeOffset> {
    let off = if sym.sym_type() == STT_SECTION { sym.st_value as i128 + addend as i128 } else { sym.st_value as i128 };
    MergeOffset::from_relocation(off)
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
/// One section's edges, pins, referenced globals and unwind streams, in
/// section order, into `sink`.
#[inline(always)]
/// Scan one section's GC facts into `sink`. With the parse's allocated
/// relocation checks deferred to here, prove this section's table too.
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

/// The section's scan proper: the largest symbol index and offset among
/// its relocations when it walked all of them.
fn scan_section_walk<'a, S: Sink>(obj: &ObjectFile<'a>, si: usize, sink: &mut S) -> Result<Option<Walked<'a>>> {
    // Compact flags skip unneeded metadata before decoding names.
    if !obj.sec_class[si].gc_source()
        && !(obj.may_have_link_order && obj.sections[si].sh_flags & bald_elf_types::SHF_LINK_ORDER != 0)
    {
        return Ok(None);
    }
    // The parse records these name facts for GC links, so
    // most sections' headers and names stay unread here.
    let class = obj.sec_class[si];
    let (pinned_name, is_eh_frame, is_sframe) = class.gc_name().unwrap_or_else(|| {
        let shdr = &obj.sections[si];
        let name = obj.section_name(shdr);
        let eh = name == b".eh_frame" || name.starts_with(b".eh_frame.");
        (is_pinned(name, shdr), eh, name == b".sframe")
    });
    if pinned_name || obj.name_flags.binary_root() && class.alloc() {
        sink.pin(si as u32);
    }
    // Like `.eh_frame`, `.sframe` describes functions without
    // keeping them: never swept, and no edges. The merged
    // table (`bald-sframe`) drops the dead functions' FDEs.
    if is_sframe {
        return Ok(None);
    }
    // Merge sections are swept whole, like any section; a
    // live one keeps all its strings (no fragment GC).
    if class.alloc() && !is_eh_frame {
        sink.collectable(si);
    }
    if is_eh_frame {
        // The fixpoint applies FDE edges conditionally. Only
        // a relocation in a zero terminator adds an ordinary
        // retaining edge. Local merge-root records below share
        // this edge slice only so the persistent cache retains
        // them; their container mark is harmless because merge
        // sections are never swept as whole sections.
        let data = obj.section_bytes(si)?;
        let relas = obj.relas_for(si)?;
        // Fragment GC's roots from unwind relocations, taken
        // while the stream is hot. Deliberately conservative
        // over every input FDE; dead-FDE filtering happens
        // independently in the unwind rebuilder.
        let walked = Walked::scan(relas, |rela| {
            let sym_idx = SymbolId::from_u32(rela.sym()).index();
            if sym_idx >= obj.first_global {
                return;
            }
            let Some(sym) = obj.symbols.get(sym_idx) else {
                return;
            };
            let Some(target_section) = obj.sym_real_section(sym_idx) else {
                return;
            };
            if !obj.sec_class[target_section.index()].merge() {
                return;
            }
            if merge_offset(sym, rela.r_addend).is_none() {
                return;
            }
            sink.edge(GcEdge::local(target_section));
        });
        // A tool may reorder relocations. Sort that rare
        // stream once: partitioning an unsorted view can
        // attach another FDE's edges and retain dead code.
        let mut reordered = Vec::new();
        let relas = relas.in_offset_order(&mut reordered);
        let mut cursor = 0usize;
        let mut cie_personalities: std::collections::BTreeMap<usize, Vec<u32>> = Default::default();
        for entry in bald_eh_frame_read::records(data, if obj.big_endian { Endian::Big } else { Endian::Little }) {
            let Ok(bald_eh_frame_read::Entry::Record(record)) = entry else {
                if let Ok(bald_eh_frame_read::Entry::Terminator { offset }) = entry
                    && cursor < relas.len()
                {
                    terminator_edges(obj, si, offset, &relas.slice(cursor..), sink);
                }
                break;
            };
            let below = |cursor: &mut usize, bound: usize| {
                while *cursor < relas.len() && (relas.at(*cursor).r_offset as usize) < bound {
                    *cursor += 1;
                }
                *cursor
            };
            let (lo, hi) = (below(&mut cursor, record.offset()), below(&mut cursor, record.end()));
            if record.is_cie() {
                // GNU follows personalities only from live FDEs;
                // LLD additionally roots direct CIE references.
                for r in &relas.slice(lo..hi) {
                    let sym = r.sym() as usize;
                    if sym >= obj.symbols.len() {
                        continue;
                    }
                    if sym >= obj.first_global {
                        sink.referenced(sym);
                    }
                    cie_personalities.entry(record.offset()).or_default().push(r.sym());
                    sink.personality(r.sym());
                }
            }
            if record.is_fde() {
                let frelas = &relas.slice(lo..hi);
                if let Some(first) = frelas.first() {
                    let personality = if cie_personalities.is_empty() {
                        &[][..]
                    } else {
                        record
                            .id_offset()
                            .checked_sub(record.id() as usize)
                            .and_then(|cie| cie_personalities.get(&cie))
                            .map_or(&[][..], Vec::as_slice)
                    };
                    sink.fde(first.sym());
                    sink.fde((frelas.len() - 1 + personality.len()) as u32);
                    for r in &frelas.slice(1..) {
                        sink.fde(r.sym());
                    }
                    sink.fdes(personality);
                    for r in frelas {
                        let si = r.sym() as usize;
                        if si < obj.symbols.len() && si >= obj.first_global {
                            sink.referenced(si);
                        }
                    }
                }
            }
        }
        return Ok(Some(walked));
    }
    // Debug relocations never fire as roots; ungrouped notes
    // are the intentional non-allocated exception above.
    let relas = obj.relas_for(si)?;
    if relas.is_empty() {
        return Ok(None);
    }
    let maxima = scan_rows(obj, relas, !class.alloc(), sink);
    Ok(Some(Walked::scanned(relas, maxima)))
}

/// The edges of one table, each noted at least once and seldom twice, and
/// the largest symbol index and offset in it. `note` skips relocations of
/// type 0, which an unloaded section can have.
fn scan_rows<S: Sink>(obj: &ObjectFile<'_>, relas: &Relocations<'_>, note: bool, sink: &mut S) -> (u32, u64) {
    // Exact comparisons retain colliding edges. Each section
    // needs its own edges, whichever section eventually lives.
    let mut filter = EdgeFilter::new(relas.len());
    let mut maxima = (0, 0);
    match *relas {
        Relocations::Full(rows) => {
            for rela in rows {
                scan_row(obj, *rela, note, &mut filter, sink);
                maxima = widen(maxima, *rela);
            }
        }
        Relocations::Compact(rows) => {
            for row in rows {
                let rela = row.decode();
                scan_row(obj, rela, note, &mut filter, sink);
                maxima = widen(maxima, rela);
            }
        }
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
fn terminator_edges(obj: &ObjectFile<'_>, section: usize, offset: usize, rest: &Relocations<'_>, sink: &mut impl Sink) {
    let mut pinned = false;
    for r in rest {
        if r.r_offset >= (offset + 4) as u64 {
            break;
        }
        if r.rtype() == 0 {
            continue;
        }
        let Some(edge) = symbol_edge(obj, r.sym()) else {
            continue;
        };
        let symbol = r.sym() as usize;
        if symbol >= obj.first_global {
            sink.referenced(symbol);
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
