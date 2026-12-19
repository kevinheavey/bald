//! `__unwind_info` with compressed second-level pages, as ld64 and lld
//! write it. Neighbouring entries with one encoding fold into the first;
//! the commonest encodings go in a table of at most 127 that every page
//! indexes, and each page keeps its own table for the rest. An entry is
//! then four bytes: an 8-bit encoding index above a 24-bit offset from its
//! page's first function. A page that would hold fewer entries this way
//! than a regular page holds is written regular, as lld does, so a table
//! of mostly unique (DWARF) encodings stays as large as a regular one.

use bald_macho_unwind::UnwindEntry;
use anyhow::{Context, Result, bail};
use bald_macho_types::{UNWIND_MODE_MASK, UNWIND_SECOND_LEVEL_REGULAR};
use rustc_hash::FxHashMap;

const UNWIND_SECOND_LEVEL_COMPRESSED: u32 = 3;
/// A regular page's entries: 4 KiB less its header, 8 bytes each.
const PAGE_ENTRIES: usize = (0x1000 - 8) / 8;
/// A second-level page's capacity in 32-bit words.
const PAGE_WORDS: usize = 0x1000 / 4;
/// The compressed page header: kind, then four 16-bit fields.
const HEADER_WORDS: usize = 3;
/// Encoding indexes are 8 bits: common ones first, then a page's own.
const ENCODINGS: usize = 256;
const COMMON_ENCODINGS: usize = 127;
/// An entry's offset from its page's first function is 24 bits.
const OFFSET_MASK: u64 = 0x00ff_ffff;
/// `UNWIND_X86_64_MODE_STACK_IND` (and i386's): the unwinder reads the
/// stack size from the function's `sub` at the entry's address, so two
/// functions cannot share an entry.
const X86_MODE_STACK_IND: u32 = 0x0300_0000;

/// Whether `next` can fold into the entry `first` starts, the one before
/// it: one encoding (which carries the personality) and no LSDA, whose
/// offsets the personality reads from the function's start.
pub fn folds(first: &UnwindEntry, next: &UnwindEntry, x86: bool) -> bool {
    first.encoding == next.encoding
        && first.lsda_off.is_none()
        && next.lsda_off.is_none()
        && !(x86 && next.encoding & UNWIND_MODE_MASK == X86_MODE_STACK_IND)
}

/// Whether an entry with `encoding` and no LSDA can fold at all.
pub fn foldable(encoding: u32, x86: bool) -> bool {
    !(x86 && encoding & UNWIND_MODE_MASK == X86_MODE_STACK_IND)
}

struct Page {
    first: usize,
    count: usize,
    /// Its own encodings, indexed after the common ones; `None` when the
    /// page is regular.
    locals: Option<Vec<u32>>,
}

impl Page {
    fn size(&self) -> usize {
        match &self.locals {
            Some(locals) => 4 * HEADER_WORDS + 4 * self.count + 4 * locals.len(),
            None => 8 + 8 * self.count,
        }
    }
}

/// Encode `entries`, sorted by `func_off`, as [`bald_macho_unwind::encode`] does, but
/// folded and in compressed pages where those hold more.
pub fn encode(entries: &[UnwindEntry], personalities: &[u32], end_off: u32, x86: bool) -> Result<Vec<u8>> {
    if entries.windows(2).any(|pair| pair[0].func_off >= pair[1].func_off) {
        bail!("Mach-O compact-unwind entries are not strictly ordered");
    }
    if let Some(last) = entries.last()
        && end_off < last.func_off
    {
        bail!("Mach-O compact-unwind sentinel precedes the final function");
    }
    if entries.is_empty() {
        return Ok(Vec::new());
    }
    let mut folded: Vec<&UnwindEntry> = Vec::with_capacity(entries.len());
    for entry in entries {
        if folded.last().is_none_or(|first| !folds(first, entry, x86)) {
            folded.push(entry);
        }
    }
    // Each DWARF entry carries its own FDE's offset. With 256 of them no
    // page can index them all, and lld writes nearly every page regular:
    // write them all regular, without the table they would not use.
    let dwarf = if x86 { 0x0400_0000 } else { 0x0300_0000 };
    if folded.iter().filter(|entry| entry.encoding & UNWIND_MODE_MASK == dwarf).nth(ENCODINGS - 1).is_some() {
        let pages = (0..folded.len())
            .step_by(PAGE_ENTRIES)
            .map(|first| Page { first, count: PAGE_ENTRIES.min(folded.len() - first), locals: None })
            .collect();
        return write(&folded, Vec::new(), &FxHashMap::default(), pages, personalities, end_off);
    }

    // The commonest encodings, ties to the smaller.
    let mut encodings: Vec<u32> = folded.iter().map(|entry| entry.encoding).collect();
    encodings.sort_unstable();
    let mut counted: Vec<(u32, usize)> = Vec::new();
    for encoding in encodings {
        match counted.last_mut() {
            Some((last, count)) if *last == encoding => *count += 1,
            _ => counted.push((encoding, 1)),
        }
    }
    counted.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    counted.truncate(COMMON_ENCODINGS);
    let common: Vec<u32> = counted.into_iter().map(|(encoding, _)| encoding).collect();
    let common_index: FxHashMap<u32, usize> = common.iter().enumerate().map(|(index, &e)| (e, index)).collect();

    // Each page takes entries while they fit its words, lie within 24 bits
    // of its first function, and find an encoding index.
    let mut pages: Vec<Page> = Vec::new();
    let mut at = 0;
    while at < folded.len() {
        let first = at;
        let reach = u64::from(folded[first].func_off) + OFFSET_MASK;
        let mut locals: Vec<u32> = Vec::new();
        let mut local_index: FxHashMap<u32, usize> = FxHashMap::default();
        let mut words = PAGE_WORDS - HEADER_WORDS;
        while words >= 1 && at < folded.len() {
            let entry = folded[at];
            if u64::from(entry.func_off) >= reach {
                break;
            }
            if common_index.contains_key(&entry.encoding) || local_index.contains_key(&entry.encoding) {
                words -= 1;
            } else if words >= 2 && common.len() + locals.len() < ENCODINGS {
                local_index.insert(entry.encoding, common.len() + locals.len());
                locals.push(entry.encoding);
                words -= 2;
            } else {
                break;
            }
            at += 1;
        }
        let mut page = Page { first, count: at - first, locals: Some(locals) };
        if at < folded.len() && page.count < PAGE_ENTRIES {
            page = Page { first, count: PAGE_ENTRIES.min(folded.len() - first), locals: None };
            at = first + page.count;
        }
        pages.push(page);
    }

    // Regular pages index no common encoding: without a compressed page,
    // the table is dead weight.
    let common = if pages.iter().any(|page| page.locals.is_some()) { common } else { Vec::new() };
    write(&folded, common, &common_index, pages, personalities, end_off)
}

fn write(
    folded: &[&UnwindEntry],
    common: Vec<u32>,
    common_index: &FxHashMap<u32, usize>,
    pages: Vec<Page>,
    personalities: &[u32],
    end_off: u32,
) -> Result<Vec<u8>> {
    let lsda_count = folded.iter().filter(|entry| entry.lsda_off.is_some()).count();
    let common_off = 28usize;
    let personality_off = common_off + 4 * common.len();
    let index_off = personality_off + 4 * personalities.len();
    let index_count = pages.len() + 1;
    let lsda_off = index_off + 12 * index_count;
    let pages_off = lsda_off + 8 * lsda_count;
    let total = pages_off + pages.iter().map(Page::size).sum::<usize>();
    let word = |value: usize| -> Result<u32> {
        u32::try_from(value).context("Mach-O compact-unwind section exceeds 32-bit offsets")
    };
    word(total)?;

    let mut out = Vec::with_capacity(total);
    let w32 = |out: &mut Vec<u8>, value: u32| out.extend_from_slice(&value.to_le_bytes());
    let w16 = |out: &mut Vec<u8>, value: usize| -> Result<()> {
        out.extend_from_slice(&u16::try_from(value).context("Mach-O unwind page field exceeds 16 bits")?.to_le_bytes());
        Ok(())
    };
    w32(&mut out, 1);
    w32(&mut out, word(common_off)?);
    w32(&mut out, word(common.len())?);
    w32(&mut out, word(personality_off)?);
    w32(&mut out, word(personalities.len())?);
    w32(&mut out, word(index_off)?);
    w32(&mut out, word(index_count)?);
    for &encoding in &common {
        w32(&mut out, encoding);
    }
    for &personality in personalities {
        w32(&mut out, personality);
    }
    let (mut page_at, mut lsdas_before) = (pages_off, 0usize);
    for page in &pages {
        w32(&mut out, folded[page.first].func_off);
        w32(&mut out, word(page_at)?);
        w32(&mut out, word(lsda_off + 8 * lsdas_before)?);
        page_at += page.size();
        let entries = &folded[page.first..page.first + page.count];
        lsdas_before += entries.iter().filter(|entry| entry.lsda_off.is_some()).count();
    }
    w32(&mut out, end_off);
    w32(&mut out, 0);
    w32(&mut out, word(pages_off)?);
    for entry in folded {
        if let Some(lsda) = entry.lsda_off {
            w32(&mut out, entry.func_off);
            w32(&mut out, lsda);
        }
    }
    for page in &pages {
        let entries = &folded[page.first..page.first + page.count];
        match &page.locals {
            Some(locals) => {
                w32(&mut out, UNWIND_SECOND_LEVEL_COMPRESSED);
                w16(&mut out, 4 * HEADER_WORDS)?;
                w16(&mut out, page.count)?;
                w16(&mut out, 4 * HEADER_WORDS + 4 * page.count)?;
                w16(&mut out, locals.len())?;
                let base = entries[0].func_off;
                let local_index: FxHashMap<u32, usize> =
                    locals.iter().enumerate().map(|(index, &local)| (local, common.len() + index)).collect();
                for entry in entries {
                    let index = *(common_index.get(&entry.encoding))
                        .or_else(|| local_index.get(&entry.encoding))
                        .context("Mach-O unwind page lost an encoding")?;
                    // The page's 24-bit reach was checked as it filled.
                    w32(&mut out, (word(index)? << 24) | (entry.func_off - base));
                }
                for &local in locals {
                    w32(&mut out, local);
                }
            }
            None => {
                w32(&mut out, UNWIND_SECOND_LEVEL_REGULAR);
                w16(&mut out, 8)?;
                w16(&mut out, page.count)?;
                for entry in entries {
                    w32(&mut out, entry.func_off);
                    w32(&mut out, entry.encoding);
                }
            }
        }
    }
    if out.len() != total {
        bail!("Mach-O compressed unwind plan sized {total} bytes, but encoding produced {}", out.len());
    }
    Ok(out)
}

/// What [`size_bound`] needs, each an upper bound over the entries
/// [`encode`] will be given.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Entries once folded: maximal runs of foldable equal encodings.
    pub runs: usize,
    /// Distinct encodings.
    pub encodings: usize,
    pub lsdas: usize,
    pub personalities: usize,
    /// From the first function to the last entry, in bytes.
    pub span: u64,
}

/// An upper bound on [`encode`]'s output size.
///
/// Every page but the last holds at least a regular page's 511 entries
/// (a compressed page that holds fewer is written regular), so there are
/// at most `runs / 511` pages, rounded up, and a page takes at most 12
/// bytes and 8 per entry. With fewer than 256 encodings no page runs out
/// of indexes, each needs at most `encodings - 127` (or none) of its own,
/// and only a page whose next entry lies 24 bits past its first function
/// closes early and becomes regular: each such page spans 16 MiB.
pub fn size_bound(counts: Counts) -> usize {
    let Counts { runs, encodings, lsdas, personalities, span } = counts;
    if runs == 0 {
        return 0;
    }
    let pages = runs.div_ceil(PAGE_ENTRIES);
    let common = encodings.min(COMMON_ENCODINGS);
    let fixed = 28 + 4 * common + 4 * personalities + 12 * (pages + 1) + 8 * lsdas;
    let general = 12 * pages + 8 * runs;
    let body = if encodings < ENCODINGS {
        let locals = encodings - common;
        let regular = usize::try_from(span / OFFSET_MASK).map_or(pages, |early| early.min(pages));
        let compressed = 4 * PAGE_WORDS * regular + 12 * pages + 4 * runs + 4 * pages * locals;
        compressed.min(general)
    } else {
        general
    };
    fixed + body
}
