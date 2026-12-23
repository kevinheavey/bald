//! LOADs whose given addresses put them on one page, mapped as one.
use crate::conflict;
use bald_address_domains::FileOffset;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{PF_W, PF_X, SHF_ALLOC};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;

/// The LOADs `join` made of others.
#[derive(Default, Debug, PartialEq, Eq)]
pub(crate) struct Joined {
    /// How many LOADs there are fewer.
    pub(crate) loads: u64,
    /// The first sections of two that make a LOAD writable and executable.
    pub(crate) writable_code: Option<[String; 2]>,
    /// The sections in the order of their LOADs' addresses, where another's
    /// were between those of two joined.
    pub(crate) order: Option<Vec<OutputSectionId>>,
}

/// Maps LOADs that share a page, where one would map over the other, as one
/// with the permissions of both: a page has only one mapping. The lower LOAD
/// keeps its place in the file, up to whose `end` others may move. LOADs that
/// overlap stay apart, and unless `reorder` so do two with another's sections
/// between theirs in `order`.
pub(crate) fn join(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    segments: &mut Vec<Segment>,
    (page, lld, reorder): (u64, bool, bool),
    end: &mut u64,
) -> Joined {
    let mut joined = Joined::default();
    // LOADs that share a page of the file may leave no room there for the
    // bytes of one that shares none, which then move: with one, join all.
    if conflict(segments, page, lld, false).is_none() && !file_ranges_overlap(outsecs) {
        return joined;
    }
    while let Some((low_index, high_index)) = conflict(segments, page, lld, true) {
        let (low, high) = (&segments[low_index], &segments[high_index]);
        let sections = joined.order.as_deref().unwrap_or(order);
        let Some((first, last)) = positions(outsecs, sections, low, high) else {
            if !reorder || joined.order.is_some() {
                break;
            }
            joined.order = Some(by_address(outsecs, order, segments));
            continue;
        };
        let distance = high.vaddr - low.vaddr;
        // The headers stay at the start of the file.
        if distance < low.memsz || high.offset == 0 && high.filesz != 0 {
            break;
        }
        let both = low.flags | high.flags;
        if both & PF_W != 0 && both & PF_X != 0 && joined.writable_code.is_none() {
            let name = |segment: &Segment| {
                let section = sections.get(segment.first).filter(|_| segment.first <= segment.last);
                section.map_or_else(
                    || "ELF headers".to_owned(),
                    |id| String::from_utf8_lossy(&outsecs[id.index()].name).into_owned(),
                )
            };
            joined.writable_code = Some([name(low), name(high)]);
        }
        let mut high = segments.remove(high_index);
        let low = &mut segments[low_index - usize::from(high_index < low_index)];
        if low.filesz == 0 && high.filesz != 0 {
            // It had no bytes in the file, and so no place there.
            let offset = *end + (low.vaddr.wrapping_sub(*end) & (page - 1));
            relocate(outsecs, sections, low, offset);
        }
        relocate(outsecs, sections, &mut high, low.offset + distance);
        let align = low.align.max(high.align);
        if low.vaddr.wrapping_sub(low.offset) & align.wrapping_sub(1) == 0 {
            low.align = align;
        } else {
            low.align = page;
        }
        (low.flags, low.first, low.last) = (both, first, last);
        if high.filesz != 0 {
            low.filesz = distance + high.filesz;
        }
        low.memsz = distance + high.memsz;
        *end = (*end).max(low.offset + low.filesz);
        joined.loads += 1;
    }
    if joined.loads == 0 {
        return joined;
    }
    let sections = joined.order.as_deref().unwrap_or(order);
    let mut placed: Vec<usize> = (0..segments.len()).filter(|&index| segments[index].filesz != 0).collect();
    placed.sort_by_key(|&index| segments[index].offset);
    let mut cursor = 0u64;
    for index in placed {
        let segment = &mut segments[index];
        if let Some(behind) = cursor.checked_sub(segment.offset).filter(|&behind| behind != 0) {
            let offset = segment.offset + align_up(behind, page.max(segment.align));
            relocate(outsecs, sections, segment, offset);
        }
        cursor = segment.offset + segment.filesz;
    }
    *end = (*end).max(cursor);
    joined
}

fn file_ranges_overlap(outsecs: &[OutputSection]) -> bool {
    let mut ranges: Vec<(u64, u64)> = (outsecs.iter())
        .filter(|section| section.flags & SHF_ALLOC != 0 && section.size != 0 && !section.is_nobits())
        .map(|section| (section.offset.get(), section.offset.get().saturating_add(section.size)))
        .collect();
    ranges.sort_unstable();
    ranges.windows(2).any(|pair| pair[0].1 > pair[1].0)
}

/// `order` with each LOAD's sections where its address puts them, and
/// `segments` numbered by it. Sections that are not loaded stay last.
fn by_address(outsecs: &[OutputSection], order: &[OutputSectionId], segments: &mut [Segment]) -> Vec<OutputSectionId> {
    let mut group = (0, 0);
    let mut keyed: Vec<_> = (order.iter().enumerate())
        .map(|(position, &id)| {
            if outsecs[id.index()].flags & SHF_ALLOC == 0 {
                return ((u64::MAX, usize::MAX), position, id);
            }
            if let Some(segment) = segments.iter().find(|s| s.first <= position && position <= s.last) {
                group = (segment.vaddr, segment.first);
            }
            (group, position, id)
        })
        .collect();
    keyed.sort_by_key(|&(group, position, _)| (group, position));
    let mut now = vec![0; order.len()];
    for (position, &(_, before, _)) in keyed.iter().enumerate() {
        now[before] = position;
    }
    for segment in segments.iter_mut().filter(|s| s.first <= s.last) {
        (segment.first, segment.last) = (now[segment.first], now[segment.last]);
    }
    keyed.into_iter().map(|(.., id)| id).collect()
}

/// Whether a loader that protects the pages of the RELRO region from `start`
/// to `end` would protect others' bytes too.
pub(crate) fn relro_shares_page(outsecs: &[OutputSection], (start, end): (u64, u64), page: u64) -> bool {
    let (first, last) = (start & !(page - 1), align_up(end, page));
    outsecs.iter().any(|section| {
        let section_end = section.addr.saturating_add(section.size);
        section.flags & SHF_ALLOC != 0
            && section.size != 0
            && (section.addr < start && section_end > first || section_end > end && section.addr < last)
    })
}

/// Refuses a section whose bytes would be written over the headers that
/// begin the file.
pub(crate) fn check_headers(outsecs: &[OutputSection], headers: u64) -> anyhow::Result<()> {
    let over = outsecs.iter().find(|section| {
        section.flags & SHF_ALLOC != 0 && section.size != 0 && !section.is_nobits() && section.offset.get() < headers
    });
    let Some(section) = over else { return Ok(()) };
    Err(bald_error::invalid_invocation(format!(
        "{} at {:#x} is placed over the ELF and program headers, which take {headers:#x} bytes; place it \
         (-T, --section-start) after them, or give a lower --image-base",
        String::from_utf8_lossy(&section.name),
        section.addr,
    )))
}

/// The positions in `order` that both LOADs cover, with only sections of no
/// bytes between theirs.
fn positions(outsecs: &[OutputSection], order: &[OutputSectionId], a: &Segment, b: &Segment) -> Option<(usize, usize)> {
    if a.first > a.last {
        return Some((b.first, b.last));
    }
    if b.first > b.last {
        return Some((a.first, a.last));
    }
    let (before, after) = if a.first < b.first { (a, b) } else { (b, a) };
    let empty = |id: &OutputSectionId| outsecs[id.index()].size == 0 || outsecs[id.index()].flags & SHF_ALLOC == 0;
    order.get(before.last + 1..after.first)?.iter().all(empty).then_some((before.first, after.last))
}

fn relocate(outsecs: &mut [OutputSection], order: &[OutputSectionId], segment: &mut Segment, offset: u64) {
    if segment.first <= segment.last {
        for id in &order[segment.first..=segment.last] {
            let section = &mut outsecs[id.index()];
            if section.flags & SHF_ALLOC != 0 {
                section.offset = FileOffset::new(offset.wrapping_add(section.addr.wrapping_sub(segment.vaddr)));
            }
        }
    }
    segment.offset = offset;
}
