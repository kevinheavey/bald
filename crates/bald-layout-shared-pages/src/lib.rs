//! LOADs whose given addresses put them on one page.

mod join;

use bald_args_diagnostics::Diagnostics;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;

/// How [`settle`] treats LOADs that share a page.
pub struct Rules {
    pub page: u64,
    pub lld: bool,
    /// Whether to join them: not while room for patches may be what brought
    /// them together.
    pub join: bool,
    /// Whether that may change the order of the sections.
    pub reorder: bool,
    /// The size of the ELF and program headers.
    pub headers: u64,
}

/// What [`settle`] changed besides the sections and LOADs.
#[derive(Default)]
pub struct Settled {
    pub unused_phdrs: u64,
    /// The order of the sections, if other than it was.
    pub order: Option<Vec<OutputSectionId>>,
}

/// Joins the LOADs that share a page where one would map over the other, up
/// to whose file `end` others may move, and refuses what cannot be mapped.
/// A RELRO region whose pages then have others' bytes too is dropped.
pub fn settle(
    diagnostics: &Diagnostics,
    (outsecs, order): (&mut [OutputSection], &[OutputSectionId]),
    segments: &mut Vec<Segment>,
    rules: &Rules,
    (relro_start, relro_end): (&mut Option<u64>, u64),
    end: &mut u64,
) -> anyhow::Result<Settled> {
    let &Rules { page, lld, .. } = rules;
    let mut settled = Settled::default();
    if rules.join {
        let joined = join::join(outsecs, order, segments, (page, lld, rules.reorder), end);
        if let Some([low, high]) = joined.writable_code {
            diagnostics.warn(format_args!(
                "{low} and {high} share a {page:#x}-byte page, so one LOAD segment makes both writable and \
                 executable; place them (-T, --section-start) at least a page apart, or give a smaller \
                 -z max-page-size if the target's pages are smaller"
            ));
        }
        settled = Settled { unused_phdrs: joined.loads, order: joined.order };
        // Protecting the region would protect its page's other bytes.
        if joined.loads != 0
            && relro_start.is_some_and(|start| join::relro_shares_page(outsecs, (start, relro_end), page))
        {
            *relro_start = None;
            settled.unused_phdrs += 1;
        }
    }
    check_pages(outsecs, settled.order.as_deref().unwrap_or(order), segments, page, lld)?;
    join::check_headers(outsecs, rules.headers)?;
    Ok(settled)
}

/// The lowest two LOADs that share a page where one would map over the other,
/// the lower first. A shared page must preserve both their file mapping and
/// every permission the earlier payload needs. Later mappings may add
/// permissions. With `any`, all that share a page count.
fn conflict(segments: &[Segment], page: u64, lld: bool, any: bool) -> Option<(usize, usize)> {
    // LLD allows explicitly placed payload to overlay mapped ELF headers.
    // Exclude only the header-only mapping: it must not hide a conflicting
    // pair of payload LOADs when its own end extends beyond the first one.
    let mut loads: Vec<usize> = (0..segments.len())
        .filter(|&i| {
            let seg = &segments[i];
            seg.memsz > 0 && !(lld && seg.first > seg.last && seg.offset == 0)
        })
        .collect();
    loads.sort_by_key(|&i| segments[i].vaddr);
    let (&first, rest) = loads.split_first()?;
    let mut lowest = first;
    for &next in rest {
        let (low, high) = (&segments[lowest], &segments[next]);
        let low_end = align_up(low.vaddr.saturating_add(low.memsz), page);
        if high.vaddr & !(page - 1) < low_end
            && (any
                || low.flags & !high.flags != 0 && low.first <= low.last && high.first <= high.last
                || low.offset.wrapping_sub(low.vaddr) != high.offset.wrapping_sub(high.vaddr)
                // Where the lower one's zeros end, the higher one's page has
                // what is in the file.
                || low.memsz > low.filesz && high.filesz != 0
                // The kernel maps a LOAD without file bytes as zero pages
                // from its first page, erasing the file bytes before it.
                || high.filesz == 0 && low.filesz != 0 && high.vaddr & !(page - 1) < align_up(low.vaddr + low.filesz, page))
        {
            return Some((lowest, next));
        }
        if high.vaddr.saturating_add(high.memsz) > low.vaddr.saturating_add(low.memsz) {
            lowest = next;
        }
    }
    None
}

/// Refuses LOADs that share a page and could not be mapped as one
/// ([`join::join`]).
pub fn check_pages(
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    segments: &[Segment],
    page: u64,
    lld: bool,
) -> anyhow::Result<()> {
    let Some((low, high)) = conflict(segments, page, lld, false) else { return Ok(()) };
    let (low, high) = (&segments[low], &segments[high]);
    let name = |seg: &Segment| {
        if seg.first > seg.last {
            return "ELF headers".to_owned();
        }
        String::from_utf8_lossy(&outsecs[order[seg.first].index()].name).into_owned()
    };
    Err(bald_error::invalid_invocation(format!(
        "the LOAD segment of {} [{:#x}, {:#x}) and the one of {} [{:#x}, {:#x}) share \
         a {page:#x}-byte page, which one would map over the other; place them \
         (-T, --section-start) at least a page apart",
        name(low),
        low.vaddr,
        low.vaddr + low.memsz,
        name(high),
        high.vaddr,
        high.vaddr + high.memsz,
    )))
}
