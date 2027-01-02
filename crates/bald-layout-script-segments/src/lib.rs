//! The LOAD segments of a script-laid-out image, mapped from the sections
//! the way GNU ld maps them (BFD's `_bfd_elf_map_sections_to_segments`):
//! the allocated sections in load-address order, a new segment where the
//! address-to-load-address difference changes, where the next section would
//! overlap or skip a whole page, where loaded bytes follow a NOBITS section,
//! where the `MEMORY` region changes, and — off a shared page — where code
//! meets non-code under `-z separate-code` or a writable section follows
//! read-only ones. Run as ld.lld, a segment also ends — off a shared page —
//! where the permissions change, as lld's `createPhdrs` ends one, and where
//! the RELRO sections end ([`bald_layout_script_relro`]). Under
//! `-N`/`-n`, neither code nor writability ends a segment. In ld.lld mode
//! skipped pages also count as contiguous and `-N` makes every section RWX.

pub mod lld;

use anyhow::Result;
use bald_address_domains::{FileOffset, Lma};
use bald_elf_types::{PF_R, PF_W, PF_X, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_layout_placement_rules::{Paging, SegmentRules};
use bald_layout_script_groups::{backwards_pages, original_lmas};
use bald_layout_script_output::{congruent, is_tbss};
use bald_layout_script_phdr::load_groups_at;
use bald_script_sections::Sections;

/// How a script's image maps to segments: the page size, and where
/// segments end ([`SegmentRules`]).
#[derive(Clone, Copy)]
pub struct SegmentPolicy<'a> {
    pub anchors: &'a [i64],
    /// LOAD slots already reserved and target PHDR width for removed LLD headers.
    pub header_reserve: (u64, u64),
    pub physical: &'a [Option<bald_layout_script_phdr::bases::Physical>],
    pub headerless: bool,
    pub page: u64,
    pub rules: SegmentRules,
    /// The headers must be loaded (the image has a PT_PHDR).
    pub load_headers: bool,
    /// The script, whose `PHDRS` LOADs, when it declares them, are the
    /// segments: their sections go in the file by load address, as ld
    /// lays out a segment (offset = p_offset + lma - p_paddr).
    pub script: &'a Sections,
    /// The `MEMORY` regions: ld starts a new segment where the region changes.
    pub regions: &'a [bald_script_symbol_types::snapshots::Region],
    pub assigned_regions: &'a [Option<usize>],
    /// Where `DATA_SEGMENT_RELRO_END` took `.` (from, to): run as ld.lld,
    /// its `.relro_padding` fills that, a RELRO section of its own.
    pub relro_padding: Option<(u64, u64)>,
    /// GNU ld: the empty output sections its section table keeps, by
    /// section index. ld maps them to segments like any other, so one can
    /// make a LOAD of its own (and count in `SIZEOF_HEADERS`).
    pub kept_empty: Option<&'a [bool]>,
}

/// The segments of a script's image: the LOADs, the file offset past the
/// loaded image, the address past it, and — run as ld.lld with its RELRO
/// rule ([`bald_layout_placement_rules::LldSegments::relro`]) — the PT_GNU_RELRO
/// region.
pub struct Laid {
    pub address_diagnostics: Vec<(bool, String)>,
    pub segments: Vec<Segment>,
    pub file_end: u64,
    pub image_end: u64,
    pub relro: Option<bald_layout_script_state::RelroBounds>,
}

/// Simple INSERT fragments retain built-in geometry; collect all their final RELRO runs too.
pub fn insert_relro(
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    script: &Sections,
    now: bool,
    page: u64,
) -> Option<bald_layout_script_state::RelroBounds> {
    let mut run = bald_layout_script_relro::Run::default();
    let got = bald_layout_script_relro::got_host(outputs, script);
    let commands = script.relro_commands();
    for &id in order {
        let section = &outputs[id];
        if section.flags & SHF_ALLOC != 0 && section.size != 0 {
            run.step(
                section,
                now,
                got == Some(id.index()) || section.script_index().is_some_and(|command| commands.contains(&command)),
                Some(page),
            );
        }
    }
    run.bounds()
}

/// Lay out the LOAD segments, giving every allocated section its file
/// offset.
pub fn layout(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    headers_size: u64,
    base: u64,
    policy: SegmentPolicy<'_>,
) -> Result<Laid> {
    layout_retained(outsecs, order, headers_size, base, policy, &Default::default())
}

// A physical AT base includes the mapped header prefix. Count it once,
// whether placement already lowered the segment's VMA or not.
#[inline(always)]
fn load_cursor(
    segment: &mut Segment,
    addr: u64,
    lld: bool,
    group_physical: &[Option<bald_layout_script_phdr::bases::Physical>],
    group_index: usize,
) -> u128 {
    if !lld && let Some(physical) = group_physical.get(group_index).copied().flatten() {
        let prefix = physical.headers.filter(|_| segment.vaddr == addr).map(|at| segment.offset.saturating_sub(at));
        segment.paddr = physical.address.wrapping_add(prefix.unwrap_or(0));
    }
    u128::from(segment.paddr) + u128::from(addr - segment.vaddr)
}

/// A TLS-only allocation has neither a load end nor a segment end.
struct LoadExtent<'a>(&'a OutputSection);
impl<'a> LoadExtent<'a> {
    fn of(section: &'a OutputSection) -> Option<Self> {
        (!is_tbss(section)).then_some(Self(section))
    }
    fn advance(self, cursor: &mut u128) {
        *cursor = u128::from(self.0.lma.get()) + u128::from(self.0.size);
    }
    fn memory_end(self) -> u64 {
        // A section may end exactly at 2^64.
        self.0.addr.wrapping_add(self.0.size)
    }
}

// The cursor includes the LOAD's header prefix and may already be past
// the address space. Keep that error distinct from file offset overflow.
#[inline(always)]
fn declared_offset(
    section: &mut OutputSection,
    lma_end: &mut u128,
    paddr: u64,
    offset: u64,
) -> Result<Option<u64>, std::num::TryFromIntError> {
    section.lma = Lma::new(u64::try_from(u128::from(section.lma.get()).max(*lma_end))?);
    // TLS NOBITS occupies only the thread block. Neither its aligned
    // start nor its size advances the load cursor.
    if let Some(extent) = LoadExtent::of(section) {
        extent.advance(lma_end);
    }
    Ok(offset.checked_add(section.lma.get().wrapping_sub(paddr)))
}

#[inline(always)]
fn sort_for_loads(sections: &mut [(usize, usize)], outsecs: &[OutputSection]) {
    // BFD's TOEND: an empty NOBITS section sorts as a loaded one (PR 26907).
    let to_end = |o: &OutputSection| o.is_nobits() && o.flags & SHF_TLS == 0 && o.size != 0;
    let load_size = |o: &OutputSection| if o.is_nobits() { 0 } else { o.size };
    sections.sort_by(|&(pa, a), &(pb, b)| {
        let (a, b) = (&outsecs[a], &outsecs[b]);
        (a.lma, a.addr, to_end(a), load_size(a), pa).cmp(&(b.lma, b.addr, to_end(b), load_size(b), pb))
    });
}

struct LoadTail {
    last: Option<(u64, u64, u64, bool)>,
    writable: bool,
    executable: bool,
    lead_perm: u32,
}

/// Whether the next member starts a LOAD and shares the previous LOAD's page.
#[inline(always)]
fn load_boundary(
    LoadTail { last, writable, executable, lead_perm }: LoadTail,
    (o, loaded): (&OutputSection, bool),
    pages: bald_arithmetic::Pow2Alignment,
    rules: SegmentRules,
    region_break: bool,
    relro_end: bool,
    has_at: impl FnOnce() -> bool,
) -> (bool, bool) {
    let mut on_shared_page = false;
    let new_segment = match last {
        None => true,
        Some((last_lma, last_vma, last_size, last_loaded)) => {
            let end = last_lma.wrapping_add(last_size);
            let next_page = pages.wrapping_align_up(end).wrapping_add(pages.get());
            if region_break
                || last_lma.wrapping_sub(last_vma) != o.lma.get().wrapping_sub(o.addr)
                || o.lma.get() < end
                || end < last_lma
                || o.addr < last_vma
            {
                true
            } else {
                let paged = rules.paging == Paging::Demand;
                let shared = pages.align_down(end.wrapping_sub(1)) == pages.align_down(o.lma.get());
                if paged && shared {
                    // LLD keeps permission boundaries even on one page (firmware
                    // loaders read them); GNU coalesces the page into one LOAD.
                    on_shared_page = true;
                    relro_end || rules.lld.is_some_and(|l| l.breaks(lead_perm, o.perm_for(true)))
                } else {
                    // A whole page skipped (LLD's LOAD spans the gap).
                    let skips = ((next_page > last_lma && next_page <= o.lma.get()) && rules.lld.is_none())
                        || (!last_loaded && loaded && rules.lld.is_none());
                    let page_rules = paged
                        && ((rules.separate_code
                            && rules.lld.is_none()
                            && executable != (o.flags & SHF_EXECINSTR != 0))
                            || (!writable && o.flags & SHF_WRITE != 0));
                    let lld = (!paged || !shared)
                        && rules.paging != Paging::OMagic
                        && (rules.lld).is_some_and(|lld| lld.breaks(lead_perm, o.perm_for(true)));
                    relro_end || skips || page_rules || lld || rules.lld.is_some() && has_at()
                }
            }
        }
    };
    (new_segment, on_shared_page)
}

// Keep the rejected size for the diagnostic. All repeated masks and
// scalar page calculations below must use the same validated value.
#[inline(always)]
fn script_pages(page: u64) -> Result<bald_arithmetic::Pow2Alignment, u64> {
    bald_arithmetic::Pow2Alignment::new(page).ok_or(page)
}

/// A LOAD starts at its first section's address. Empty sections that lead one
/// far below its first bytes would have it span whatever another LOAD places
/// between (`AT>` sorts that one elsewhere), and the loader would then lay
/// this LOAD's filler or zeros over it. Such empty sections belong to no
/// LOAD. GNU ld does this for some of these layouts and overlaps the others.
fn detach_leading_empties(groups: &mut [Vec<(usize, usize)>], outsecs: &[OutputSection], sections: &[(usize, usize)]) {
    let occupies = |o: &OutputSection| o.size != 0 && !is_tbss(o);
    for group in groups {
        let Some(at) = group.iter().position(|&(_, s)| occupies(&outsecs[s])).filter(|&at| at != 0) else {
            continue;
        };
        let (start, end) = (outsecs[group[0].1].addr, outsecs[group[at].1].addr);
        let covered = |&(_, s): &(usize, usize)| {
            let o = &outsecs[s];
            occupies(o) && o.addr < end && start < o.addr.saturating_add(o.size)
        };
        if start < end && sections.iter().any(covered) {
            group.drain(..at);
        }
    }
}

fn layout_retained(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    headers_size: u64,
    base: u64,
    policy: SegmentPolicy<'_>,
    retention: &bald_script_empty_policy::Retention,
) -> Result<Laid> {
    let pages = match script_pages(policy.page) {
        Ok(pages) => pages,
        Err(page) => {
            return Err(bald_error::internal(format!(
                "internal error: script segment page size {page} is not a power of two"
            )));
        }
    };
    let page = pages.get();
    if let Some(missing) = order.iter().find(|o| o.index() >= outsecs.len()) {
        return Err(bald_error::internal(format!(
            "internal error: script segment order names missing output section {}",
            missing.index()
        )));
    }
    // (position in `order`, section index) of allocated sections with bytes, in
    // ld's order: LMA, address, NOBITS after loaded at one address, smaller first.
    let mut sections: Vec<(usize, usize)> = order
        .iter()
        .enumerate()
        .map(|(position, o)| (position, o.index()))
        .filter(|&(_, s)| {
            outsecs[s].flags & SHF_ALLOC != 0
                && (outsecs[s].size != 0
                    || if policy.script.lld {
                        !lld::absent(&outsecs[s], policy.script, retention)
                    } else {
                        policy.kept_empty.is_some_and(|kept| kept.get(s).copied().unwrap_or(false))
                    })
        })
        .collect();
    if !policy.script.lld {
        sort_for_loads(&mut sections, outsecs);
    }
    let mut groups: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut shares_page = Vec::new(); // Per group: it began on the previous LOAD's page.
    let mut backwards = false;
    let (mut writable, mut executable, mut lead_perm) = (false, false, 0);
    let mut last: Option<(u64, u64, u64, bool)> = None; // (lma, vma, size, loaded)
    let lld_relro = policy.rules.lld.and_then(|lld| lld.relro);
    let mut relro = bald_layout_script_relro::Run::default();
    let hosts = lld_relro.map_or([None; 2], |now| bald_layout_script_relro::relro_hosts(outsecs, policy.script, now));
    let script_relro = policy.script.relro_commands();
    let mut padding = policy.relro_padding.filter(|&(from, to)| from < to);
    let mut last_region = None;
    let mut last_lma_region = None;
    for &(position, s) in &sections {
        let o = &outsecs[s];
        // TLS NOBITS occupies the thread block, not the process image. It
        // neither starts a LOAD nor changes the previous file-backed end; nor does an empty GNU
        // section inside the previous one (BFD moves its LMA to that LOAD's end, past overlap).
        let (tbss, gnu) = (is_tbss(o), policy.rules.lld.is_none());
        let same = |(lma, vma, ..): (u64, u64, u64, bool)| lma.wrapping_sub(vma) == o.lma.get().wrapping_sub(o.addr);
        if tbss || gnu && o.size == 0 && last.is_some_and(|l| same(l) && o.lma.get().wrapping_sub(l.0) < l.2) {
            if gnu
                && last.is_some_and(|l @ (_, vma, size, _)| {
                    same(l) && (!tbss || vma.wrapping_add(size).saturating_sub(1) / page == o.addr / page)
                })
                && let Some(group) = groups.last_mut()
            {
                group.push((position, s));
                writable |= o.flags & SHF_WRITE != 0;
                executable |= o.flags & SHF_EXECINSTR != 0;
            }
            continue;
        }
        // The region the walk placed the section in, as both linkers compare
        // it: an address can lie in several overlapping regions.
        let region = policy.assigned_regions.get(s).copied().flatten();
        let lma_region = o
            .script_index()
            .filter(|_| policy.script.lld)
            .and_then(|index| policy.script.commands()[index].output())
            .and_then(|description| description.lma_region.as_deref())
            .map(|name| policy.script.region_of(name));
        let lma_boundary = policy.script.lld && last.is_some() && last_lma_region != lma_region;
        last_lma_region = lma_region;
        let loaded = !o.is_nobits() || o.flags & SHF_TLS != 0;
        if let Some((from, to)) = padding.filter(|&(from, _)| o.addr >= from) {
            relro.pad(from, to);
            padding = None;
        }
        let region_break = lma_boundary || !policy.regions.is_empty() && last_region != region;
        if region_break {
            relro.leave_region();
        }
        let relro_end = match lld_relro {
            Some(now) => relro.step(
                o,
                now,
                hosts.contains(&Some(s)) || o.script_index().is_some_and(|i| script_relro.contains(&i)),
                Some(page),
            ),
            None => false,
        };
        let (new_segment, on_shared_page) = load_boundary(
            LoadTail { last, writable, executable, lead_perm },
            (o, loaded),
            pages,
            policy.rules,
            region_break,
            relro_end,
            || {
                o.script_index()
                    .and_then(|i| policy.script.commands().get(i))
                    .is_some_and(|c| matches!(c, bald_script_sections::Command::Output(output) if output.at.is_some()))
            },
        );
        if new_segment {
            backwards |= last.is_some_and(|(_, address, _, _)| o.addr < address);
            groups.push(Vec::new());
            shares_page.push(on_shared_page);
            writable = false;
            executable = false;
            lead_perm = o.perm_for(policy.rules.lld.is_some());
        }
        writable |= o.flags & SHF_WRITE != 0;
        executable |= o.flags & SHF_EXECINSTR != 0;
        let size = if is_tbss(o) { 0 } else { o.size };
        last = Some((o.lma.get(), o.addr, size, loaded));
        last_region = region;
        if let Some(group) = groups.last_mut() {
            group.push((position, s));
        }
    }
    if let Some((from, to)) = padding {
        relro.pad(from, to);
    }
    // LLD drops a zero-length LOAD. Unlike actual BSS, it maps no pages
    // and must not add its permissions to the preceding segment.
    if policy.script.lld {
        for (shared, group) in shares_page.iter_mut().zip(&groups) {
            *shared &= group.iter().any(|&(_, s)| outsecs[s].size != 0);
        }
    }
    bald_layout_script_groups::join_fileless_shared_pages(&mut groups, &shares_page, outsecs);
    // LLD removes a LOAD only after every kept section has joined it.
    // GNU ld keeps a LOAD that holds only kept empty sections.
    groups.retain(|group| {
        !policy.script.lld && policy.kept_empty.is_some() || group.iter().any(|&(_, s)| outsecs[s].size != 0)
    });
    let declared = !policy.script.phdrs().is_empty();
    if !policy.script.lld && !declared {
        detach_leading_empties(&mut groups, outsecs, &sections);
    }
    let mut group_physical = Vec::new();
    if declared {
        groups = load_groups_at(policy.script, outsecs, order, policy.anchors, policy.physical)?
            .into_iter()
            .map(|(index, group)| {
                if !policy.physical.is_empty() {
                    group_physical.push(policy.physical.get(index).copied().flatten());
                }
                group
            })
            .collect();
    }
    // No segment for a lone `.tbss` at the end.
    if !declared && groups.last().is_some_and(|g| g.len() == 1 && is_tbss(&outsecs[g[0].1])) {
        groups.pop();
    }

    let mut address_diagnostics = Vec::new();
    if declared && !policy.script.lld {
        for group in &groups {
            original_lmas(group, outsecs, &mut address_diagnostics);
        }
    }
    let mut segments: Vec<Segment> = Vec::new();
    let mut offset = headers_size;
    let gnu_omagic = policy.rules.paging == Paging::OMagic && policy.rules.lld.is_none();
    // From the lowest section, not the default base: a script's image may
    // lie wholly below it (`. = 0x10000;`).
    let mut image_end = (sections.iter()).map(|&(_, s)| outsecs[s].addr).min().unwrap_or(base);
    // Headers go in the first segment if the script left room below its first
    // section on that page (or, loaded, on pages below without wrapping past 0);
    // separate-code puts them in their own LOAD, a page lower if sharing code's.
    let first =
        if declared { groups.first().map(|g| &outsecs[g[0].1]) } else { sections.first().map(|&(_, s)| &outsecs[s]) };
    // LLD tests the lowest allocated VMA, including outputs appearing later
    // in script order, and places headers immediately below that address.
    let header_address = if policy.rules.lld.is_some() {
        order
            .iter()
            .map(|id| &outsecs[id.index()])
            .filter(|o| o.flags & SHF_ALLOC != 0 && !lld::absent(o, policy.script, retention))
            .map(|o| o.addr)
            .min()
            .unwrap_or(base)
    } else {
        first.map_or(base, |o| o.lma.get())
    };
    // INSERT and OVERWRITE_SECTIONS augment the built-in image: unlike a
    // full LLD script they cannot discard the headers when the first section
    // starts on a page.
    let mut headers_in_first = !policy.headerless
        && policy.rules.paging == Paging::Demand
        && first.is_some_and(|o| {
            header_address & (page - 1) >= headers_size
                || ((policy.rules.lld.is_none() || policy.script.insert().is_some() || policy.script.default_precedes)
                    && policy.load_headers
                    && header_address >= headers_size
                    && o.lma.get() >= headers_size
                    && o.addr >= headers_size)
        });
    if backwards
        && policy.script.lld
        && !declared
        // Not where only an empty LOAD, dropped above, did (cortex-m-rt's `.gnu.sgstubs`).
        && !groups.is_sorted_by(|a, b| a.last().is_none_or(|&(_, s)| outsecs[s].addr <= outsecs[b[0].1].addr))
        && policy.rules.paging == Paging::Demand
        && !backwards_pages(&mut groups, outsecs, pages, &|s| {
            let command = outsecs[s].script_index().and_then(|i| policy.script.commands().get(i));
            command.and_then(|c| c.output()).is_some_and(|o| o.at.is_some() || o.lma_region.is_some())
        })
        && !headers_in_first
    {
        // Sparse backwards LOADs that share no page keep LLD's file order.
        groups.sort_by_key(|group| group[0].0);
    }
    // lld keeps the headers off code with its read-only segment.
    let headers_off_code = match policy.rules.lld {
        Some(lld) => lld.rosegment,
        None => policy.rules.separate_code,
    };
    if !declared
        && !policy.headerless
        && headers_off_code
        && policy.rules.lld.is_some()
        && policy.rules.paging == Paging::Demand
        && let Some(first) = first.filter(|o| o.flags & SHF_EXECINSTR != 0)
        && let Some(lowest) = sections
            .iter()
            .map(|&(_, i)| &outsecs[i])
            .min_by_key(|o| o.addr)
            .filter(|o| o.addr < first.addr && o.addr % page >= headers_size)
    {
        let address = pages.align_down(lowest.addr);
        segments.push(Segment {
            flags: PF_R,
            first: 0,
            last: 0,
            vaddr: address,
            paddr: address,
            offset: 0,
            filesz: headers_size,
            memsz: headers_size,
            align: 0,
        });
        headers_in_first = false;
    }
    // LLD's PF_R header LOAD ends where a first section breaks from it (RW, --rosegment code).
    let (lld, code) = (policy.rules.lld, |o: &OutputSection| headers_off_code && o.flags & SHF_EXECINSTR != 0);
    let breaks = |o: &&OutputSection| lld.map_or(code(o), |lld| lld.breaks(PF_R, o.perm_for(true)));
    // LLD's dropped empty first LOAD leaves the headers to the next lead.
    let lead = groups
        .first()
        .map(|g| &outsecs[g[0].1])
        .filter(|o| lld.is_some() && first.is_some_and(|f| !std::ptr::eq(f, *o)));
    if headers_in_first && let Some(o) = first.filter(breaks).or(lead.filter(breaks)) {
        let mut header_lma = pages.align_down(header_address.wrapping_sub(headers_size));
        let shares_page = pages.align_down(header_lma + headers_size - 1) == pages.align_down(o.lma.get());
        if policy.rules.lld.is_some() || !shares_page || header_lma >= page {
            if shares_page && policy.rules.lld.is_none() {
                header_lma -= page;
            }
            segments.push(Segment {
                flags: PF_R,
                first: 0,
                last: 0,
                vaddr: if policy.rules.lld.is_some() {
                    header_lma
                } else {
                    pages.align_down(o.addr.wrapping_sub(headers_size))
                },
                paddr: header_lma,
                offset: 0,
                filesz: headers_size,
                memsz: headers_size,
                align: 0,
            });
            headers_in_first = false;
        }
    }
    // LLD computes its table before removing an empty R-header LOAD. Its
    // file extent remains reserved even when that LOAD is no longer emitted.
    if !declared
        && !policy.headerless
        && segments.is_empty()
        && !headers_in_first
        && policy.rules.lld.is_some()
        && policy.rules.paging == Paging::Demand
        && first.is_some_and(|o| o.perm().bits() != PF_R && (headers_off_code || o.flags & SHF_WRITE != 0))
    {
        let (reserved, width) = policy.header_reserve;
        if reserved != 0 {
            offset += (groups.len() as u64 + 1).saturating_sub(reserved) * width;
        }
    }
    // LLD pads after the last executable LOAD, so earlier permission
    // boundaries sharing its virtual page still map the same file page.
    let last_code =
        (!declared && policy.script.lld && policy.rules.separate_code && policy.rules.paging == Paging::Demand)
            .then(|| groups.iter().rposition(|group| group.iter().any(|&(_, s)| outsecs[s].flags & SHF_EXECINSTR != 0)))
            .flatten();
    for (group_index, group) in groups.iter().enumerate() {
        let (lead_position, lead) = group[0];
        let o = &outsecs[lead];
        let natural_alignment = group.iter().map(|&(_, s)| outsecs[s].align).max().unwrap_or(1);
        let alignment = natural_alignment.max(page);
        let (vaddr, segment_offset) = if headers_in_first && segments.is_empty() {
            // The segment starts below the section by the first offset past the
            // headers that its address allows. ld refuses a start below 0.
            let first = if policy.rules.lld.is_some() {
                o.addr - (header_address - headers_size) / page * page
            } else {
                congruent(headers_size, o.addr, alignment)
            };
            // LLD lets the headers' own load address wrap below AT(0).
            if o.addr < first || !policy.script.lld && o.lma.get() < first {
                return Err(bald_error::invalid_invocation("not enough room for program headers, try linking with -N"));
            }
            (o.addr - first, 0)
        } else {
            (o.addr, congruent(offset, o.addr, alignment))
        };
        let mut segment = Segment {
            flags: 0,
            first: lead_position,
            last: lead_position,
            vaddr,
            paddr: o.lma.get().wrapping_sub(o.addr - vaddr),
            offset: segment_offset,
            // A NOBITS-only first LOAD still carries the file-backed headers.
            filesz: if headers_in_first && segments.is_empty() { headers_size } else { 0 },
            memsz: 0,
            // Under -N/-n the widest section's, as GNU ld and lld say (the
            // offset stays congruent modulo the page, so the image loads).
            align: natural_alignment,
        };
        if declared
            && policy.script.lld
            && let Some(base) =
                bald_layout_script_phdr_members::base_after_tbss(outsecs, group.iter().map(|m| m.1), vaddr)
        {
            segment.paddr = base;
        }
        let mut lma_end =
            load_cursor(&mut segment, outsecs[lead].addr, policy.script.lld, &group_physical, group_index);
        // A declared LOAD holds the zeros of a NOBITS section ahead of a
        // loaded one in the file, where ld puts the section too.
        let last_loaded = (group.iter()).rposition(|&(_, s)| !outsecs[s].is_nobits());
        for (at, &(position, s)) in group.iter().enumerate() {
            let o = &mut outsecs[s];
            segment.first = segment.first.min(position);
            segment.last = segment.last.max(position);
            // Explicit PHDRS infer readable permissions even for PURECODE,
            // as LLD does; their FLAGS expressions remain authoritative.
            segment.flags |= o.perm_for(policy.rules.lld.is_some() && !declared);
            // GNU ld's -N makes code writable (as lld's makes all RWX).
            if gnu_omagic && o.flags & SHF_EXECINSTR != 0 {
                segment.flags |= PF_W;
            }
            // An empty section's own AT must not stretch LLD's LOAD.
            if declared && policy.script.lld && o.size == 0 {
                continue;
            }
            let section_offset = if declared {
                // NOBITS does not consume its AT> region, but does consume
                // space within a declared LOAD before subsequent bytes. TLS NOBITS
                // shares that cursor but consumes no LOAD memory.
                if !policy.script.lld && u128::from(o.lma.get()) < lma_end {
                    let name = String::from_utf8_lossy(&o.name);
                    address_diagnostics.push((false, format!("section {name}: lma adjusted to {lma_end:#x}")));
                }
                declared_offset(o, &mut lma_end, segment.paddr, segment.offset)
                    .map_err(|_| bald_error::invalid_invocation("section load address exceeds the address space"))?
            } else {
                o.addr.checked_sub(segment.vaddr).and_then(|delta| segment.offset.checked_add(delta))
            }
            .filter(|start| start.checked_add(o.size).is_some())
            .ok_or_else(|| unallocatable(&o.name))?;
            if o.is_nobits() {
                let held = declared && !is_tbss(o) && last_loaded.is_some_and(|last| at < last);
                o.offset = FileOffset::new(if held { section_offset } else { offset });
                offset = if policy.script.lld && at == 0 { offset.max(section_offset) } else { offset }; // As lld.rs.
            } else {
                o.offset = FileOffset::new(section_offset);
                let filesz = section_offset + o.size - segment.offset;
                segment.filesz = if declared || o.size == 0 { segment.filesz.max(filesz) } else { filesz };
                offset = offset.max(section_offset + o.size);
            }
            // `.tbss` takes no room in the segment, not even its address.
            if let Some(extent) = LoadExtent::of(o) {
                // `PHDRS` can put a section below its segment's start (the
                // members go by load address); no p_memsz covers it.
                if o.addr < segment.vaddr {
                    return Err(bald_error::invalid_invocation(format!(
                        "section `{}' can't be allocated in its segment: {:#x} is below \
                         the segment's start {:#x}",
                        String::from_utf8_lossy(&o.name),
                        o.addr,
                        segment.vaddr
                    )));
                }
                let end = extent.memory_end();
                segment.memsz = segment.memsz.max(end.wrapping_sub(segment.vaddr));
                image_end = image_end.max(end);
            }
        }
        if policy.rules.lld.is_some_and(|s| !s.xosegment) && segment.flags == PF_X {
            segment.flags |= PF_R;
        }
        if policy.script.lld
            && policy.rules.separate_code
            && policy.rules.paging == Paging::Demand
            && segment.flags & PF_X != 0
            && (declared || Some(group_index) == last_code)
            // A next LOAD on the same page would map it from other file bytes,
            // hiding the end of this one (LLD pads there all the same).
            && groups.get(group_index + 1).is_none_or(|next| {
                let last = segment.vaddr.wrapping_add(segment.memsz.saturating_sub(1));
                pages.align_down(outsecs[next[0].1].addr) != pages.align_down(last)
            })
        {
            offset = pages
                .checked_align_up(offset)
                .ok_or_else(|| bald_error::invalid_invocation("code file padding overflows"))?;
        }
        segments.push(segment);
    }
    // Sections outside every segment — empty ones, a lone trailing `.tbss`,
    // and those `PHDRS` put in no LOAD — sit at the end of the loaded file,
    // the loaded ones each at the next offset congruent to its address, as
    // ld places a section it found in no segment.
    let mut grouped = vec![false; outsecs.len()];
    for &(_, s) in groups.iter().flatten() {
        grouped[s] = true;
    }
    for index in order {
        let o = &mut outsecs[*index];
        if o.flags & SHF_ALLOC != 0 && !grouped[index.index()] {
            if o.size != 0 && !o.is_nobits() {
                offset = congruent(offset, o.addr, page);
                o.offset = FileOffset::new(offset);
                offset += o.size;
            } else {
                o.offset = FileOffset::new(offset);
            }
        }
    }
    if declared && policy.script.lld {
        offset = lld::offsets(outsecs, order, headers_size, &policy)?;
    }
    if policy.rules.paging == Paging::OMagic && policy.rules.lld.is_some() {
        for segment in &mut segments {
            segment.flags = PF_R | PF_W | PF_X;
        }
    }
    Ok(Laid { address_diagnostics, segments, file_end: offset, image_end, relro: relro.bounds() })
}

pub type RelroInput = (Option<(u64, u64)>, Option<(u64, u64, u64)>);

/// A reset vector can end at 4 GiB. Keep the wide location counter
/// for script expressions, then place subsequent aligned sections at
/// their target addresses before choosing LOADs. A section with its
/// own address or one that straddles the boundary must still be checked.
fn elf32_successors(outputs: &mut [OutputSection], order: &[OutputSectionId], script: &Sections) {
    const LIMIT: u64 = 1 << 32;
    let mut previous_end = None;
    for &id in order {
        let o = &mut outputs[id];
        if o.flags & SHF_ALLOC == 0 || o.size == 0 || is_tbss(o) {
            continue;
        }
        let address = o.addr;
        if (LIMIT..2 * LIMIT).contains(&address)
            && o.lma.get() == address
            && previous_end.is_some_and(|end: u64| end.checked_next_multiple_of(o.align.max(1)) == Some(address))
            && !bald_layout_script_output::pass::started(o, script, false)
            && o.script_index().is_none_or(|i| {
                script.commands()[i].output().is_some_and(|cmd| {
                    cmd.addr.is_none() && cmd.at.is_none() && cmd.region.is_none() && cmd.lma_region.is_none()
                })
            })
        {
            o.addr = address - LIMIT;
            o.lma = Lma::new(o.addr);
        }
        previous_end = address.checked_add(o.size);
    }
}

/// Final replay mapping and RELRO calculation share the segment policy.
pub fn finish(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outsecs: &mut [OutputSection],
    regions: &[bald_script_symbol_types::snapshots::Region],
    assigned_regions: &[Option<usize>],
    (relro, headers_used): (RelroInput, bool),
    symbols: bald_layout_script_state::ScriptSymbols<'_>,
    arch: bald_elf_types::Arch,
) -> Result<Laid> {
    if !inputs.assign_addresses || inputs.relocatable {
        return Ok(Laid {
            address_diagnostics: Vec::new(),
            segments: Vec::new(),
            file_end: 0,
            image_end: 0,
            relro: None,
        });
    }
    if !inputs.lld && arch.is_32bit() {
        elf32_successors(outsecs, inputs.layout.order, inputs.layout.sections);
    }
    let physical = bald_layout_script_phdr::bases::load_addresses(
        inputs.layout.sections,
        outsecs,
        symbols,
        inputs.layout.object_symbols,
        inputs.headers_size,
        inputs.layout.page,
        arch,
    )?;
    let kept = |(index, o): (usize, &OutputSection)| o.size == 0 && !inputs.stripped_output(index, o);
    let kept_empty: Option<Vec<bool>> = (!inputs.lld).then(|| outsecs.iter().enumerate().map(kept).collect());
    let mut laid = layout_retained(
        outsecs,
        inputs.layout.order,
        inputs.headers_size,
        inputs.layout.base,
        SegmentPolicy {
            anchors: inputs.anchors,
            header_reserve: (inputs.reserved_loads, bald_layout_placement::phdr_size(arch)),
            physical: &physical,
            headerless: inputs.layout.headerless,
            page: inputs.layout.page,
            rules: inputs.layout.segments,
            load_headers: inputs.layout.load_headers || headers_used,
            script: inputs.layout.sections,
            regions,
            assigned_regions,
            relro_padding: relro.1.map(|(from, to, _)| (from, to)),
            kept_empty: kept_empty.as_deref(),
        },
        &inputs.empty_retention,
    )?;
    if inputs.layout.segments.lld.and_then(|lld| lld.relro).is_none() {
        laid.relro =
            bald_layout_script_output::pass::relro_bounds(outsecs, relro, (inputs.gnu_relro_adjusted(), inputs.lld))?;
    }
    Ok(laid)
}
fn unallocatable(name: &[u8]) -> anyhow::Error {
    bald_error::invalid_invocation(format!("section `{}' can't be allocated in its segment", name.escape_ascii()))
}
