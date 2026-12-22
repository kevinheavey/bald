//! Physical overlap diagnostics and page-consistent implicit script LOAD groups.
use bald_elf_types::{SHF_EXECINSTR, SHF_WRITE};
use bald_layout_merge_types::OutputSection;

/// Backwards script order cannot allocate a second file page over bytes
/// already mapped at that virtual page. Allocate in VMA order and union
/// permission groups sharing a page, preserving distinct physical deltas.
/// A loader maps a page once, with the last LOAD's permissions, so groups
/// sharing one are one LOAD with all of theirs even where that is RWE, as
/// GNU ld writes it: separate LOADs would leave the code there unexecutable
/// or the page writable all the same, and lld has no layout to match here.
/// Groups whose union would span the load image a script placed for
/// loading apart from its addresses (`AT`, `AT>`; `placed(section)`) stay
/// apart, as in lld: one LOAD over it would give that image's bytes twice,
/// the second time as this LOAD's filler. Nor can one LOAD hold sections that
/// share addresses, as banks do under `--no-check-sections`: every group then
/// keeps its script order and file pages, as in lld.
pub fn backwards_pages(
    groups: &mut Vec<Vec<(usize, usize)>>,
    outputs: &[OutputSection],
    pages: bald_arithmetic::Pow2Alignment,
    placed: &dyn Fn(usize) -> bool,
) -> bool {
    let mut ordered: Vec<(usize, Vec<(usize, usize)>)> = std::mem::take(groups).into_iter().enumerate().collect();
    let mut loaded: Vec<(u64, u64)> = (ordered.iter().flat_map(|(_, group)| group))
        .map(|&(_, s)| &outputs[s])
        .filter(|output| !output.is_nobits() && output.size != 0)
        .map(|output| (output.addr, output.addr.saturating_add(output.size)))
        .collect();
    loaded.sort_unstable();
    if loaded.windows(2).any(|pair| pair[1].0 < pair[0].1) {
        groups.extend(ordered.into_iter().map(|(_, group)| group));
        return false;
    }
    ordered.sort_by_key(|(_, group)| outputs[group[0].1].addr);
    // Each group's loaded bytes, by load address: (start, end, script
    // index, load address less address).
    let images: Vec<(u64, u64, usize, u64)> = ordered
        .iter()
        .flat_map(|(index, group)| {
            let loaded = move |&&(_, s): &&(usize, usize)| !outputs[s].is_nobits() && outputs[s].size != 0;
            group.iter().filter(loaded).filter(|&&(_, s)| placed(s)).map(move |&(_, s)| {
                let start = outputs[s].lma.get();
                (start, start.saturating_add(outputs[s].size), *index, start.wrapping_sub(outputs[s].addr))
            })
        })
        .collect();
    let span = |group: &[(usize, usize)]| {
        let loaded = group.iter().filter(|&&(_, s)| !outputs[s].is_nobits() && outputs[s].size != 0);
        loaded.fold((u64::MAX, 0), |(low, high), &(_, s)| {
            let start = outputs[s].lma.get();
            (low.min(start), high.max(start.saturating_add(outputs[s].size)))
        })
    };
    // The script indices of the groups each merged group holds.
    let mut members: Vec<Vec<usize>> = Vec::with_capacity(ordered.len());
    let mut merged: Vec<Vec<(usize, usize)>> = Vec::with_capacity(ordered.len());
    let mut end = 0u64;
    let mut coalesced = false;
    for (index, group) in ordered {
        let first = &outputs[group[0].1];
        let group_end = group.iter().map(|&(_, s)| outputs[s].addr.saturating_add(outputs[s].size)).max().unwrap();
        if let Some(previous) = merged.last_mut() {
            let lead = &outputs[previous[0].1];
            let same_page = pages.align_down(end.saturating_sub(1)) >= pages.align_down(first.addr);
            let own = members.last().unwrap();
            let ((low, high), (from, to)) = (span(previous), span(&group));
            let (low, high) = (low.min(from), high.max(to));
            let delta = lead.lma.get().wrapping_sub(lead.addr);
            let covers = || {
                images.iter().any(|&(start, end, other, apart)| {
                    apart != delta && other != index && !own.contains(&other) && start < high && low < end
                })
            };
            // lld keeps script-adjacent groups of one permission apart when the
            // later one continues forward: no loader conflict, and a NOLOAD
            // between them stays unloaded. One placed back on an earlier
            // page would map other file bytes over it.
            let perm = |g: &[(usize, usize)]| {
                g.iter().fold(0, |p, &(_, s)| p | outputs[s].flags & (SHF_WRITE | SHF_EXECINSTR))
            };
            let adjacent = own.last().is_some_and(|&last| last + 1 == index)
                && perm(previous) == perm(&group)
                && first.addr >= end;
            if same_page
                && !adjacent
                && lead.lma.get().wrapping_sub(lead.addr) == first.lma.get().wrapping_sub(first.addr)
                && !covers()
            {
                members.last_mut().unwrap().push(index);
                previous.extend(group);
                coalesced = true;
                end = end.max(group_end);
                continue;
            }
        }
        end = group_end;
        members.push(vec![index]);
        merged.push(group);
    }
    for group in &mut merged {
        group.sort_by_key(|&(_, s)| outputs[s].addr);
    }
    *groups = merged;
    coalesced
}

pub fn original_lmas(group: &[(usize, usize)], outputs: &[OutputSection], diagnostics: &mut Vec<(bool, String)>) {
    let mut previous: Option<(usize, u128)> = None;
    for &(_, index) in group {
        let section = &outputs[index];
        if section.is_nobits() || section.size == 0 {
            continue;
        }
        let start = u128::from(section.lma.get());
        let end = start + u128::from(section.size);
        if let Some((prior, prior_end)) = previous
            && start < prior_end
        {
            diagnostics.push((
                true,
                format!(
                    "section {} LMA [{start:#x},{:#x}] overlaps section {} LMA [{:#x},{:#x}]",
                    String::from_utf8_lossy(&section.name),
                    end - 1,
                    String::from_utf8_lossy(&outputs[prior].name),
                    outputs[prior].lma.get(),
                    prior_end - 1
                ),
            ));
        }
        if previous.is_none_or(|(_, prior_end)| end > prior_end) {
            previous = Some((index, end));
        }
    }
}

/// A LOAD with nothing in the file that starts on the previous LOAD's last
/// page breaks the image: Linux maps zero pages over a `p_filesz == 0` LOAD
/// from its address rounded down to a page, wiping the previous LOAD's bytes
/// there (`.dynamic`, `.got`). Such a group (`shares_page`: it began on the
/// previous LOAD's page) joins the previous LOAD, empty sections with it, as
/// GNU ld and `-z norelro` lay them out.
pub fn join_fileless_shared_pages(
    groups: &mut Vec<Vec<(usize, usize)>>,
    shares_page: &[bool],
    outputs: &[OutputSection],
) {
    for index in (1..groups.len()).rev() {
        if shares_page[index] && groups[index].iter().all(|&(_, s)| outputs[s].is_nobits() || outputs[s].size == 0) {
            let group = groups.remove(index);
            groups[index - 1].extend(group);
        }
    }
}
