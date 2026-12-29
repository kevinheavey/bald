use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use bald_pe_section_plan::{
    Contribution, DefaultMerges, SectionPlan,
    attributes::{Overrides, standard_characteristics},
};
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

/// Merge sections as the rules say. Where each section went, by the one it
/// was in, if any moved: the contributions and their placements follow in
/// `regroup` and as they get their offsets.
pub(super) fn apply<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    plan: &mut SectionPlan<'a>,
    (defaults, arm64ec): (DefaultMerges, bool),
    attributes: &Overrides<'a>,
) -> Result<Option<Vec<OutputSectionId>>> {
    let mut rules = BTreeMap::<&'a [u8], &'a [u8]>::new();
    // COFF processes CLI options, then defaults, then input .drectve records.
    for command_line in [true, false] {
        if !command_line && (defaults != DefaultMerges::None || arm64ec) {
            // lld-link adds each default with parseMerge, which warns when a
            // user rule already sends the section elsewhere.
            let mut default = |from: &'a [u8], to: &'a [u8]| {
                let previous = *rules.entry(from).or_insert(to);
                if previous != to {
                    plan.warnings.push(
                        format!(
                            "{}={}: already merged into {}",
                            String::from_utf8_lossy(from),
                            String::from_utf8_lossy(to),
                            String::from_utf8_lossy(previous)
                        )
                        .into(),
                    );
                }
            };
            if defaults != DefaultMerges::None {
                for from in [b".idata".as_slice(), b".didat", b".edata", b".xdata", b".00cfg"] {
                    default(from, b".rdata");
                }
                default(b".bss", b".data");
            }
            // ARM64EC thunks share the EC code range in every driver.
            // Keep them there before sizing the hybrid code map.
            if arm64ec {
                default(b".wowthk", b".text");
            }
            if defaults == DefaultMerges::MinGw {
                for from in [b".ctors".as_slice(), b".dtors", b".CRT"] {
                    default(from, b".rdata");
                }
            }
        }
        for object in objects
            .iter()
            .filter(|object| (bald_coff_types::SyntheticObject::CommandLine.is(&object.name)) == command_line)
        {
            for value in object.directive_arguments(DirectiveOption::Merge) {
                let (from, to) = (value.and_then(|value| bstr::ByteSlice::split_once_str(value, "=")))
                    .with_context(|| format!("{}: /MERGE requires source=destination", object.name))?;
                ensure!(
                    !from.is_empty()
                        && !to.is_empty()
                        && !to.contains(&b'=')
                        && !from.contains(&b'$')
                        && !to.contains(&b'$'),
                    "invalid /MERGE directive in {}",
                    object.name
                );
                ensure!(
                    !matches!(from, b".rsrc" | b".reloc") && !matches!(to, b".rsrc" | b".reloc"),
                    "{}: /MERGE cannot merge .rsrc or .reloc with any section",
                    object.name
                );
                // As lld-link: the first destination stays, and another warns.
                let previous = *rules.entry(from).or_insert(to);
                if previous != to {
                    plan.warnings.push(
                        format!(
                            "{}={}: already merged into {}",
                            String::from_utf8_lossy(from),
                            String::from_utf8_lossy(to),
                            String::from_utf8_lossy(previous)
                        )
                        .into(),
                    );
                }
            }
        }
    }
    let ends = chain_ends(&rules)?;
    if defaults != DefaultMerges::None {
        // These standard outputs have canonical permissions even if their
        // only contents arrive through a default merge. Follow user chains
        // before reserving them, so /merge:.rdata=X carries the tables too.
        // As in lld-link, the first by name of the sections that merge into a
        // new section gives it its permissions: a writable one, such as
        // `.data`, must not lose them to `.rdata`.
        for (name, chars) in [(b".data".as_slice(), 0xc000_0040), (b".rdata", 0x4000_0040)] {
            let target = ends.get(name).map_or(name, |&(end, _)| end);
            if !plan.out_index.contains_key(target) {
                let id = OutputSectionId::from_usize_unchecked(plan.outsecs.len());
                let live = std::cell::OnceCell::new();
                let first = rules.keys().find_map(|&from| {
                    let end = ends.get(from).map_or(from, |&(end, _)| end);
                    Some(match from {
                        _ if end != target || from == b".bss" => return None,
                        b".data" => 0xc000_0040,
                        b".rdata" | b".idata" | b".didat" | b".edata" => 0x4000_0040,
                        _ => {
                            let &id = plan.out_index.get(from)?;
                            // Unless nothing of it is live.
                            let live = live.get_or_init(|| {
                                let mut live = vec![false; plan.outsecs.len()];
                                plan.contribution_order.iter().for_each(|&(_, out, _)| live[out.index()] = true);
                                live
                            });
                            live[id.index()].then_some(())?;
                            plan.outsecs[id.index()].chars
                        }
                    })
                });
                let chars = standard_characteristics(target).or(first).unwrap_or(chars);
                plan.outsecs.push(OutSec::unplaced(target, chars, 1, 0, false));
                plan.out_index.insert(target, id);
            }
        }
    }
    let mut resolved = Vec::with_capacity(rules.len());
    plan.deferred_merges.clear();
    for (&from, &to) in &rules {
        // lld-link: merging a section into itself does nothing, though a
        // chain through it is still a cycle.
        if from == to {
            continue;
        }
        let (target, late) = ends[from];
        // LLD keeps process-private zero storage out of shared data.
        if defaults != DefaultMerges::None && from == b".bss" {
            let permissions = attributes
                .permissions(target)
                .or_else(|| plan.out_index.get(target).map(|id| plan.outsecs[id.index()].chars))
                .unwrap_or(0);
            if permissions & 0x1000_0000 != 0 {
                continue;
            }
        }
        if late {
            // Keep directory chains behind generated storage, including chains
            // whose final name no longer identifies their readonly destination.
            plan.deferred_merges.push((from, target));
        } else {
            resolved.push((from, target));
        }
    }
    if defaults == DefaultMerges::None && !plan.deferred_merges.is_empty() {
        plan.deferred_merges.extend(resolved);
        plan.deferred_merges.sort_by_key(|(from, _)| *from);
        return Ok(None);
    }
    // Place uninitialized storage last so it cannot separate initialized data,
    // also from the data that later merges bring (/merge:.rdata=.data).
    let zeros = resolved
        .iter()
        .position(|&(from, to)| from == b".bss" && plan.deferred_merges.iter().any(|&(_, target)| target == to));
    if let Some(at) = zeros {
        plan.deferred_merges.push(resolved.remove(at));
    }
    resolved.sort_by_key(|(from, _)| *from == b".bss");
    let mut moves = vec![None; plan.outsecs.len()];
    let placed = plan.outsecs.iter().any(|section| section.size != 0);
    for (from, to) in resolved {
        let Some((source, _)) = plan.out_index.get(from).map(|&id| follow(&moves, id)) else {
            if defaults != DefaultMerges::None
                && let Some(&destination) = plan.out_index.get(to)
            {
                plan.out_index.insert(from, destination);
            }
            continue;
        };
        let destination = if let Some((id, _)) = plan.out_index.get(to).map(|&id| follow(&moves, id)) {
            id
        } else {
            // LLD renames an output when its destination does not exist.
            // Keep its identity and contribution order instead of creating
            // a new empty output and moving every input into it.
            plan.outsecs[source.index()].name = to.to_vec();
            plan.out_index.insert(to, source);
            continue;
        };
        ensure!(source != destination, "cyclic /MERGE output sections");
        let &OutSec { align: source_align, size: source_size, chars: source_chars, has_raw: source_raw, .. } =
            &plan.outsecs[source.index()];
        let source_initialized = plan.outsecs[source.index()].raw_size();
        let target = &mut plan.outsecs[destination.index()];
        let offset =
            target.size.checked_add(source_align - 1).context("merged section offset overflow")? & !(source_align - 1);
        target.initialized_size = Some(target.raw_size().max(if source_initialized == 0 {
            0
        } else {
            offset.checked_add(source_initialized).context("merged initialized size overflow")?
        }));
        target.size = offset.checked_add(source_size).context("merged section size overflow")?;
        target.align = target.align.max(source_align);
        target.has_raw |= source_raw;
        // Destination memory permissions win, matching link.exe and LLD.
        if source_chars & IMAGE_SCN_CNT_CODE != 0 {
            target.chars = (target.chars | IMAGE_SCN_CNT_CODE)
                & !(IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_UNINITIALIZED_DATA);
        }
        moves[source.index()] = Some((destination, offset));
        (plan.outsecs[source.index()].size, plan.outsecs[source.index()].has_raw) = (0, false);
    }
    if moves.iter().all(Option::is_none) {
        return Ok(None);
    }
    for id in plan.out_index.values_mut() {
        *id = follow(&moves, *id).0;
    }
    let moved: Vec<_> = (0..moves.len()).map(|id| follow(&moves, OutputSectionId::from_usize_unchecked(id))).collect();
    // Placements get their sections with their offsets, unless something
    // reads them before or had given them offsets.
    if arm64ec || placed {
        par.iter_mut(&mut plan.placements)
            .map(|placements| {
                let mut fits = true;
                placements.for_each_kept(|_, placement| {
                    let (destination, offset) = moved[placement.out.index()];
                    placement.out = destination;
                    let sum = placement.off.checked_add(offset);
                    fits &= sum.is_some();
                    placement.off = sum.unwrap_or_default();
                });
                fits
            })
            .all(|fits| fits)
            .then_some(())
            .context("merged contribution offset overflow")?;
    }
    Ok(Some(moved.into_iter().map(|(destination, _)| destination).collect()))
}

type ChainEnds<'a> = FxHashMap<&'a [u8], (&'a [u8], bool)>;

/// Where each rule's chain ends, and whether a directory section is on it.
/// Rules that send a section to itself are left out, though a chain that
/// reaches one is a cycle. Each rule is followed once, however long the chains.
fn chain_ends<'a>(rules: &BTreeMap<&'a [u8], &'a [u8]>) -> Result<ChainEnds<'a>> {
    let mut ends = FxHashMap::default();
    let mut chain = Vec::new();
    for (&from, &to) in rules {
        if from == to || ends.contains_key(from) {
            continue;
        }
        let mut at = from;
        let (end, mut late) = loop {
            if let Some(&known) = ends.get(at) {
                break known;
            }
            let Some(&next) = rules.get(at) else { break (at, directory(at)) };
            ensure!(chain.len() < rules.len(), "cyclic /MERGE directives");
            chain.push(at);
            at = next;
        };
        while let Some(name) = chain.pop() {
            late |= directory(name);
            ends.insert(name, (end, late));
        }
    }
    Ok(ends)
}

/// `contributions` in their merged sections, which `moved` has by the ones
/// they were in: what a section had itself comes first, then what merged into
/// it, a section after another by `ranks`.
pub(super) fn regroup(
    par: &bald_par::Par,
    contributions: &[Contribution],
    moved: &[OutputSectionId],
    ranks: &[u32],
) -> Vec<Contribution> {
    /// Contributions to a job.
    const PIECE: usize = 16 * 1024;
    let key = |out: OutputSectionId| {
        let to = moved[out.index()];
        (to, if to == out { 0 } else { 1 + ranks[out.index()] })
    };
    if !super::is_by_output(par, contributions) {
        let keyed = |&(_, out, _): &Contribution| key(out);
        let mut sorted =
            bald_parallel_write::groups::sort_by_few(par, contributions, keyed, |_| true).unwrap_or_else(|| {
                let mut sorted = contributions.to_vec();
                par.sort_by_key(&mut sorted, keyed);
                sorted
            });
        par.iter_mut(&mut sorted).for_each(|contribution| contribution.1 = moved[contribution.1.index()]);
        return sorted;
    }
    // The contributions of a section are together: they move as one.
    let mut rest = contributions;
    let mut blocks = Vec::new();
    while let Some(&(_, out, _)) = rest.first() {
        let count = rest.partition_point(|contribution| contribution.1 == out);
        blocks.push((key(out), rest.split_off(..count).expect("the count is within the rest")));
    }
    blocks.sort_by_key(|&(key, _)| key);
    let pieces: Vec<(OutputSectionId, &[Contribution])> =
        blocks.iter().flat_map(|&((out, _), block)| block.chunks(PIECE).map(move |piece| (out, piece))).collect();
    let mut starts = vec![0];
    starts.extend(pieces.iter().scan(0, |end, (_, piece)| {
        *end += piece.len();
        Some(*end)
    }));
    let runs = par.iter(&pieces).map(|&(out, piece)| piece.iter().map(move |&(input, _, key)| (input, out, key)));
    bald_parallel_write::runs::collect(runs, |at| starts[at])
}

/// The section that now holds what was in `id`, which cannot move again, and the offset there.
fn follow(moves: &[Option<(OutputSectionId, u64)>], mut id: OutputSectionId) -> (OutputSectionId, u64) {
    let mut offset = 0u64;
    while let Some((next, by)) = moves[id.index()] {
        (id, offset) = (next, offset.saturating_add(by));
    }
    (id, offset)
}

fn directory(name: &[u8]) -> bool {
    matches!(
        name,
        b".rsrc"
            | b".reloc"
            | b".pdata"
            | b".idata"
            | b".didat"
            | b".edata"
            | b".tls"
            | b".ctors"
            | b".dtors"
            | b".rdata"
            | b".xdata"
            | b".00cfg"
            | b".CRT"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chains_end_together_and_find_directories_and_cycles() {
        let ends = |rules: &[(&'static str, &'static str)]| {
            chain_ends(&rules.iter().map(|&(from, to)| (from.as_bytes(), to.as_bytes())).collect())
        };
        let found = ends(&[(".a", ".b"), (".b", ".tls"), (".tls", ".c"), (".d", ".c"), (".e", ".e")]).unwrap();
        for (name, late) in [(".a", true), (".b", true), (".tls", true), (".d", false)] {
            assert_eq!(found[name.as_bytes()], (b".c".as_slice(), late), "{name}");
        }
        assert_eq!(found.len(), 4);
        for cycle in [&[(".a", ".b"), (".b", ".a")][..], &[(".a", ".b"), (".b", ".b")], &[(".x", ".a"), (".a", ".a")]] {
            assert!(ends(cycle).is_err());
        }
    }

    #[test]
    fn long_chains_are_followed_once() {
        let names: Vec<Vec<u8>> = (0..200_000).map(|i| format!(".s{i}").into_bytes()).collect();
        let rules = names.windows(2).map(|pair| (pair[0].as_slice(), pair[1].as_slice())).collect();
        let last = names.last().unwrap().as_slice();
        assert!(chain_ends(&rules).unwrap().values().all(|&end| end == (last, false)));
    }
}
