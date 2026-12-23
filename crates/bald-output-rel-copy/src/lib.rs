pub mod bounds;
pub mod image;
pub mod tombstones;
use anyhow::{Context, Result};
use bald_elf_types::{Arch, SHF_EXECINSTR};
use bald_input_types::{FileRef, SectionId};
use bald_layout_bin_types::Bin;
use bald_layout_placement::{DROPPED, MERGE_SEC};
use bald_output_rel_metadata::unwind::BridgeSpan;
use bounds::{add, output_range};
use image::Image;
use rayon::prelude::ParallelIterator;
use std::borrow::Cow;
use std::ops::Range;

/// Where the bytes of a copy that waits for the parallel pass are.
enum Source<'a> {
    Input(&'a [u8]),
    /// Transformed, like a reversed pointer list.
    Owned(Vec<u8>),
    /// A span of the unwind list.
    Unwind(usize),
}

pub fn copy(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    bin: &Bin<'_>,
    offsets: &[u64],
    cache: Option<bald_input_cache_state::CacheRecorder<'_>>,
    target: (Arch, bool, &bald_layout_placement::Deletions),
    out: &mut Image,
) -> Result<()> {
    let (arch, lld, deletions) = target;
    let outsecs = &bin.outsecs.secs;
    let cache = cache.filter(|c| c.read().is_enabled());
    // Fill alignment gaps in executable sections with instructions rather
    // than zero bytes, which can desynchronise objtool's decoder. Inputs
    // need not come in offset order: find the gaps once all are placed.
    let mut code: Vec<(usize, u64, u64)> = Vec::new();
    let mut contents = Vec::new();
    let mut unwind = Vec::new();
    let mut pending = (out.len() >= 64 << 20 && rayon::current_num_threads() > 1)
        .then(|| Vec::with_capacity(bin.placements.iter().map(|rows| rows.len()).sum::<usize>() / 2));
    // GNU mode, and any link that deleted records, folds every byte after an
    // input's last record into that record. An LLD-mode link otherwise keeps
    // its inputs' bytes and only covers alignment gaps between inputs: four
    // zero bytes there would terminate the table early (`ld -r` trims the
    // final FDE's padding, leaving inputs that are not a multiple of 8).
    let bridge_unwind = !lld || !deletions.is_empty();
    for input in bald_output_rel_metadata::unwind::inputs(files) {
        let object = input.object();
        let placements = bin.placements.get(input.file().index()).ok_or_else(|| {
            bald_error::implementation::missing_message(format!(
                "{}: relocatable output is missing placement state",
                object.name
            ))
        })?;
        let record = cache.is_some() && object.cache_record.is_some();
        let mut jobs = Vec::with_capacity(if record { placements.len() } else { 0 });
        for (section_index, placement) in placements.iter().enumerate() {
            if matches!(placement.out_sec, DROPPED | MERGE_SEC) {
                continue;
            }
            let output_index = placement.out_sec.output_index();
            let output_section = outsecs.get(output_index).ok_or_else(|| {
                bald_error::implementation::missing_message(format!(
                    "{}: input section {section_index} references missing output section {output_index}",
                    object.name
                ))
            })?;
            let skip = output_section.is_nobits() || output_section.ignores_input_contents();
            let is_unwind = (bridge_unwind || !skip) && {
                let name = object.section_name(&object.sections[section_index]);
                name == b".eh_frame" || name.starts_with(b".eh_frame.")
            };
            if skip && !is_unwind {
                continue;
            }
            let section = SectionId::from_usize_unchecked(section_index);
            let mut bytes = input.bytes(section, deletions)?;
            let (size, align) = object.section_geometry(section_index);
            let size = size - deletions.total(input.id(section));
            // GNU reverses legacy pointer lists it puts in init/fini arrays.
            let legacy = bald_layout_placement::legacy::Array::for_section(object, section, output_section, lld)?;
            if let Some(array) = &legacy {
                array.reverse(bytes.to_mut());
            }
            if !skip {
                let section_offset = *offsets.get(output_index).ok_or_else(|| {
                    bald_error::implementation::missing_message(format!(
                        "relocatable layout is missing output section {output_index}"
                    ))
                })?;
                let content_end = add(
                    placement.offset,
                    u64::try_from(bytes.len()).map_err(|error| {
                        bald_error::implementation::integer_context(error, "input section size exceeds u64")
                    })?,
                    "input-section placement",
                )?;
                if content_end > output_section.size {
                    return Err(bald_error::implementation::message(format!(
                        "{}: input section {section_index} ends at {content_end:#x}, past output section {} size {:#x}",
                        object.name,
                        String::from_utf8_lossy(&output_section.name),
                        output_section.size
                    )));
                }
                let destination_offset = add(section_offset, placement.offset, "input-section output offset")?;
                let destination = output_range(out.len(), destination_offset, bytes.len(), "input-section contents")?;
                if output_section.flags & SHF_EXECINSTR != 0 {
                    // A NOBITS input has no bytes, but its space is no padding.
                    code.push((output_index, placement.offset, content_end.max(placement.offset + size)));
                }
                if out.sparse {
                    contents.push((output_index, destination.clone()));
                }
                match (&mut pending, &bytes) {
                    (Some(_), _) if bytes.is_empty() => {}
                    (Some(copies), Cow::Borrowed(source)) => copies.push((destination, Source::Input(source))),
                    // The unwind table keeps its rewritten bytes, below.
                    (Some(copies), Cow::Owned(_)) if is_unwind && size != 0 => {
                        copies.push((destination, Source::Unwind(unwind.len())));
                    }
                    (Some(copies), Cow::Owned(bytes)) => {
                        copies.push((destination, Source::Owned(bytes.clone())));
                    }
                    (None, _) => out.copy::<false>(destination, &bytes),
                }
                if record && deletions.total(input.id(section)) == 0 && legacy.is_none() {
                    jobs.push(bald_input_cache_types::SectionCopyRecord::new(
                        section,
                        destination_offset,
                        bytes.len() as u64,
                    ));
                }
            }
            if is_unwind && size != 0 {
                unwind.push(BridgeSpan {
                    section: output_index,
                    start: placement.offset,
                    size,
                    align,
                    big: object.big_endian,
                    data: bytes,
                });
            }
        }
        if let Some(cache) = cache {
            bald_input_cache_state::record_jobs(cache, object.cache_record, jobs, Vec::new());
        }
    }
    if let Some(copies) = pending {
        let spans = (copies.iter())
            .map(|(range, source)| {
                let bytes = match source {
                    Source::Input(bytes) => bytes,
                    Source::Owned(bytes) => &**bytes,
                    Source::Unwind(index) => &*unwind[*index].data,
                };
                (range.clone(), bytes)
            })
            .collect();
        copy_spans(par, out, spans);
    }
    if out.sparse {
        contents.sort_unstable_by_key(|(section, span)| (*section, span.start, span.end));
        let mut cursor = 0;
        for (index, (section, &offset)) in outsecs.iter().zip(offsets).enumerate() {
            if !section.is_nobits() {
                let bounds = output_range(out.len(), offset, usize::try_from(section.size)?, "output section")?;
                let first = cursor;
                while cursor < contents.len() && contents[cursor].0 == index {
                    cursor += 1;
                }
                out.gaps_sorted(bounds, contents[first..cursor].iter().map(|(_, span)| span.clone()))?;
            }
        }
    }
    if bin.merge_writes.is_empty() {
        for (input, map) in bin.merge_rows() {
            if !map.owns_fragments() {
                continue;
            }
            let bytes = files[input.file().index()].section_bytes(input.section().index())?;
            let index = map.outsec.index();
            for fragment in map.fragments().iter().filter(|fragment| fragment.owned) {
                let source = bytes
                    .get(fragment.in_off as usize..(fragment.in_off + fragment.len) as usize)
                    .context("partial merge fragment exceeds input")?;
                let offset = add(offsets[index], u64::from(fragment.out_off), "partial merge fragment")?;
                let range = output_range(out.len(), offset, source.len(), "partial merge fragment")?;
                out.copy::<false>(range, source);
                if outsecs[index].flags & SHF_EXECINSTR != 0 {
                    code.push((index, u64::from(fragment.out_off), u64::from(fragment.out_off) + source.len() as u64));
                }
            }
        }
    }
    let (size, groups) = (out.len(), bin.merge_writes.groups());
    let merged: Vec<Result<Vec<_>>> = (par.iter(groups))
        .map(|group| {
            let base = offsets[group.outsec.index()];
            (group.writes().iter())
                .map(|write| {
                    let offset = add(base, u64::from(write.out_off), "partial merge write")?;
                    let range = output_range(size, offset, write.bytes().len(), "partial merge contents")?;
                    Ok((range, write.bytes()))
                })
                .collect()
        })
        .collect();
    let merged = bald_parallel_write::par_flatten(par, merged.into_iter().collect::<Result<_>>()?);
    for group in groups.iter().filter(|group| outsecs[group.outsec.index()].flags & SHF_EXECINSTR != 0) {
        code.extend(group.writes().iter().map(|write| {
            let start = u64::from(write.out_off);
            (group.outsec.index(), start, start + write.bytes().len() as u64)
        }));
    }
    copy_spans(par, out, merged);
    unwind_tails(&mut unwind, bin);
    bald_output_rel_metadata::unwind::bridge(unwind, offsets, out, !bridge_unwind)?;
    // No-ops end where script data begins, or they would swallow it.
    let data = bin.script_data.iter().map(|site| (site.section, site.offset, u64::from(site.size)));
    let fills = (bin.script_fills.iter())
        .filter(|write| !write.pattern.is_empty() || write.len == 0)
        .map(|write| (write.out_sec, write.offset, write.len));
    code.extend(
        data.chain(fills)
            .filter(|(section, ..)| {
                let section = &outsecs[section.index()];
                section.flags & SHF_EXECINSTR != 0 && !section.is_nobits()
            })
            .map(|(section, offset, len)| (section.index(), offset, offset + len)),
    );
    // Ordinary partial links end at their final input span. Only script
    // location-counter/data statements can leave an unrepresented tail.
    if !bin.script_plans.is_empty() {
        for (index, section) in outsecs.iter().enumerate() {
            if section.flags & SHF_EXECINSTR != 0 && !section.is_nobits() {
                code.push((index, section.size, section.size));
            }
        }
    }
    // `.init` fragments run into each other's padding once linked.
    let traps = |section: usize| bald_elf_code_fill::traps(lld, &outsecs[section].name);
    bald_elf_code_fill::fill_gaps_for(arch, lld, traps, out, code, offsets)
        .context("executable alignment fill exceeds the relocatable output")
}

/// Follow each table padded to its alignment with an empty contribution, so
/// that its last record is extended over the padding like any other.
fn unwind_tails(unwind: &mut Vec<BridgeSpan<'_>>, bin: &Bin<'_>) {
    let mut last = vec![None; bin.outsecs.secs.len()];
    for span in &*unwind {
        let end: &mut Option<&BridgeSpan<'_>> = &mut last[span.section];
        if end.is_none_or(|end| end.start < span.start) {
            *end = Some(span);
        }
    }
    let mut tails = Vec::new();
    for (section, (output, last)) in bin.outsecs.secs.iter().zip(last).enumerate() {
        if let Some(last) = last
            && output.size > last.start + last.size
            && bald_output_rel_metadata::unwind::ends_in_record(&last.data, last.big)
        {
            let (align, big) = (output.align.max(1), last.big);
            tails.push(BridgeSpan { section, start: output.size, size: 0, align, big, data: Default::default() });
        }
    }
    unwind.append(&mut tails);
}

/// Give each copy of `ordered`, ascending and disjoint, its own slice.
fn split_copies<'o, 'a>(
    mut out: &'o mut [u8],
    ordered: impl Iterator<Item = (Range<usize>, &'a [u8])>,
) -> Vec<(&'o mut [u8], &'a [u8])> {
    let mut previous = 0;
    ordered
        .map(|(range, data)| {
            let prefix = out.split_off_mut(..range.end - previous).unwrap();
            let dst = &mut prefix[range.start - previous..];
            previous = range.end;
            (dst, data)
        })
        .collect()
}

fn overlap(ordered: &[(Range<usize>, &[u8])]) -> bool {
    ordered.windows(2).any(|p| p[0].0.end > p[1].0.start)
}

/// Placement and source validation stay in input order. For disjoint
/// spans a destination-ordered walk can hand each copy its own slice.
fn copy_spans(par: &bald_par::Par, out: &mut Image, copies: Vec<(Range<usize>, &[u8])>) {
    use bald_par::ParIteratorExt as _;
    // Merged contents come in this order already.
    let mut ordered = Cow::Borrowed(&copies[..]);
    if overlap(&ordered) {
        par.sort_unstable_by_key(ordered.to_mut(), |(range, _)| range.start);
    }
    if overlap(&ordered) {
        for (range, bytes) in copies {
            out.copy::<false>(range, bytes);
        }
        return;
    }
    let sparse = out.sparse;
    let jobs = split_copies(out, ordered.iter().cloned());
    if sparse {
        // Compare whole contributions, as on the serial path. Gather
        // the byte counts only after all destination borrows end.
        let (total, written) = par
            .into_iter(jobs)
            .map_par(|par, (dst, src)| {
                if dst == src {
                    (src.len(), 0)
                } else {
                    bald_output_build::copy_section_bytes(par, dst, src);
                    (src.len(), src.len())
                }
            })
            .reduce(|| (0, 0), |(a, b), (c, d)| (a + c, b + d));
        out.account(total, written);
    } else if let Some(writers) = bald_output_policy::output::PRODUCTION.partial_writers(rayon::current_num_threads()) {
        copy_batches(par, jobs, writers);
    } else {
        par.into_iter(jobs).for_each_par(|par, (dst, src)| bald_output_build::copy_section_bytes(par, dst, src));
    }
}

/// Write encoded tables: relocations, symbols, names and headers. Most of
/// their time goes to faulting in the output's pages.
pub fn copy_tables(par: &bald_par::Par, out: &mut Image, mut tables: Vec<(Range<usize>, &[u8])>) {
    let threads = rayon::current_num_threads();
    tables.retain(|(_, bytes)| !bytes.is_empty());
    let small = tables.iter().map(|(_, bytes)| bytes.len()).sum::<usize>() < 1 << 20;
    if out.sparse || small || threads == 1 {
        for (range, bytes) in tables {
            out.copy_relocations(par, range, bytes);
        }
        return;
    }
    par.sort_unstable_by_key(&mut tables, |(range, _)| range.start);
    assert!(!overlap(&tables), "partial output tables overlap");
    let writers = bald_output_policy::output::PRODUCTION.partial_writers(threads).unwrap_or(threads);
    let jobs = split_copies(out, tables.into_iter());
    copy_batches(par, jobs, writers);
}

// Balance bytes rather than the number of input sections. Each batch
// is serial, including pieces of a section larger than an entire batch.
fn copy_batches(par: &bald_par::Par, jobs: Vec<(&mut [u8], &[u8])>, writers: usize) {
    let size = jobs.iter().map(|(_, data)| data.len()).sum::<usize>().div_ceil(writers);
    let mut batches = Vec::with_capacity(writers);
    let mut group = Vec::new();
    let mut left = size;
    for (mut dst, mut data) in jobs {
        assert_eq!(dst.len(), data.len());
        while !data.is_empty() {
            let n = left.min(data.len());
            group.push((dst.split_off_mut(..n).unwrap(), data.split_off(..n).unwrap()));
            left -= n;
            if left == 0 {
                batches.push(std::mem::take(&mut group));
                left = size;
            }
        }
    }
    if !group.is_empty() {
        batches.push(group);
    }
    par.into_iter(batches).for_each(|jobs| {
        for (dst, src) in jobs {
            dst.copy_from_slice(src);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::copy_spans;

    #[test]
    fn batches_can_split_a_section_and_cross_empty_contributions() {
        bald_test_support_par::par(|par| {
            for writers in [1, 2, 3, 5, 8, 24] {
                let mut out = *b".....|..||............|.";
                let src: [&[u8]; 5] = [b"start", b"ab", b"", b"0123456789ab", b"!"];
                let jobs = out.split_mut(|&b| b == b'|').zip(src).collect();
                super::copy_batches(par, jobs, writers);
                assert_eq!(&out, b"start|ab||0123456789ab|!");
                super::copy_batches(par, vec![(&mut out[..0], b"")], writers);
                super::copy_batches(par, Vec::new(), writers);
            }
        });
    }

    #[test]
    fn disjoint_copies_leave_gaps_and_overlaps_keep_input_order() {
        bald_test_support_par::par(|par| {
            let mut out = super::Image::new(memmap2::MmapMut::map_anon(15).unwrap(), false);
            out.fill(b'.');
            copy_spans(par, &mut out, vec![(11..15, b"last"), (1..5, b"head"), (5..8, b"mid")]);
            assert_eq!(&*out, b".headmid...last");
            copy_spans(par, &mut out, vec![(5..9, b"aaaa"), (1..7, b"bbbbbb"), (8..10, b"cc")]);
            assert_eq!(&*out, b".bbbbbbacc.last");
        });
    }
}
