pub mod cmse;
mod implib;

use anyhow::{Context, Result};
use bald_args_diagnostics::Diagnostics;
use bald_binary_read::endian::Endian;
use bald_elf_section_table::format::Format;
use bald_elf_types::SHF_COMPRESSED;
use bald_error::implementation::{
    anyhow_context_message as context_error, io_context as io_lit, io_context_message as io_msg,
};
use bald_input_storage::LinkStorage;
use bald_output_debug_split as debug_split;
use bald_output_gdb_inputs::InputPubs;
use bald_output_gdb_units::DebugSections;
use bald_output_patch::RetainedBuildId;
use bald_process_lifetime::LinkLifetime;
use std::borrow::Cow;
use std::io::{Seek, SeekFrom, Write};

/// The sections `.gdb_index` supersedes in the output.
const GDB_INDEX_REPLACES: &[&[u8]] = &[b".debug_gnu_pubnames", b".debug_gnu_pubtypes", b".gdb_index"];

/// The DWARF sections the index reads, in `DebugSections` field order.
const INDEX_SOURCES: [&[u8]; 8] = [
    b".debug_info",
    b".debug_abbrev",
    b".debug_ranges",
    b".debug_rnglists",
    b".debug_addr",
    b".debug_types",
    b".debug_gnu_pubnames",
    b".debug_gnu_pubtypes",
];

/// A fresh independently encoded stream and the exact bytes that produced it.
pub struct IndexSource<'a> {
    pub encoded: &'a [Vec<u8>],
    pub raw: &'a [u8],
}

impl IndexSource<'_> {
    fn matches(&self, par: &bald_par::Par, bytes: &[u8], size: u64) -> bool {
        self.raw.len() as u64 == size && matches_parts(par, self.encoded, bytes)
    }
}

/// Compare complete shards, including the compression header.
fn matches_parts(par: &bald_par::Par, parts: &[Vec<u8>], bytes: &[u8]) -> bool {
    if parts.len() <= 8 || bytes.len() < 1 << 20 {
        return parts
            .iter()
            .try_fold(bytes, |rest, part| rest.strip_prefix(part.as_slice()))
            .is_some_and(<[u8]>::is_empty);
    }
    let (a, b) = parts.split_at(parts.len() / 2);
    let at = a.iter().map(Vec::len).sum();
    let Some((x, y)) = bytes.split_at_checked(at) else {
        return false;
    };
    let (left, right) = par.join(|par| matches_parts(par, a, x), |par| matches_parts(par, b, y));
    left && right
}

/// Keep the mandatory index sources. Also keep ordinary-sized string
/// and line tables but avoid holding large optional inputs through the
/// output write. Name discovery may never need those tables.
pub fn index_input(name: &[u8], size: usize) -> bool {
    INDEX_SOURCES.contains(&name)
        || (size <= 512 << 20
            && matches!(name, b".debug_str" | b".debug_str_offsets" | b".debug_line_str" | b".debug_line"))
}

#[derive(Clone, Copy)]
struct DebugImage<'a> {
    bytes: &'a [u8],
    sources: &'a [IndexSource<'a>],
}

/// The index's source sections as the output holds them, inflated where
/// `--compress-debug-sections` compressed them: the builder parses DWARF,
/// not an ELF compression header and its stream.
fn index_sources<'a>(par: &bald_par::Par, image: DebugImage<'a>) -> Result<[Cow<'a, [u8]>; 8]> {
    let mut sources: [Cow<'_, [u8]>; 8] = Default::default();
    for (source, name) in sources.iter_mut().zip(INDEX_SOURCES) {
        if let Some(section) = debug_section(par, image, name)? {
            *source = section;
        }
    }
    Ok(sources)
}

fn debug_section<'a>(par: &bald_par::Par, image: DebugImage<'a>, name: &[u8]) -> Result<Option<Cow<'a, [u8]>>> {
    let Some((bytes, flags)) = debug_split::section(image.bytes, name)? else {
        return Ok(None);
    };
    if flags & SHF_COMPRESSED == 0 {
        return Ok(Some(Cow::Borrowed(bytes)));
    }
    let format = Format::parse(image.bytes)?;
    let header_size = if format.is64 { 24 } else { 12 };
    let ch_type = format.endian.read32(bytes, 0).context("truncated compression header")?;
    let size = format.word(bytes, if format.is64 { 8 } else { 4 }).context("truncated compression header")?;
    let payload = bytes.get(header_size..).context("truncated compression header")?;
    // A script, duplicate name or a later write can change the bytes
    // selected from the output. Only borrow after matching every byte,
    // including the compression header. Otherwise decode as usual.
    if let Some(source) = image.sources.iter().find(|source| source.matches(par, bytes, size)) {
        return Ok(Some(Cow::Borrowed(source.raw)));
    }
    Ok(Some(Cow::Owned(
        bald_input_decompress::inflate_in(par, ch_type, size, payload)
            .map_err(|e| context_error(e, format!("cannot inflate {}", name.escape_ascii())))?,
    )))
}

mod names;
mod rust;

/// Whether completed-image debug transformations were requested.
pub fn requested(args: &bald_args_elf::ElfArgs) -> bool {
    (!args.layout.no_section_headers
        && args.optimization.oformat.is_none()
        && (args.diagnostics.gdb_index || args.diagnostics.debug_names))
        || args.diagnostics.separate_debug_file.is_some()
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn build_gdb_index<'a>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    (sources, zero_is_mapped, endian): (&'a [Cow<'a, [u8]>; 8], bool, Endian),
    input_pubs: Option<&InputPubs<'a>>,
    size_hint: &(dyn Fn(usize) + Sync),
    reuse: Option<(std::sync::Arc<bald_relink_reuse::Session>, bool)>,
    (image, storage, lld): (DebugImage<'_>, &'a LinkStorage, bool),
    tombstones: [Option<u64>; 4],
) -> Result<Option<bald_output_gdb_reuse::Payload<'a>>> {
    let [info, abbrev, ranges, rnglists, addr, types, pubnames, pubtypes] = sources;
    let sections = DebugSections {
        endian,
        info,
        abbrev,
        ranges,
        rnglists,
        addr,
        types,
        pubnames,
        pubtypes,
        zero_is_mapped,
        range_tombstone: tombstones[0],
        address_tombstones: [tombstones[1], tombstones[2], tombstones[3]],
    };
    if sections.info.is_empty() {
        if !lld {
            diagnostics.warn(format_args!("--gdb-index: no .debug_info in the output, so no index was built"));
        }
        return Ok(None);
    }
    let no_pubs = match input_pubs {
        Some(input) => input.is_empty(),
        None => sections.pubnames.is_empty() && sections.pubtypes.is_empty(),
    };
    let missing = bald_output_gdb_index::coverage::missing(&sections, input_pubs)?;
    let mut declined = String::new();
    if !missing.is_empty() {
        match rust::supplement(par, &sections, &missing, image, input_pubs, size_hint, storage)? {
            rust::Supplement::Complete(index) => {
                return Ok(Some(bald_output_gdb_reuse::Payload::Fresh(*index)));
            }
            rust::Supplement::Declined(reason) => declined = format!("; name discovery declined: {reason}"),
        }
    }
    if no_pubs && !lld {
        diagnostics.warn(format_args!(
            "--gdb-index: the inputs have no .debug_gnu_pubnames \
             (compile with -ggnu-pubnames); the index has no symbol table{declined}"
        ));
    } else if !no_pubs && !missing.is_empty() {
        diagnostics.warn(format_args!(
            "--gdb-index: some compilation units lack GNU pubnames/pubtypes \
             (compile all sources with -ggnu-pubnames); omitting the incomplete \
             index so GDB can read the full DWARF{declined}"
        ));
        return Ok(None);
    }
    // GCC's pubtypes omit class-nested types; a fresh index adds them.
    if !no_pubs && let Some(nested) = nested(par, &sections, DiscoverySections::read(par, image)?, storage)? {
        let mut pubs = rust::pubs(&sections, input_pubs)?;
        push_nested(&mut pubs, nested);
        return Ok(bald_output_gdb_index::prepare(par, &sections, Some(&pubs), size_hint)?
            .map(bald_output_gdb_reuse::Payload::Fresh));
    }
    bald_output_gdb_reuse::prepare(par, &sections, input_pubs, size_hint, reuse)
}

// Rust and nested C++ discovery can run on the same image. Keep each
// inflated section alive across both walks, borrowing uncompressed bytes.
struct DiscoverySections<'a> {
    strings: Cow<'a, [u8]>,
    offsets: Cow<'a, [u8]>,
    line_strings: Cow<'a, [u8]>,
    lines: Cow<'a, [u8]>,
}

impl<'a> DiscoverySections<'a> {
    fn read(par: &bald_par::Par, image: DebugImage<'a>) -> Result<Self> {
        Ok(Self {
            strings: debug_section(par, image, b".debug_str")?.unwrap_or_default(),
            offsets: debug_section(par, image, b".debug_str_offsets")?.unwrap_or_default(),
            line_strings: debug_section(par, image, b".debug_line_str")?.unwrap_or_default(),
            lines: debug_section(par, image, b".debug_line")?.unwrap_or_default(),
        })
    }
}

/// Pubtypes for the class-nested C++ types GCC leaves out of its GNU
/// pubtypes (see `bald_output_gdb_nested`), if there are any.
fn nested<'a>(
    par: &bald_par::Par,
    sections: &DebugSections<'_>,
    source: DiscoverySections<'_>,
    storage: &'a LinkStorage,
) -> Result<Option<&'a [bald_output_gdb_nested::Contribution]>> {
    let nested = bald_output_gdb_nested::discover(
        par,
        sections,
        &bald_output_gdb_nested::Strings {
            strings: &source.strings,
            offsets: &source.offsets,
            line_strings: &source.line_strings,
            lines: &source.lines,
        },
    )?;
    // The link owner keeps the names alive through serialization.
    Ok((!nested.is_empty()).then(|| storage.retain(nested).as_slice()))
}

fn push_nested<'a>(pubs: &mut InputPubs<'a>, nested: &'a [bald_output_gdb_nested::Contribution]) {
    for unit in nested {
        pubs.types.push(bald_output_gdb_inputs::PubUnit { bytes: &unit.types, unit_offset: unit.unit_offset });
    }
}

/// The end of an ELF image whose section-header table is its last part.
fn elf_end(image: &[u8]) -> Result<u64> {
    let format = Format::parse(image)?;
    let shoff = format.word(image, format.shoff_at()).context("truncated ELF header")?;
    let entsize = u64::from(format.endian.read16(image, format.layout().e_shentsize).context("truncated ELF header")?);
    let mut count = u64::from(format.endian.read16(image, format.shnum_at()).context("truncated ELF header")?);
    if count == 0 && shoff != 0 {
        let at =
            usize::try_from(shoff)?.checked_add(format.sh_size_at()).context("ELF section offset overflows usize")?;
        count = format.word(image, at).context("truncated ELF section header")?;
    }
    count
        .checked_mul(entsize)
        .and_then(|size| shoff.checked_add(size))
        .context("ELF section-header table overflows u64")
}

/// Add `.gdb_index` without reading and rewriting the whole output. Only the
/// DWARF pages touched by the builder are faulted through the mapping; the
/// resulting non-allocated section replaces the old ELF metadata tail.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn add_gdb_index_in_place(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    output: &std::path::Path,
    input_pubs: Option<&InputPubs<'_>>,
    build_id: Option<RetainedBuildId>,
    reuse: Option<(std::sync::Arc<bald_relink_reuse::Session>, bool)>,
    (storage, lld, inputs): (&LinkStorage, bool, &[IndexSource<'_>]),
    tombstones: [Option<u64>; 4],
) -> Result<()> {
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(output)
        .map_err(|error| io_msg(error, format!("cannot open {} to add .gdb_index", output.display())))?;
    // SAFETY: this read-only mapping is never written through, and the index
    // is written only past every section body it reads (see
    // `add_gdb_index_tail`). The linker owns the output, so no other writer can
    // concurrently resize it.
    let reader = std::fs::File::open(output).ok();
    let image = unsafe { memmap2::MmapOptions::new().map(reader.as_ref().unwrap_or(&file)) }
        .map_err(|error| io_msg(error, format!("cannot map {} to build .gdb_index", output.display())))?;
    // Unmapping a multi-gigabyte image takes tens of milliseconds. Only a
    // descriptor open for writing keeps the output from executing, and a
    // mapping holds the one it came from: this one can last until exit.
    // Windows would refuse to replace a file that is still mapped.
    let mapping = LinkLifetime::new(image, cfg!(unix) && reader.is_some() && storage.is_one_shot());
    let image: &[u8] = mapping.value();
    let format = Format::parse(image)?;
    let prepared = prepare_index_pages(&file, image, input_pubs)?;
    // Extend the prepared range as the builder learns how large the index
    // is, never past it: pages beyond the final size would be truncated.
    let prepared_limit = std::sync::atomic::AtomicUsize::new(prepared.as_ref().map_or(0, |prepared| prepared.3));
    let range = prepared.as_ref().map(|(control, at, start, _, _)| (control.clone(), *at, *start));
    let size_hint = |index_bytes: usize| {
        if let Some((control, at, start)) = &range {
            let end = at.saturating_add(index_bytes as u64).saturating_sub(*start);
            let end = usize::try_from(end).unwrap_or(usize::MAX);
            let limit = prepared_limit.fetch_max(end, std::sync::atomic::Ordering::AcqRel);
            if end > limit {
                control.settle_at(end);
                control.grow_to(|| end);
            }
        }
    };
    let view = DebugImage { bytes: image, sources: inputs };
    let sources = index_sources(par, view)?;
    let mapped = debug_split::maps_zero_address(image)?;
    let built = build_gdb_index(
        par,
        diagnostics,
        (&sources, mapped, format.endian),
        input_pubs,
        &size_hint,
        reuse,
        (view, storage, lld),
        tombstones,
    );
    // The prepared pages stay in the page cache; the index is written to
    // them through the tail mapping below.
    let prepared = prepared.and_then(|(control, _, start, _, preparing)| {
        control.stop();
        preparing.join().ok().map(|(_, map)| (start, map))
    });
    let Some(index) = built? else {
        // The writer may have kept a longer reused file for this step.
        let end = elf_end(image)?;
        drop(mapping);
        if file.metadata()?.len() > end {
            file.set_len(end).map_err(|error| io_msg(error, format!("cannot resize {}", output.display())))?;
        }
        return Ok(());
    };
    let tail = debug_split::add_gdb_index_tail(image, GDB_INDEX_REPLACES, index.len())?;

    let tail_len = tail.head.len() + tail.body_len + tail.rest.len();
    let length = tail
        .at
        .checked_add(u64::try_from(tail_len).context("rewritten ELF tail size exceeds u64")?)
        .context("rewritten ELF size overflows u64")?;
    file.set_len(length)
        .map_err(|error| io_msg(error, format!("cannot resize {} after .gdb_index", output.display())))?;
    // Map just the new tail and serialize the index straight into it, with
    // no separate buffer to zero and copy.
    let page = 4096u64;
    // The prepared mapping already holds the index's pages; a fresh one
    // would fault each of them again.
    let (map_start, mut map) = match prepared {
        Some((start, map))
            if start <= tail.at
                && usize::try_from(tail.at - start).is_ok_and(|skip| skip.saturating_add(tail_len) <= map.len()) =>
        {
            (start, map)
        }
        _ => {
            let map_start = tail.at / page * page;
            let len = usize::try_from(tail.at - map_start).context("ELF tail offset exceeds usize")? + tail_len;
            // SAFETY: the linker owns the output and the range lies within the file
            // just resized. The read-only image overlaps it only in the old ELF
            // metadata the index does not reference.
            let map = unsafe { memmap2::MmapOptions::new().offset(map_start).len(len).map_mut(&file) }
                .map_err(|error| io_msg(error, format!("cannot map {} to write .gdb_index", output.display())))?;
            (map_start, map)
        }
    };
    let skip = usize::try_from(tail.at - map_start).context("ELF tail offset exceeds usize")?;
    let (head, rest) = map[skip..skip + tail_len].split_at_mut(tail.head.len());
    head.copy_from_slice(&tail.head);
    let (body, trailer) = rest.split_at_mut(tail.body_len);
    trailer.copy_from_slice(&tail.rest);
    index.write(par, body);
    // Unmapping re-marks every written page dirty under the file's lock:
    // let it run beside the header updates and rehash, then wait for it
    // (a writable mapping keeps the output from executing).
    let unmapping = bald_output_unmap::discard_in_background(map);
    drop(mapping);
    for (offset, bytes) in format.header_updates(tail.section_headers, tail.section_count, tail.section_names)? {
        file.seek(SeekFrom::Start(offset)).map_err(|error| io_lit(error, "cannot seek to an ELF header field"))?;
        file.write_all(&bytes)
            .map_err(|error| io_msg(error, format!("cannot update the ELF header in {}", output.display())))?;
    }
    if let Some(build_id) = build_id {
        let descriptor = build_id.descriptor as u64;
        // SAFETY: as above; every write to the file is finished.
        let image = unsafe { memmap2::MmapOptions::new().map(&file) }
            .map_err(|error| io_msg(error, format!("cannot map {} to rehash it", output.display())))?;
        let at = usize::try_from(tail.at).context("ELF tail offset exceeds usize")?;
        let digest = build_id.redigest(par, &image, at);
        drop(image);
        file.seek(SeekFrom::Start(descriptor)).map_err(|error| io_lit(error, "cannot seek to the build ID"))?;
        file.write_all(&digest)
            .map_err(|error| io_msg(error, format!("cannot update the build ID in {}", output.display())))?;
    }
    unmapping.join();
    Ok(())
}

/// Fault in the start of `.gdb_index`'s pages while it is built: copying the
/// index afterwards populates the page cache serially. The index is not sized
/// until the build ends, so prepare a tenth of the input pubnames: indexes
/// measured 13-27% of them, and pages past the final size would have to be
/// truncated again.
fn prepare_index_pages(
    file: &std::fs::File,
    image: &[u8],
    input_pubs: Option<&InputPubs<'_>>,
) -> Result<Option<IndexPages>> {
    const MIN_PREPARED: u64 = 32 << 20;
    const PAGE: u64 = 4096;
    let Some(pubs) = input_pubs else {
        return Ok(None);
    };
    let pubs_bytes: usize = pubs.names.iter().chain(&pubs.types).map(|unit| unit.bytes.len()).sum();
    let estimate = pubs_bytes as u64 / 10;
    if estimate < MIN_PREPARED {
        return Ok(None);
    }
    // With an empty body this only locates the tail: the index starts there.
    let at = debug_split::add_gdb_index_tail(image, GDB_INDEX_REPLACES, 0)?.at;
    // From the tail's own page: MADV_POPULATE_WRITE keeps the bytes before
    // it, and the index is then written through this mapping.
    let start = at / PAGE * PAGE;
    let end = at.saturating_add(estimate);
    if end <= start {
        return Ok(None);
    }
    if file.metadata()?.len() < end {
        file.set_len(end)?;
    }
    let len = usize::try_from(end - start).context(".gdb_index estimate exceeds usize")?;
    // The builder's size hints grow the range later, up to the input
    // pubnames' size: indexes measured 13-27% of it.
    let room = len.max(pubs_bytes);
    // SAFETY: the linker owns the output and has just sized it to cover
    // `len` bytes of this range; the workers never touch pages past the
    // file's end, and MADV_POPULATE_WRITE leaves the bytes the builder reads
    // intact.
    let map = unsafe { memmap2::MmapOptions::new().offset(start).len(room).map_mut(file) }?;
    // A reused output can already back more than the estimate; growth only
    // ever lengthens the file past that.
    let backed = usize::try_from(file.metadata()?.len().saturating_sub(start))
        .context("output size exceeds usize")?
        .clamp(len, room);
    let control =
        std::sync::Arc::new(bald_output_populate::control::Control::growable_at(start, len, backed, file.try_clone()?));
    let preparing = bald_output_populate::start(file.try_clone()?, map, control.clone(), 8, true);
    Ok(Some((control, at, start, len, preparing)))
}

/// The preparation, the index tail's offset, the prepared range's start and
/// its initial length.
type IndexPages =
    (std::sync::Arc<bald_output_populate::control::Control>, u64, u64, usize, bald_output_populate::Preparing);

/// The finished image, still mapped, and the debug file its end is in
/// already (`bald_output_split_map::Request::open`).
pub type SplitImage<'a> = (bald_output_unmap::FinishedImage, &'a bald_output_split_map::Tail);

/// Apply debug transformations which need the completed output image.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn post_process_debug(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    output: &std::path::Path,
    args: &bald_args_elf::ElfArgs,
    output_transaction: &bald_output_io::OutputTransaction,
    input_pubs: Option<&InputPubs<'_>>,
    build_id: Option<RetainedBuildId>,
    (cache, stats, storage): (bald_input_cache_state::CacheRead<'_>, bool, &LinkStorage),
) -> Result<()> {
    post_process_debug_with_sources(
        par,
        diagnostics,
        output,
        args,
        output_transaction,
        input_pubs,
        build_id,
        (cache, stats, storage),
        (&[], None),
    )
    .map(drop)
}

/// Also accept original DWARF retained during compression, and an image that
/// was split as it was written. The caller joins the teardown of that image's
/// mapping, which keeps the program from being executed.
#[expect(clippy::too_many_arguments, reason = "post-processing inputs and the retained sections")]
pub fn post_process_debug_with_sources(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    output: &std::path::Path,
    args: &bald_args_elf::ElfArgs,
    output_transaction: &bald_output_io::OutputTransaction,
    input_pubs: Option<&InputPubs<'_>>,
    build_id: Option<RetainedBuildId>,
    (cache, stats, storage): (bald_input_cache_state::CacheRead<'_>, bool, &LinkStorage),
    (inputs, split): (&[IndexSource<'_>], Option<SplitImage<'_>>),
) -> Result<Option<bald_output_unmap::PendingUnmap>> {
    let reuse = bald_relink_reuse::Session::open_derived(cache, bald_relink_reuse::ReuseStore::ElfDebugIndex)
        .map(|session| (session, stats));
    let tombstones = [b".debug_ranges".as_slice(), b".debug_info", b".debug_addr", b".debug_rnglists"].map(|name| {
        args.linking
            .z_flags
            .dead_reloc
            .iter()
            .rev()
            .find(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, name))
            .map(|(_, value)| *value)
    });
    let add_gdb_index = args.diagnostics.gdb_index;
    let separate_debug_file = args.diagnostics.separate_debug_file.as_deref();
    // The output is still at its working file until the link publishes it.
    let output = &*output_transaction.resolve(output);
    if add_gdb_index && !args.diagnostics.debug_names && separate_debug_file.is_none() {
        return add_gdb_index_in_place(
            par,
            diagnostics,
            output,
            input_pubs,
            build_id,
            reuse,
            (storage, args.linking.ld_lld, inputs),
            tombstones,
        )
        .map(|()| None);
    }
    // Without `.debug_names` in the inputs there is nothing to merge: look
    // through a mapping before copying a large output to memory.
    let (working, mapped) = match split.is_none().then(|| map_for_output(output)).flatten() {
        Some((file, image)) => (Some(file), Some(image)),
        None => (None, None),
    };
    let mut image = match split.as_ref().map(|(image, _)| &image.map[..image.len]).or(mapped.as_deref()) {
        Some(bytes) => Cow::Borrowed(bytes),
        None => Cow::Owned(
            std::fs::read(output)
                .map_err(|error| io_msg(error, format!("cannot re-read {} to post-process it", output.display())))?,
        ),
    };
    let mut rewritten = false;
    if args.diagnostics.debug_names
        && let Some(merged) = names::merge(par, &image, args, (cache, stats))?
    {
        image = Cow::Owned(merged);
        rewritten = true;
    }
    let index = if add_gdb_index {
        let view = DebugImage { bytes: &image, sources: inputs };
        build_gdb_index(
            par,
            diagnostics,
            (&index_sources(par, view)?, debug_split::maps_zero_address(&image)?, Format::parse(&image)?.endian),
            input_pubs,
            &|_| {},
            reuse,
            (view, storage, args.linking.ld_lld),
            tombstones,
        )?
        .map(|payload| payload.into_vec(par))
    } else {
        None
    };
    // The index of a debug file goes there directly.
    let mut added = None;
    if let Some(index) = &index {
        if separate_debug_file.is_some() {
            added = Some(debug_split::Added { name: b".gdb_index", body: index, replaces: GDB_INDEX_REPLACES });
        } else {
            image = Cow::Owned(debug_split::add_section(&image, GDB_INDEX_REPLACES, b".gdb_index", index)?);
            rewritten = true;
        }
    }
    if rewritten && let Some(build_id) = build_id {
        let start = build_id.descriptor;
        let digest = build_id.redigest(par, &image, 0);
        image.to_mut()[start..start + digest.len()].copy_from_slice(&digest);
    }
    match separate_debug_file {
        Some(debug) => {
            let name = debug.file_name().map_or(&[][..], |n| n.as_encoded_bytes());
            if let Some((finished, tail)) = &split {
                let view = &finished.map[..finished.len];
                let (side, program) = debug_split::split_against_in(Some(par), view, (name, added), view, true)?;
                tail.finish(par, view, side.placed())
                    .map_err(|error| io_msg(error, format!("cannot write {}", debug.display())))?;
                tail.finish_program(par, &finished.file, view, program.placed())
                    .map_err(|error| io_msg(error, format!("cannot rewrite {}", output.display())))?;
                drop((side, program, image));
                return Ok(split.map(|(finished, _)| bald_output_unmap::discard_in_background(finished.map)));
            }
            if let (Some(mut file), Some(original)) = (working, mapped.as_deref()) {
                let parallel = (rayon::current_num_threads() > 1).then_some(par);
                let (side, split) = debug_split::split_against_in(parallel, &image, (name, added), original, false)?;
                let parts: Vec<_> = side.parts().collect();
                bald_output_prepopulate::artifact::write(par, debug, &parts, output_transaction)
                    .map_err(|e| context_error(e, format!("cannot write {}", debug.display())))?;
                drop(parts);
                drop(side);
                let split = split.into_owned();
                drop(image);
                drop(mapped);
                return split
                    .write_program(&mut file)
                    .map(|()| None)
                    .map_err(|error| io_msg(error, format!("cannot rewrite {}", output.display())));
            }
            let (debug_bytes, program) = debug_split::split_adding(&image, name, added)?;
            bald_output_io::write_artifact(par, debug, &debug_bytes, output_transaction)
                .map_err(|e| context_error(e, format!("cannot write {}", debug.display())))?;
            std::fs::write(output, &program)
                .map_err(|error| io_msg(error, format!("cannot rewrite {}", output.display())))?;
        }
        None if rewritten => {
            // A rewritten image no longer borrows the file it replaces.
            let image = image.into_owned();
            drop(mapped);
            std::fs::write(output, &image)
                .map_err(|error| io_msg(error, format!("cannot rewrite {}", output.display())))?;
        }
        None => {
            // The writer may retain the previous output's longer tail for an
            // index pass. Even when neither index is produced, finish sizing it.
            let end = elf_end(&image)?;
            let longer = image.len() as u64 > end;
            drop(image);
            drop(mapped);
            if longer {
                std::fs::OpenOptions::new()
                    .write(true)
                    .open(output)?
                    .set_len(end)
                    .map_err(|error| io_msg(error, format!("cannot resize {}", output.display())))?;
            }
        }
    }
    Ok(None)
}

/// Borrow a large regular image from its working file. For a small image
/// or when mapping fails, the ordinary fully buffered path still works.
fn map_for_output(output: &std::path::Path) -> Option<(std::fs::File, memmap2::Mmap)> {
    let file = std::fs::OpenOptions::new().read(true).write(true).open(output).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() < 8 << 20 {
        return None;
    }
    // SAFETY: the linker owns the working file. The mapping is read-only
    // and dropped before writing the output. The side file has its own
    // inode opened through the output transaction.
    let map = unsafe { memmap2::Mmap::map(&file) }.ok()?;
    Some((file, map))
}

#[cfg(test)]
mod tests {
    use super::{IndexSource, index_input};

    #[test]
    fn require_the_complete_encoded_section_and_declared_size() {
        let mut parts = vec![vec![0; 24]];
        for i in 1..=16 {
            parts.push(vec![i; (1 << 17) + usize::from(i)]);
        }
        let source = IndexSource { encoded: &parts, raw: b"original" };
        let mut bytes = parts.concat();
        bald_test_support_par::par(|par| {
            assert!(source.matches(par, &bytes, 8));
            assert!(!source.matches(par, &bytes, 9));
            assert!(!source.matches(par, &bytes[..16], 8));
            assert!(!source.matches(par, &bytes[..bytes.len() - 1], 8));
            for offset in [0, 23, 24, 1 << 20, bytes.len() - 1] {
                bytes[offset] ^= 1;
                assert!(!source.matches(par, &bytes, 8));
                bytes[offset] ^= 1;
            }
            bytes.push(0);
            assert!(!source.matches(par, &bytes, 8));
        });
    }

    #[test]
    fn bound_the_optional_name_discovery_inputs() {
        assert!(index_input(b".debug_info", 513 << 20));
        assert!(index_input(b".debug_str", 512 << 20));
        assert!(!index_input(b".debug_str", (512 << 20) + 1));
        assert!(!index_input(b".debug_aranges", 1 << 20));
    }
}
