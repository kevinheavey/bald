//! `--separate-debug-file`: split a finished image into a stripped program and a debug file, joined by `.gnu_debuglink`.
//!
//! This is `objcopy --only-keep-debug` + `--strip-debug` + `--add-gnu-debuglink` done in the linker, which is what mold's flag of the
//! same name does. It runs on the written image rather than inside layout,
//! for one reason: the two files must agree about every address, and the only
//! way to be certain of that is to derive both from the same bytes.
//!
//! Both files are produced by one rewriter with different verdicts per section. The debug file keeps the debug sections, the symbol table and the
//! notes, and turns every other allocated section into `SHT_NOBITS` with its address and size intact — a map of the program with the program taken out.
//! The stripped file is the reverse, plus the `.gnu_debuglink` section naming
//! its partner and carrying its CRC.

use anyhow::{Context, Result, bail};
use bald_binary_read::slice_u64;
use bald_elf_section_table::{Image, Numbering, Shdr, WireShdr, parse, write_trailing_shdrs};
use bald_elf_types::{SHF_ALLOC, SHT_GROUP, SHT_NOBITS, SHT_NOTE, SHT_NULL, SHT_REL, SHT_RELA};
use bald_error::implementation::integer_context as int_context;

use bald_output_debug_split_contents::pieces::{DebugFile, SplitUpdate};
use bald_output_debug_split_contents::{block_shift, debuglink_body, is_debug_name, plan, shift};

mod symtab;

/// What the rewriter does with one input section.
#[derive(Clone, Copy, PartialEq)]
enum Verdict {
    /// Keep the header and the bytes.
    Content,
    /// Keep the header, drop the bytes, become `SHT_NOBITS`.
    NoBits,
    Drop,
}

/// Rebuild an ELF from `data`, keeping each section as `verdict` says and
/// optionally appending one new non-allocated section.
///
/// Section indices move when sections are dropped, so `sh_link`/`sh_info`
/// are remapped; a link to a dropped section becomes zero, which is what
/// `SHN_UNDEF` means there.
fn rewrite<'a>(
    data: &'a [u8],
    image: &Image,
    verdict: impl Fn(usize, &Shdr) -> Verdict,
    extra: Option<(&[u8], &[u8])>,
    retain: Option<(&[u8], &mut std::ops::Range<usize>)>,
    mut spans: Option<&mut Vec<(usize, &'a [u8])>>,
) -> Result<Vec<u8>> {
    if extra.is_some_and(|(name, _)| name.contains(&0)) {
        bail!("ELF extra-section name contains a NUL byte");
    }
    // The image's own .shstrtab gives way to the fresh one appended below.
    let format = image.format;
    let mut verdicts: Vec<Verdict> = image
        .shdrs
        .iter()
        .enumerate()
        .map(|(i, sh)| if i == image.shstrndx { Verdict::Drop } else { verdict(i, sh) })
        .collect();
    // A section group whose members all go goes too, as with
    // `strip --strip-debug` (gcc -g3's `wm4.*` groups of .debug_macro).
    for (i, sh) in image.shdrs.iter().enumerate() {
        if sh.sh_type == SHT_GROUP
            && let Some(members) = slice_u64(data, sh.sh_offset, sh.sh_size).and_then(|body| body.get(4..))
            && !members.is_empty()
            && (members.as_chunks::<4>().0.iter()).all(|m| {
                let m = format.endian.read32(m, 0).unwrap_or_default() as usize;
                verdicts.get(m) == Some(&Verdict::Drop)
            })
        {
            verdicts[i] = Verdict::Drop;
        }
    }
    // Old index -> new index. Section 0 is always kept.
    let mut new_index = vec![0u32; image.shdrs.len()];
    let mut kept: Vec<usize> = Vec::with_capacity(image.shdrs.len());
    for (i, v) in verdicts.iter().enumerate() {
        if i == 0 || *v != Verdict::Drop {
            new_index[i] =
                u32::try_from(kept.len()).map_err(|e| int_context(e, "rewritten ELF section index exceeds u32"))?;
            kept.push(i);
        }
    }
    // The symbols follow their sections, and those of a dropped section go.
    let dropped: Vec<bool> = (verdicts.iter().enumerate()).map(|(i, v)| i != 0 && *v == Verdict::Drop).collect();
    let symbols = symtab::rewrite_symbols(data, format, &image.shdrs, &kept, &dropped, &new_index)?;
    let shstrndx =
        kept.len().checked_add(usize::from(extra.is_some())).context("rewritten ELF section count overflows usize")?;
    let shnum = shstrndx.checked_add(1).context("rewritten ELF section count overflows usize")?;
    let numbering = Numbering::new(shnum, shstrndx)?;

    // Fresh .shstrtab: the kept names, the new section's name, and the
    // string table's own name.
    let mut shstrtab: Vec<u8> = vec![0];
    let mut name_off: Vec<u32> = vec![0; image.shdrs.len()];
    for &i in &kept {
        if i == 0 {
            continue;
        }
        name_off[i] =
            u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
        shstrtab.extend_from_slice(&image.shdrs[i].name);
        shstrtab.push(0);
    }
    let extra_name_off = extra
        .map(|(name, _)| -> Result<_> {
            let off =
                u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
            shstrtab.extend_from_slice(name);
            shstrtab.push(0);
            Ok(off)
        })
        .transpose()?;
    let shstrtab_name_off =
        u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
    shstrtab.extend_from_slice(b".shstrtab");
    shstrtab.push(0);
    u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;

    // Everything ALLOCATED that survives keeps the file offset it already
    // has, but for a debug file's far notes (`bald-output-debug-split-contents`). That is what makes the program headers copyable verbatim — a
    // segment's file range still holds exactly what it held — and it is why
    // this rewriter never has to reason about page congruence or about which
    // section a PT_LOAD happens to cover. Only the non-allocated sections
    // move, and no segment maps those.
    let header_end = image
        .phdrs
        .len()
        .checked_mul(format.phdr_size())
        .and_then(|size| image.phoff.checked_add(size))
        .map(|end| end.max(image.ehdr.len()))
        .context("ELF header range overflows usize")?;
    let mut prefix_end = u64::try_from(header_end).map_err(|e| int_context(e, "ELF header range exceeds u64"))?;
    let loaded = |i: usize| {
        let sh = &image.shdrs[i];
        verdicts[i] == Verdict::Content && sh.sh_type != SHT_NOBITS && sh.sh_flags & SHF_ALLOC != 0
    };
    let mut allocated = Vec::new();
    for &i in kept.iter().filter(|&&i| loaded(i)) {
        let sh = &image.shdrs[i];
        let end = sh.sh_offset.checked_add(sh.sh_size).context("allocated ELF section range overflows u64")?;
        allocated.push(sh.sh_offset..end);
    }
    // A program keeps its contents, so its segments keep their sizes too:
    // an incremental layout reserves room in them that no section covers.
    let keeps_contents = !verdicts.contains(&Verdict::NoBits);
    let mut moved = Vec::new();
    if keeps_contents {
        prefix_end = allocated.iter().map(|range| range.end).fold(prefix_end.max(image.loaded_end()?), u64::max);
    } else {
        moved = plan(&mut prefix_end, allocated);
    }
    let shift = |offset: u64| shift(&moved, offset);
    let prefix_end = usize::try_from(prefix_end).map_err(|e| int_context(e, "ELF content prefix exceeds usize"))?;
    if prefix_end > data.len() {
        bail!("allocated ELF content prefix exceeds the image");
    }

    // For an in-place strip only the ELF and program headers change
    // inside this prefix. Omit the untouched span from the buffer but
    // include it in every file offset, including alignment padding.
    let prefix = if let Some((original, range)) = retain {
        // An earlier index pass may have rewritten the build ID.
        // Keep only an exactly matching suffix of the allocated bytes.
        let start = if std::ptr::eq(original, data) {
            header_end
        } else if let Some(previous) = original.get(header_end..prefix_end) {
            let retained: usize = data[header_end..prefix_end]
                .rchunks(64 << 10)
                .zip(previous.rchunks(64 << 10))
                .take_while(|(a, b)| a == b)
                .map(|(chunk, _)| chunk.len())
                .sum();
            prefix_end - retained
        } else {
            prefix_end
        };
        *range = start..prefix_end;
        start
    } else {
        prefix_end
    };
    // Both the retained prefix and borrowed debug sections contribute
    // to the file position without occupying space in the owned buffer.
    let mut gap = prefix_end - prefix;
    let position = |out: &[u8], gap: usize| out.len().checked_add(gap).context("rewritten ELF offset overflows usize");
    let capacity = prefix
        .checked_add(data.len() / 4)
        .and_then(|size| size.checked_add(4096))
        .context("rewritten ELF capacity overflows usize")?;
    let mut out: Vec<u8> = Vec::with_capacity(capacity);
    out.extend_from_slice(&data[..prefix]);
    for run in &moved {
        let body = slice_u64(data, run.old.start, run.old.end - run.old.start);
        let start =
            usize::try_from(run.old.start - run.shift).map_err(|e| int_context(e, "moved ELF offset exceeds usize"))?;
        out.resize(start, 0);
        out.extend_from_slice(body.context("allocated ELF content exceeds the image")?);
    }

    let align_to = |out: &mut Vec<u8>, align: u64, gap: usize| -> Result<()> {
        let align = usize::try_from(align.max(1)).map_err(|e| int_context(e, "ELF alignment exceeds usize"))?;
        let pad = (align - position(out, gap)? % align) % align;
        let end = out.len().checked_add(pad).context("aligned ELF offset overflows usize")?;
        out.resize(end, 0);
        Ok(())
    };

    // The non-allocated survivors, repacked in their original order. This is
    // where the file shrinks: the debug sections the program file dropped
    // simply are not here.
    // A large debug file's are moved down together instead, places and all.
    let unloaded = |i: usize| i != 0 && verdicts[i] == Verdict::Content && image.shdrs[i].sh_flags & SHF_ALLOC == 0;
    let block = if keeps_contents {
        None
    } else {
        let head = u64::try_from(out.len()).map_err(|e| int_context(e, "ELF header range exceeds u64"))?;
        let sections = kept.iter().filter(|&&i| unloaded(i) && image.shdrs[i].sh_type != SHT_NOBITS);
        block_shift(
            head,
            image.loaded_end()?,
            sections.map(|&i| (image.shdrs[i].sh_offset, image.shdrs[i].sh_size, image.shdrs[i].sh_addralign)),
        )
    };
    let mut new_offset = vec![0u64; image.shdrs.len()];
    for &i in &kept {
        let sh = &image.shdrs[i];
        if i == 0 || verdicts[i] != Verdict::Content || sh.sh_type == SHT_NOBITS {
            continue;
        }
        if sh.sh_flags & SHF_ALLOC != 0 {
            new_offset[i] = sh.sh_offset - shift(sh.sh_offset);
            continue;
        }
        if let Some(block) = block.filter(|_| sh.sh_size != 0) {
            let at = usize::try_from(sh.sh_offset - block).map_err(|e| int_context(e, "ELF offset exceeds usize"))?;
            let pad = at.checked_sub(position(&out, gap)?).context("moved ELF sections overlap")?;
            out.resize(out.len() + pad, 0);
        } else {
            align_to(&mut out, sh.sh_addralign, gap)?;
        }
        new_offset[i] =
            u64::try_from(position(&out, gap)?).map_err(|e| int_context(e, "rewritten ELF offset exceeds u64"))?;
        match &symbols.bytes[i] {
            Some(bytes) => out.extend_from_slice(bytes),
            None => {
                let body =
                    slice_u64(data, sh.sh_offset, sh.sh_size).context("ELF section contents are outside the image")?;
                if let Some(spans) = &mut spans
                    && body.len() >= 64 << 10
                {
                    spans.push((out.len(), body));
                    gap = gap.checked_add(body.len()).context("rewritten ELF offset overflows usize")?;
                } else {
                    out.extend_from_slice(body);
                }
            }
        }
    }
    let extra_offset = extra
        .map(|(_, body)| -> Result<_> {
            align_to(&mut out, 8, gap)?;
            let off = u64::try_from(position(&out, gap)?)
                .map_err(|e| int_context(e, "ELF extra-section offset exceeds u64"))?;
            out.extend_from_slice(body);
            Ok(off)
        })
        .transpose()?;
    let shstrtab_offset =
        u64::try_from(position(&out, gap)?).map_err(|e| int_context(e, "ELF section-name table offset exceeds u64"))?;
    out.extend_from_slice(&shstrtab);
    align_to(&mut out, 8, gap)?;
    let shoff =
        u64::try_from(position(&out, gap)?).map_err(|e| int_context(e, "ELF section-header offset exceeds u64"))?;

    let section_header_bytes =
        shnum.checked_mul(format.shdr_size()).context("rewritten ELF section-header table size overflows usize")?;
    position(&out, gap)?.checked_add(section_header_bytes).context("rewritten ELF size overflows usize")?;
    out.try_reserve(section_header_bytes).context("cannot reserve rewritten ELF section-header table")?;
    for &i in &kept {
        let sh = &image.shdrs[i];
        if i == 0 {
            numbering.write_null(format, &mut out)?;
            continue;
        }
        let nobits = verdicts[i] == Verdict::NoBits || sh.sh_type == SHT_NOBITS;
        let sh_type = if nobits && sh.sh_type != SHT_NOBITS { SHT_NOBITS } else { sh.sh_type };
        // A NOBITS section keeps an offset only as a hint about where its
        // contents used to be; clamp it into the file so a reader that trusts
        // it cannot walk off the end.
        let offset = if nobits { sh.sh_offset.min(shstrtab_offset) } else { new_offset[i] };
        let link = if sh.sh_link != 0 {
            new_index
                [usize::try_from(sh.sh_link).map_err(|e| int_context(e, "ELF linked-section index exceeds usize"))?]
        } else {
            0
        };
        // sh_info is a section index only for the relocation section types.
        let info = if matches!(sh.sh_type, SHT_RELA | SHT_REL) && sh.sh_info != 0 {
            new_index[usize::try_from(sh.sh_info)
                .map_err(|error| int_context(error, "ELF relocation target-section index exceeds usize"))?]
        } else {
            symbols.info[i].unwrap_or(sh.sh_info)
        };
        let size = match (&symbols.bytes[i], nobits) {
            (Some(bytes), false) => {
                u64::try_from(bytes.len()).map_err(|e| int_context(e, "ELF section size exceeds u64"))?
            }
            _ => sh.sh_size,
        };
        WireShdr {
            name: name_off[i],
            sh_type,
            flags: sh.sh_flags,
            addr: sh.sh_addr,
            offset,
            size,
            link,
            info,
            align: sh.sh_addralign,
            entsize: sh.sh_entsize,
        }
        .append(format, &mut out)?;
    }
    let appended = match (extra_name_off, extra_offset, extra) {
        (Some(name), Some(offset), Some((_, body))) => Some((name, offset, body.len())),
        _ => None,
    };
    write_trailing_shdrs(format, &mut out, appended, (shstrtab_name_off, shstrtab_offset, shstrtab.len()))?;

    // Program headers. Allocated content did not move, or moved with the
    // segment that describes it, so all else that can be wrong is the file
    // size of a segment whose content became NOBITS, in a debug file. What survives in a segment is the headers (if it
    // starts at zero) plus the allocated sections still carrying content.
    for (pi, ph) in image.phdrs.iter().enumerate() {
        // A segment that describes a non-allocated section, such as
        // PT_RISCV_ATTRIBUTES, follows it.
        if let Some(&i) =
            kept.iter().find(|&&i| verdicts[i] == Verdict::Content && ph.describes_unloaded(&image.shdrs[i]))
        {
            format.patch_segment(&mut out, image.phoff, pi, new_offset[i], ph.p_filesz)?;
            continue;
        }
        if keeps_contents {
            continue;
        }
        let header_end_u64 = u64::try_from(header_end).map_err(|e| int_context(e, "ELF header range exceeds u64"))?;
        let segment_limit =
            ph.p_offset.checked_add(ph.p_filesz).context("ELF program-header file range overflows u64")?;
        // The headers stay where they were: the first PT_LOAD and PT_PHDR,
        // which maps the program header table alone, keep their share.
        let mut end =
            if ph.p_offset < header_end_u64 { segment_limit.min(header_end_u64).max(ph.p_offset) } else { ph.p_offset };
        for &i in &kept {
            let sh = &image.shdrs[i];
            if verdicts[i] != Verdict::Content
                || sh.sh_type == SHT_NOBITS
                || sh.sh_flags & SHF_ALLOC == 0
                || sh.sh_size == 0
            {
                continue;
            }
            let section_end =
                sh.sh_offset.checked_add(sh.sh_size).context("allocated ELF section range overflows u64")?;
            // Moved content belongs only to a segment that moves with it.
            if sh.sh_offset >= ph.p_offset && section_end <= segment_limit && shift(sh.sh_offset) == shift(ph.p_offset)
            {
                end = end.max(section_end);
            }
        }
        let p_filesz = end.saturating_sub(ph.p_offset);
        let p_offset = if p_filesz == 0 { ph.p_offset } else { ph.p_offset - shift(ph.p_offset) };
        format.patch_segment(&mut out, image.phoff, pi, p_offset, p_filesz)?;
    }

    // Finally the ELF header's own pointers. Only the section header table
    // moved.
    format.patch_header(&mut out, shoff, numbering.e_shnum, numbering.e_shstrndx)?;
    Ok(out)
}

/// The CRC-32 gdb checks a debug file against: the zlib/gzip polynomial,
/// which is also the one `objcopy --add-gnu-debuglink` computes.
fn crc32(data: &[u8]) -> u32 {
    crc32fast::hash(data)
}

/// One section's bytes in a written image, by name, with its `sh_flags`
/// (which say whether those bytes are compressed).
pub fn section<'a>(data: &'a [u8], name: &[u8]) -> Result<Option<(&'a [u8], u64)>> {
    let image = parse(data)?;
    for sh in &image.shdrs {
        if sh.name == name && sh.sh_type != SHT_NOBITS {
            let bytes = slice_u64(data, sh.sh_offset, sh.sh_size).context("section contents are outside the image")?;
            return Ok(Some((bytes, sh.sh_flags)));
        }
    }
    Ok(None)
}

/// Whether an allocated section of a written image covers address zero.
pub fn maps_zero_address(data: &[u8]) -> Result<bool> {
    Ok(parse(data)?.shdrs.iter().any(|sh| sh.sh_flags & SHF_ALLOC != 0 && sh.sh_addr == 0 && sh.sh_size != 0))
}

/// Rewrite an image with one non-allocated section added and, optionally,
/// some dropped. `--gdb-index` uses this to put the index it built from the
/// finished DWARF back into the file it read.
pub fn add_section(data: &[u8], drop_names: &[&[u8]], name: &[u8], body: &[u8]) -> Result<Vec<u8>> {
    let image = parse(data)?;
    let dropped = dropped_sections(&image, |section| drop_names.contains(&section))?;
    let verdict = |i: usize, _: &Shdr| if dropped[i] { Verdict::Drop } else { Verdict::Content };
    rewrite(data, &image, verdict, Some((name, body)), None, None)
}

/// The sections `drop` names. A relocation section for a dropped section goes
/// with it: left behind (as in a partial link), its `sh_info` would point at
/// nothing.
fn dropped_sections(image: &Image, drop: impl Fn(&[u8]) -> bool) -> Result<Vec<bool>> {
    let mut dropped: Vec<bool> = image.shdrs.iter().map(|sh| drop(&sh.name)).collect();
    for (i, sh) in image.shdrs.iter().enumerate() {
        if matches!(sh.sh_type, SHT_RELA | SHT_REL) && sh.sh_info != 0 {
            let target = usize::try_from(sh.sh_info)
                .map_err(|error| int_context(error, "ELF relocation target-section index exceeds usize"))?;
            dropped[i] |= dropped.get(target) == Some(&true);
        }
    }
    Ok(dropped)
}

/// A replacement for the non-allocated tail of a finished ELF image.
///
/// `at..` may be overwritten with `head`, the new section's `body_len` body
/// bytes and `rest`, and truncated after `rest`. The three ELF-header fields
/// are patched only after the tail is safely written; with extended
/// numbering, `rest`'s section 0 holds the count or name-table index.
pub struct SectionTail {
    pub at: u64,
    pub head: Vec<u8>,
    pub body_len: usize,
    pub rest: Vec<u8>,
    pub section_headers: u64,
    pub section_count: u16,
    pub section_names: u16,
}

/// Plan an in-place addition of the non-allocated `.gdb_index` section.
///
/// Allocated content and all existing non-allocated section bodies stay at
/// their current offsets. The old section-header table is replaced by the new
/// body, a fresh section-name table, and a fresh header table. Sections named
/// in `drop_names` become anonymous `SHT_NULL` holes so every other section
/// index, and therefore every cross-reference, remains stable.
pub fn add_gdb_index_tail(data: &[u8], drop_names: &[&[u8]], body_len: usize) -> Result<SectionTail> {
    let image = parse(data)?;
    let format = image.format;
    let old_shoff = format.word(data, format.shoff_at()).context("truncated ELF header")?;
    // The fresh name table replaces the image's own: last in the table, as
    // bald writes it, its header goes to the new section; elsewhere it
    // becomes a hole like the dropped sections.
    // Section 0 is skipped: with extended numbering its sh_link is the
    // name table's index, not a link to it.
    let names = image.shstrndx;
    let reused = names + 1 == image.shdrs.len()
        && names != 0
        && !(image.shdrs.iter().skip(1)).any(|section| section.sh_link as usize == names);
    let old_count = image.shdrs.len() - usize::from(reused);
    let extra_index = old_count;
    let shstr_index = extra_index.checked_add(1).context("ELF section count overflows usize")?;
    let section_count = shstr_index.checked_add(1).context("ELF section count overflows usize")?;
    let numbering = Numbering::new(section_count, shstr_index)?;

    let dropped: Vec<bool> = (image.shdrs.iter().enumerate())
        .map(|(index, section)| index == names || drop_names.contains(&section.name.as_slice()))
        .collect();

    // All existing section bodies must survive. Bald normally writes its
    // section-header table last, so reuse that offset; unusual but valid ELF
    // layouts fall back to appending after the original file instead.
    let mut content_end =
        u64::try_from(format.ehdr_size()).map_err(|e| int_context(e, "ELF header size exceeds u64"))?;
    for section in &image.shdrs {
        if !matches!(section.sh_type, SHT_NOBITS | SHT_NULL) {
            content_end = content_end
                .max(section.sh_offset.checked_add(section.sh_size).context("ELF section range overflows u64")?);
        }
    }
    let at = if content_end <= old_shoff {
        old_shoff
    } else {
        u64::try_from(data.len()).map_err(|e| int_context(e, "ELF image size exceeds u64"))?
    };

    // Fresh names let dropped sections disappear without compacting the
    // header table and changing indices used by sh_link/sh_info.
    let mut shstrtab = vec![0u8];
    let mut name_offsets = vec![0u32; old_count];
    for (index, section) in image.shdrs.iter().enumerate().skip(1) {
        if dropped[index] {
            continue;
        }
        name_offsets[index] =
            u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
        shstrtab.extend_from_slice(&section.name);
        shstrtab.push(0);
    }
    let extra_name = u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
    shstrtab.extend_from_slice(b".gdb_index\0");
    let shstrtab_name =
        u32::try_from(shstrtab.len()).map_err(|e| int_context(e, "ELF section-name table exceeds u32"))?;
    shstrtab.extend_from_slice(b".shstrtab\0");

    // The body is written by the caller between `head` and `rest`; `rest`
    // offsets are absolute, counting the body.
    let head = vec![0u8; usize::try_from((4 - at % 4) % 4).context("ELF padding exceeds usize")?];
    let body_offset = at.checked_add(head.len() as u64).context("ELF extra-section offset overflows u64")?;
    let rest_base = body_offset
        .checked_add(u64::try_from(body_len).map_err(|e| int_context(e, "ELF extra-section size exceeds u64"))?)
        .context("ELF tail offset overflows u64")?;
    let mut bytes = Vec::with_capacity(
        shstrtab
            .len()
            .checked_add(section_count * format.shdr_size())
            .and_then(|size| size.checked_add(8))
            .context("ELF tail size overflows usize")?,
    );
    let shstrtab_offset = rest_base;
    bytes.extend_from_slice(&shstrtab);
    let padding = (8 - (rest_base + bytes.len() as u64) % 8) % 8;
    bytes.resize(bytes.len() + padding as usize, 0);
    let section_headers = rest_base
        .checked_add(u64::try_from(bytes.len()).map_err(|e| int_context(e, "ELF tail size exceeds u64"))?)
        .context("ELF section-header offset overflows u64")?;

    for (index, section) in image.shdrs.iter().enumerate().take(old_count) {
        if index == 0 {
            numbering.write_null(format, &mut bytes)?;
            continue;
        }
        if dropped[index] {
            WireShdr { sh_type: SHT_NULL, ..WireShdr::default() }.append(format, &mut bytes)?;
            continue;
        }
        let link = if section.sh_link != 0
            && dropped[usize::try_from(section.sh_link)
                .map_err(|e| int_context(e, "ELF linked-section index exceeds usize"))?]
        {
            0
        } else {
            section.sh_link
        };
        let info = if matches!(section.sh_type, SHT_RELA | SHT_REL)
            && section.sh_info != 0
            && dropped[usize::try_from(section.sh_info)
                .map_err(|error| int_context(error, "ELF relocation target-section index exceeds usize"))?]
        {
            0
        } else {
            section.sh_info
        };
        WireShdr {
            name: name_offsets[index],
            sh_type: section.sh_type,
            flags: section.sh_flags,
            addr: section.sh_addr,
            offset: section.sh_offset,
            size: section.sh_size,
            link,
            info,
            align: section.sh_addralign,
            entsize: section.sh_entsize,
        }
        .append(format, &mut bytes)?;
    }
    write_trailing_shdrs(
        format,
        &mut bytes,
        Some((extra_name, body_offset, body_len)),
        (shstrtab_name, shstrtab_offset, shstrtab.len()),
    )?;

    Ok(SectionTail {
        at,
        head,
        body_len,
        rest: bytes,
        section_headers,
        section_count: numbering.e_shnum,
        section_names: numbering.e_shstrndx,
    })
}

/// A section to add to the debug file, and the names of those it replaces.
#[derive(Clone, Copy)]
pub struct Added<'a> {
    pub name: &'a [u8],
    pub body: &'a [u8],
    pub replaces: &'a [&'a [u8]],
}

/// Split a written image. Returns the debug file's bytes and the stripped
/// program's bytes, in that order — the CRC in the program's
/// `.gnu_debuglink` is over the debug file, so it has to exist first.
pub fn split(data: &[u8], debug_name: &[u8]) -> Result<(Vec<u8>, Vec<u8>)> {
    split_adding(data, debug_name, None)
}

/// [`split`] with a new section in the debug file.
pub fn split_adding(data: &[u8], debug_name: &[u8], added: Option<Added<'_>>) -> Result<(Vec<u8>, Vec<u8>)> {
    let (debug, program) = split_impl(data, (debug_name, added), None, None, false)?;
    Ok((debug.bytes, program.bytes))
}

/// Like [`split`] but preserve the allocated contents already in `data`.
pub fn split_in_place<'a>(data: &'a [u8], debug_name: &[u8]) -> Result<(DebugFile<'a>, SplitUpdate<'a>)> {
    split_against(data, debug_name, data)
}

/// Split a transformed image, preserving only bytes that still match
/// the original working file. The side file borrows from the new image.
pub fn split_against<'a>(
    data: &'a [u8],
    debug_name: &[u8],
    original: &[u8],
) -> Result<(DebugFile<'a>, SplitUpdate<'a>)> {
    split_against_in(None, data, (debug_name, None), original, false)
}

/// Like [`split_against`], optionally sharing the debuglink CRC across workers.
/// With `borrow_program`, the program's large sections are borrowed too: the
/// caller stores them where `data` does not show it ([`SplitUpdate::placed`]).
pub fn split_against_in<'a>(
    par: Option<&bald_par::Par>,
    data: &'a [u8],
    debug: (&[u8], Option<Added<'_>>),
    original: &[u8],
    borrow_program: bool,
) -> Result<(DebugFile<'a>, SplitUpdate<'a>)> {
    let mut unchanged = 0..0;
    let (debug, program) = split_impl(data, debug, Some((original, &mut unchanged)), par, borrow_program)?;
    Ok((debug, SplitUpdate { program, unchanged }))
}

const CRC_CHUNK: usize = 1 << 20;

/// The prefix includes all earlier pieces. Each right branch starts
/// from the empty CRC and joins after its left prefix in file order.
fn append_crc(par: &bald_par::Par, mut crc: crc32fast::Hasher, bytes: &[u8]) -> crc32fast::Hasher {
    if bytes.len() <= CRC_CHUNK {
        crc.update(bytes);
        return crc;
    }
    let (left, right) = bytes.split_at(bytes.len() / 2);
    let (mut prefix, suffix) =
        par.join(|par| append_crc(par, crc, left), |par| append_crc(par, crc32fast::Hasher::new(), right));
    prefix.combine(&suffix);
    prefix
}

fn split_impl<'a>(
    data: &'a [u8],
    (debug_name, added): (&[u8], Option<Added<'_>>),
    retain: Option<(&[u8], &mut std::ops::Range<usize>)>,
    par: Option<&bald_par::Par>,
    borrow_program: bool,
) -> Result<(DebugFile<'a>, DebugFile<'a>)> {
    let mut spans = Vec::new();
    let image = parse(data)?;
    let replaced = dropped_sections(&image, |name| added.is_some_and(|added| added.replaces.contains(&name)))?;
    let debug = rewrite(
        data,
        &image,
        |i, sh| {
            // Notes are kept whole (objcopy does, and a build-id in the
            // debug file is how some tools pair the two), as is anything
            // that was never allocated: the debug sections themselves, the
            // symbol table, the comment.
            if replaced[i] {
                Verdict::Drop
            } else if sh.sh_type == SHT_NOTE || sh.sh_flags & SHF_ALLOC == 0 {
                Verdict::Content
            } else {
                Verdict::NoBits
            }
        },
        added.map(|added| (added.name, added.body)),
        None,
        retain.is_some().then_some(&mut spans),
    )?;
    let debug = DebugFile { bytes: debug, spans };
    let crc = if debug.spans.is_empty() {
        crc32(&debug.bytes)
    } else {
        let mut crc = crc32fast::Hasher::new();
        for bytes in debug.parts() {
            if let Some(par) = par
                && bytes.len() > CRC_CHUNK
            {
                crc = append_crc(par, crc, bytes);
            } else {
                crc.update(bytes);
            }
        }
        crc.finalize()
    };
    // An input's own .gnu_debuglink would shadow the one this link adds.
    let dropped = dropped_sections(&image, |name| is_debug_name(name) || name == b".gnu_debuglink")?;
    let debuglink = debuglink_body(debug_name, crc, image.format.endian)?;
    let mut spans = Vec::new();
    let program = rewrite(
        data,
        &image,
        |i, _| {
            if dropped[i] { Verdict::Drop } else { Verdict::Content }
        },
        Some((b".gnu_debuglink", &debuglink)),
        retain,
        borrow_program.then_some(&mut spans),
    )?;
    Ok((debug, DebugFile { bytes: program, spans }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::Endian;

    #[test]
    fn crc_combines_uneven_parts_after_a_prefix() {
        let data: Vec<u8> = (0..5 * CRC_CHUNK + 37).map(|i| (i * 17 + i / 83) as u8).collect();
        let mut crc = crc32fast::Hasher::new();
        crc.update(&data[..11]);
        let crc = bald_test_support_par::par(|par| append_crc(par, crc, &data[11..]));
        assert_eq!(crc.finalize(), crc32fast::hash(&data));
    }

    #[test]
    fn transformed_image_keeps_only_an_unchanged_suffix_of_the_allocated_bytes() {
        let mut input = bald_test_support_elf_rewrite::fixture(true, Endian::Little, true, 3, 5);
        let format = parse(&input).unwrap().format;
        let text = format.word(&input, format.shoff_at()).unwrap() as usize + format.shdr_size();
        let start = input.len();
        let len = 3 * 65536;
        for (field, value) in [(format.layout().sh_offset, start), (format.sh_size_at(), len)] {
            input[text + field..text + field + 8].copy_from_slice(&format.word_bytes(value as u64).unwrap());
        }
        input.resize(start + len, 0x90);
        let original = input.clone();
        for change in [start, start + 65535, start + 65536, input.len() - 1] {
            input[change] = 0xcc;
            let (debug, expected) = split(&input, b"a.dbg").unwrap();
            for working in [&original[..], &original[..start]] {
                let (side, update) = split_against(&input, b"a.dbg", working).unwrap();
                assert!(side.parts().collect::<Vec<_>>().concat() == debug);
                assert!(update.unchanged.start > change);
                let (head, tail) = update.program.bytes.split_at(update.unchanged.start);
                let retained = working.get(update.unchanged.clone()).unwrap_or_default();
                assert_eq!(retained.len(), update.unchanged.len());
                assert!([head, retained, tail].concat() == expected);
            }
        }
    }

    #[test]
    fn in_place_split_aligns_the_tail_after_the_retained_bytes() {
        for is64 in [false, true] {
            for endian in [Endian::Little, Endian::Big] {
                let mut input = bald_test_support_elf_rewrite::fixture(is64, endian, true, 10, 65539);
                let format = parse(&input).unwrap().format;
                let shoff = format.word(&input, format.shoff_at()).unwrap() as usize;
                let size = shoff + format.shdr_size() + format.sh_size_at();
                // Leave .text ending three bytes short of word alignment.
                input[size..size + format.word_size()].copy_from_slice(&format.word_bytes(13).unwrap());
                let (debug, program) = split(&input, b"a.dbg").unwrap();
                let (side, update) = split_in_place(&input, b"a.dbg").unwrap();
                assert_eq!(update.unchanged.len(), 13);
                let (head, tail) = update.program.bytes.split_at(update.unchanged.start);
                assert_eq!(side.spans.len(), 1);
                assert!(side.parts().collect::<Vec<_>>().concat() == debug);
                assert!([head, &input[update.unchanged], tail].concat() == program);
            }
        }
    }

    /// The value objcopy writes: gdb rejects a debug file whose CRC does not
    /// match, so this is not a formality.
    #[test]
    fn crc32_matches_zlib() {
        assert_eq!(crc32(b""), 0);
        assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
        assert_eq!(crc32(b"The quick brown fox"), 0xB74574DE);
    }
}
