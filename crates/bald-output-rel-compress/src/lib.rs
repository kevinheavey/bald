//! `--compress-debug-sections` for a relocatable (`-r`) output.
//!
//! The relocatable writer lays out its file before any content exists, so
//! compression runs over the finished image instead: each chosen section is
//! replaced by an `Elf*_Chdr` and its stream, and the file is laid out again
//! with every section in its original order. Relocations keep naming
//! offsets in the uncompressed contents, as the ELF gABI specifies and GNU
//! ld and lld write them.

use anyhow::{Context, Result, bail};
use bald_par::ParIteratorExt;
use rayon::prelude::*;

use bald_elf_types::{SHF_ALLOC, SHF_COMPRESSED, SHN_XINDEX, SHT_NOBITS, SHT_PROGBITS};

/// The `ELFCOMPRESS_*` type for a section name, or `None` to keep it raw.
pub type Scheme<'a> = dyn Fn(&[u8]) -> Option<u32> + Sync + 'a;

/// GNU ld 2.44 caps file padding at the ELF word size for partial links.
/// The full address alignment travels in sh_addralign to the next link.
/// Keep invalid alignments intact for the layout planner to diagnose.
#[inline]
pub fn file_alignment(alignment: u64, word: u64, lld: bool) -> u64 {
    if !lld && alignment.is_power_of_two() { alignment.min(word) } else { alignment }
}

/// Field access in the image's class and byte order.
#[derive(Clone, Copy)]
struct Format {
    class64: bool,
    big_endian: bool,
}

impl Format {
    fn read(self, bytes: &[u8], at: usize, width: usize) -> Result<u64> {
        let field = bytes.get(at..at + width).context("relocatable output is truncated")?;
        let value = match (width, self.big_endian) {
            (2, false) => u64::from(u16::from_le_bytes(field.try_into().unwrap())),
            (2, true) => u64::from(u16::from_be_bytes(field.try_into().unwrap())),
            (4, false) => u64::from(u32::from_le_bytes(field.try_into().unwrap())),
            (4, true) => u64::from(u32::from_be_bytes(field.try_into().unwrap())),
            (8, false) => u64::from_le_bytes(field.try_into().unwrap()),
            (8, true) => u64::from_be_bytes(field.try_into().unwrap()),
            _ => {
                let mut value = 0u64;
                for i in 0..width {
                    let byte = if self.big_endian { field[i] } else { field[width - 1 - i] };
                    value = (value << 8) | u64::from(byte);
                }
                value
            }
        };
        Ok(value)
    }

    fn write(self, bytes: &mut [u8], at: usize, width: usize, value: u64) {
        for i in 0..width {
            let byte = (value >> (8 * i)) as u8;
            let at = if self.big_endian { at + width - 1 - i } else { at + i };
            bytes[at] = byte;
        }
    }

    /// An address-sized field: 8 bytes in ELF64, 4 in ELF32.
    fn word(self) -> usize {
        if self.class64 { 8 } else { 4 }
    }
}

/// One section header's fields this pass reads or rewrites.
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    align: u64,
}

/// Keep the compression header and codec shards separate until each
/// can be written at its final offset.
struct Replacement {
    size: usize,
    parts: Vec<Vec<u8>>,
}

/// Header field offsets: (sh_name, sh_type, sh_flags, sh_offset, sh_size,
/// sh_link, sh_addralign) for ELF64, then ELF32.
const SHDR64: [usize; 7] = [0, 4, 8, 24, 32, 40, 48];
const SHDR32: [usize; 7] = [0, 4, 8, 16, 20, 24, 32];

/// Compress the non-allocated sections of `image` for which `scheme` names
/// an `ELFCOMPRESS_*` type, keeping each only if it shrinks (GNU ld's rule,
/// as for executables). Returns the rewritten image, or `None` when no
/// section changed.
pub fn cached(
    par: &bald_par::Par,
    image: &[u8],
    scheme: &Scheme<'_>,
    cache: (bald_input_cache_state::CacheRead<'_>, bool, bool),
    lld: bool,
) -> Result<Option<Vec<u8>>> {
    plan(par, image, scheme, cache, lld, &[])?.map(|plan| plan.assemble(image)).transpose()
}

pub enum Compressed {
    InPlace(usize),
    Owned(Vec<u8>),
}

/// Rewrite the mapped output in place when the layout allows. Increasing
/// the alignment of a section can push a later section to the right, in
/// which case we keep the source intact and build a separate image.
pub fn compact(
    par: &bald_par::Par,
    image: &mut [u8],
    scheme: &Scheme<'_>,
    cache: (bald_input_cache_state::CacheRead<'_>, bool, bool),
    lld: bool,
) -> Result<Option<Compressed>> {
    compact_with_tables(par, image, scheme, cache, lld, &[])
}

/// An uncompressed relocation table may still live in its planning
/// buffer. The original offsets identify the deferred tables in file
/// order. If nothing shrinks, materialize them at those offsets.
pub fn compact_with_tables(
    par: &bald_par::Par,
    image: &mut [u8],
    scheme: &Scheme<'_>,
    cache: (bald_input_cache_state::CacheRead<'_>, bool, bool),
    lld: bool,
    tables: &[(usize, &[u8])],
) -> Result<Option<Compressed>> {
    compact_mapped(par, image, scheme, cache, lld, tables, None)
}

/// With an existing file, the raw layout resides in a separate buffer.
/// The returned in-place length then refers to the existing file.
pub fn compact_mapped<I: std::ops::DerefMut<Target = [u8]>>(
    par: &bald_par::Par,
    mut image: I,
    scheme: &Scheme<'_>,
    cache: (bald_input_cache_state::CacheRead<'_>, bool, bool),
    lld: bool,
    tables: &[(usize, &[u8])],
    target: Option<I>,
) -> Result<Option<Compressed>> {
    if let Some(dst) = &target {
        anyhow::ensure!(dst.len() == image.len(), "mismatched raw and mapped image sizes");
    }
    if let Some(plan) = plan(par, &image, scheme, cache, lld, tables)? {
        if let Some(mut dst) = target {
            return plan.replace(par, image, &mut dst).map(Some);
        }
        return plan.install(par, &mut image).map(Some);
    }
    for &(at, bytes) in tables {
        let dst = image
            .get_mut(at..)
            .and_then(|tail| tail.get_mut(..bytes.len()))
            .context("deferred relocation table is out of range")?;
        bald_output_build::copy_partial_table(par, dst, bytes);
    }
    if let Some(mut dst) = target {
        bald_output_build::copy_partial_table(par, &mut dst, &image);
    }
    Ok(None)
}

enum Part<'a> {
    Table(&'a [u8]),
    Original(std::ops::Range<usize>),
    Bytes(Vec<u8>),
}

/// Parts in destination order, including both headers. The gaps are zero.
struct Plan<'a> {
    parts: Vec<(usize, Part<'a>)>,
    len: usize,
}

impl Plan<'_> {
    fn replace(
        self,
        par: &bald_par::Par,
        image: impl std::ops::Deref<Target = [u8]>,
        out: &mut [u8],
    ) -> Result<Compressed> {
        if self.len > out.len() {
            return Ok(Compressed::Owned(self.assemble(&image)?));
        }
        // A relocation table can cover hundreds of MiB. Share comparisons
        // of those tables and keep each short compressed shard whole.
        const CHUNK: usize = 1 << 20;
        let mut jobs = Vec::with_capacity(self.parts.len() + self.len / CHUNK);
        let mut raw = Vec::new();
        let mut tail = &mut out[..self.len];
        let mut end = 0;
        for (at, part) in &self.parts {
            let size = match part {
                Part::Bytes(bytes) => bytes.len(),
                Part::Table(bytes) => bytes.len(),
                Part::Original(range) => range.len(),
            };
            let len = at.checked_sub(end).context("overlapping compressed sections")?;
            let gap = tail.split_off_mut(..len).context("invalid compressed section offset")?;
            if gap.iter().any(|&b| b != 0) {
                gap.fill(0);
            }
            let dst = tail.split_off_mut(..size).context("invalid compressed section size")?;
            end = at + size;
            let chunks = dst.chunks_mut(CHUNK);
            match part {
                Part::Original(range) => raw.extend(chunks.zip(image[range.clone()].chunks(CHUNK))),
                Part::Table(bytes) => jobs.extend(chunks.zip(bytes.chunks(CHUNK))),
                Part::Bytes(bytes) => jobs.extend(chunks.zip(bytes.chunks(CHUNK))),
            }
        }
        debug_assert_eq!(end, self.len);
        let compare = |(dst, src): (&mut [u8], &[u8])| {
            if dst != src {
                dst.copy_from_slice(src);
            }
        };
        // Release the raw mapping before faulting in the relocation tables
        // and compressed sections from the previous output.
        par.into_iter(raw).for_each(compare);
        drop(image);
        par.into_iter(jobs).for_each(compare);
        Ok(Compressed::InPlace(end))
    }

    fn install(self, par: &bald_par::Par, image: &mut [u8]) -> Result<Compressed> {
        // For each raw part, all earlier writes must end at or below its
        // source. The part's own move can overlap. Empty sections (e.g.
        // .note.GNU-stack at offset zero) have no bytes to protect.
        let fits = self.len <= image.len()
            && self.parts.iter().all(|(at, part)| match part {
                Part::Original(range) => range.is_empty() || *at <= range.start,
                Part::Bytes(_) | Part::Table(_) => true,
            });
        if !fits {
            return Ok(Compressed::Owned(self.assemble(image)?));
        }
        let mut end = 0;
        for (at, part) in self.parts {
            image[end..at].fill(0);
            match part {
                Part::Original(range) => {
                    end = at + range.len();
                    if range.start != at && !range.is_empty() {
                        image.copy_within(range, at);
                    }
                }
                Part::Table(bytes) => {
                    end = at + bytes.len();
                    bald_output_build::copy_partial_table(par, &mut image[at..end], bytes);
                }
                Part::Bytes(bytes) => {
                    end = at + bytes.len();
                    image[at..end].copy_from_slice(&bytes);
                }
            }
        }
        debug_assert_eq!(end, self.len);
        Ok(Compressed::InPlace(end))
    }

    fn assemble(self, image: &[u8]) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        out.try_reserve_exact(self.len).context("cannot allocate compressed relocatable image")?;
        for (at, part) in self.parts {
            out.resize(at, 0);
            out.extend_from_slice(match &part {
                Part::Bytes(bytes) => bytes,
                Part::Table(bytes) => bytes,
                Part::Original(range) => &image[range.clone()],
            });
        }
        Ok(out)
    }
}

fn plan<'a>(
    par: &bald_par::Par,
    image: &[u8],
    scheme: &Scheme<'_>,
    cache: (bald_input_cache_state::CacheRead<'_>, bool, bool),
    lld: bool,
    tables: &[(usize, &'a [u8])],
) -> Result<Option<Plan<'a>>> {
    let compression = bald_debug_compress::reuse::Cache::new(
        cache.0,
        cache.1,
        bald_relink_reuse::ReuseStore::ElfPartialCompression,
        cache.2,
    );
    if image.len() < 0x34 || image[..4] != *b"\x7fELF" {
        bail!("relocatable output is not an ELF file");
    }
    let format = Format { class64: image[4] == 2, big_endian: image[5] == 2 };
    let word = format.word();
    let fields = if format.class64 { SHDR64 } else { SHDR32 };
    let (shoff_at, shentsize_at) = if format.class64 { (0x28, 0x3a) } else { (0x20, 0x2e) };
    let shoff = format.read(image, shoff_at, word)? as usize;
    let entsize = format.read(image, shentsize_at, 2)? as usize;
    let mut count = format.read(image, shentsize_at + 2, 2)? as usize;
    let mut strndx = format.read(image, shentsize_at + 4, 2)? as usize;
    if count == 0 {
        count = format.read(image, shoff + fields[4], word)? as usize;
    }
    if strndx == usize::from(SHN_XINDEX) {
        strndx = format.read(image, shoff + fields[5], 4)? as usize;
    }
    let header = |index: usize| -> Result<Section> {
        let at = shoff + index * entsize;
        Ok(Section {
            name: format.read(image, at + fields[0], 4)? as u32,
            kind: format.read(image, at + fields[1], 4)? as u32,
            flags: format.read(image, at + fields[2], word)?,
            offset: format.read(image, at + fields[3], word)?,
            size: format.read(image, at + fields[4], word)?,
            align: format.read(image, at + fields[6], word)?,
        })
    };
    let sections = (0..count).map(header).collect::<Result<Vec<_>>>()?;
    let strtab = sections.get(strndx).context("missing section-name table")?;
    let names = image
        .get(strtab.offset as usize..(strtab.offset + strtab.size) as usize)
        .context("section-name table is out of range")?;
    let name_of = |section: &Section| {
        let start = names.get(section.name as usize..).unwrap_or_default();
        &start[..start.iter().position(|&b| b == 0).unwrap_or(start.len())]
    };
    let contents = |section: &Section| -> Result<&[u8]> {
        image
            .get(section.offset as usize..(section.offset + section.size) as usize)
            .context("section contents are out of range")
    };
    let eligible = |index: usize, section: &Section| {
        index != 0
            && section.kind == SHT_PROGBITS
            && section.flags & (SHF_ALLOC | SHF_COMPRESSED) == 0
            && section.size != 0
    };
    if !sections.iter().enumerate().any(|(i, section)| eligible(i, section)) {
        return Ok(None);
    }
    // Each section's replacement bytes, compressed in parallel.
    let mut compressed = {
        par.iter(&sections)
            .enumerate()
            .map_par(|par, (index, section)| -> Result<_> {
                if !eligible(index, section) {
                    return Ok(None);
                }
                let Some(ch_type) = scheme(name_of(section)) else {
                    return Ok(None);
                };
                let data = contents(section)?;
                let mut parts = if ch_type == bald_elf_types::ELFCOMPRESS_ZSTD {
                    compression.zstd_parts(par, data)
                } else {
                    compression.zlib_parts(par, data, bald_debug_compress::ZLIB_LEVEL)
                };
                // Elf64_Chdr: type, reserved, size, alignment; Elf32_Chdr has
                // no reserved word.
                let chdr = if format.class64 { 24 } else { 12 };
                let mut header = vec![0u8; chdr];
                format.write(&mut header, 0, 4, u64::from(ch_type));
                format.write(&mut header, chdr - 2 * word, word, section.size);
                format.write(&mut header, chdr - word, word, section.align);
                let size = chdr + parts.iter().map(Vec::len).sum::<usize>();
                parts.insert(0, header);
                Ok(((size as u64) < section.size).then_some(Replacement { size, parts }))
            })
            .collect::<Result<Vec<_>>>()
    }?;
    if compressed.iter().all(Option::is_none) {
        return Ok(None);
    }
    // Keep the original section order and apply the same file alignment
    // policy as the uncompressed layout, including for raw sections.
    let ehdr: usize = if format.class64 { 64 } else { 52 };
    let mut order: Vec<usize> = (1..count).filter(|&i| sections[i].kind != SHT_NOBITS).collect();
    order.sort_by_key(|&i| sections[i].offset);
    // Compute the final size first. Growing the buffer as we append
    // sections can move large relocation tables several times.
    let mut end = ehdr;
    let mut offsets = vec![0usize; count];
    for &index in &order {
        let section = &sections[index];
        let align = if !lld && compressed[index].is_some() {
            word
        } else {
            let align = file_alignment(section.align, word as u64, lld);
            usize::try_from(align.max(1)).context("section alignment exceeds address space")?
        };
        offsets[index] = end.checked_next_multiple_of(align).context("section alignment overflows")?;
        let size = match &compressed[index] {
            Some(replacement) => replacement.size,
            None => contents(section)?.len(),
        };
        end = offsets[index].checked_add(size).context("section extent overflows")?;
    }
    let new_shoff = end.checked_next_multiple_of(word).context("section header offset overflows")?;
    let mut headers = image.get(shoff..shoff + count * entsize).context("section headers are out of range")?.to_vec();
    let len = new_shoff.checked_add(headers.len()).context("relocatable image size overflows")?;
    let mut header = image[..ehdr].to_vec();
    format.write(&mut header, shoff_at, word, new_shoff as u64);
    for (index, section) in sections.iter().enumerate().skip(1) {
        let at = index * entsize;
        if section.kind != SHT_NOBITS {
            format.write(&mut headers, at + fields[3], word, offsets[index] as u64);
        }
        if let Some(replacement) = &compressed[index] {
            format.write(&mut headers, at + fields[2], word, section.flags | SHF_COMPRESSED);
            format.write(&mut headers, at + fields[4], word, replacement.size as u64);
            if !lld {
                format.write(&mut headers, at + fields[6], word, word as u64);
            }
        }
    }
    let mut parts = vec![(0, Part::Bytes(header))];
    let mut pending = tables.iter().peekable();
    for index in order {
        let mut at = offsets[index];
        if let Some(replacement) = compressed[index].take() {
            for bytes in replacement.parts {
                let size = bytes.len();
                parts.push((at, Part::Bytes(bytes)));
                at += size;
            }
        } else {
            let section = &sections[index];
            let start = section.offset as usize;
            if section.kind == bald_elf_types::SHT_RELA
                && section.size != 0
                && let Some(&&(offset, bytes)) = pending.peek()
                && offset == start
            {
                anyhow::ensure!(section.size == bytes.len() as u64, "deferred relocation table size mismatch");
                parts.push((at, Part::Table(bytes)));
                pending.next();
            } else {
                parts.push((at, Part::Original(start..start + section.size as usize)));
            }
        }
    }
    anyhow::ensure!(pending.next().is_none(), "missing deferred relocation table");
    parts.push((new_shoff, Part::Bytes(headers)));
    Ok(Some(Plan { parts, len }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn in_place_moves_may_overlap_and_clear_alignment_gaps() {
        let mut image: Vec<u8> = (0..64).collect();
        let original = image.clone();
        let plan = Plan {
            parts: vec![
                (0, Part::Bytes(vec![99; 5])),
                (5, Part::Original(0..0)),
                (8, Part::Original(8..11)),
                (12, Part::Original(14..34)),
                (32, Part::Bytes(vec![66; 7])),
                (40, Part::Original(45..54)),
                (56, Part::Bytes(vec![55; 4])),
            ],
            len: 60,
        };
        let Compressed::InPlace(len) = bald_test_support_par::par(|par| plan.install(par, &mut image)).unwrap() else {
            panic!("unexpected allocation")
        };
        assert_eq!(len, 60);
        let mut expected = vec![0; len];
        expected[..5].fill(99);
        expected[8..11].copy_from_slice(&original[8..11]);
        expected[12..32].copy_from_slice(&original[14..34]);
        expected[32..39].fill(66);
        expected[40..49].copy_from_slice(&original[45..54]);
        expected[56..].fill(55);
        assert_eq!(&image[..len], expected);
    }

    #[test]
    fn separate_mapping_uses_final_offsets_and_clears_old_gaps() {
        let table = vec![0x4a; (2 << 20) + 35];
        let end = 32 + table.len();
        let image: Vec<_> = (0..96).collect();
        let plan = || Plan {
            parts: vec![
                (0, Part::Bytes(vec![99; 5])),
                (5, Part::Original(0..0)),
                (8, Part::Original(1..9)),
                (19, Part::Original(55..65)),
                (32, Part::Table(&table)),
                (end + 4, Part::Bytes(vec![88; 2])),
            ],
            len: end + 6,
        };
        let expected = plan().assemble(&image).unwrap();
        let mut mapped = vec![0xaa; expected.len() + 128];
        // One changed byte in each of two chunks, one chunk unchanged.
        mapped[32..end].copy_from_slice(&table);
        mapped[32 + (1 << 20)] ^= 1;
        mapped[end - 1] ^= 1;
        let result = bald_test_support_par::par(|par| plan().replace(par, &image[..], &mut mapped)).unwrap();
        let Compressed::InPlace(len) = result else { panic!("unexpected allocation") };
        assert_eq!(len, expected.len());
        assert_eq!(mapped[..len], expected);
        assert!(mapped[len..].iter().all(|&b| b == 0xaa));

        let mut short = [0xef; 80];
        let result = bald_test_support_par::par(|par| plan().replace(par, &image[..], &mut short)).unwrap();
        let Compressed::Owned(bytes) = result else { panic!("truncated result") };
        assert_eq!(bytes, expected);
        assert_eq!(short, [0xef; 80]);
    }

    #[test]
    fn rightward_moves_and_growth_preserve_the_source() {
        let original: Vec<u8> = (0..64).collect();
        for (start, len) in [(6, 32), (12, 72)] {
            let mut image = original.clone();
            let plan = Plan {
                parts: vec![
                    (0, Part::Bytes(vec![99; 8])),
                    (8, Part::Original(start..start + 12)),
                    (20, Part::Table(b"table")),
                    (len - 1, Part::Bytes(vec![55])),
                ],
                len,
            };
            let Compressed::Owned(bytes) = bald_test_support_par::par(|par| plan.install(par, &mut image)).unwrap()
            else {
                panic!("unsafe in-place move")
            };
            assert_eq!(image, original);
            assert_eq!(bytes.len(), len);
            assert_eq!(&bytes[..8], &[99; 8]);
            assert_eq!(&bytes[8..20], &original[start..start + 12]);
            assert_eq!(&bytes[20..25], b"table");
            assert!(bytes[25..len - 1].iter().all(|&b| b == 0));
            assert_eq!(bytes[len - 1], 55);
        }
    }

    #[test]
    fn ineligible_sections_keep_name_validation_and_never_call_the_scheme() {
        use bald_input_cache_state::CacheHandles;
        for class64 in [false, true] {
            for big_endian in [false, true] {
                let format = Format { class64, big_endian };
                let (ehdr, entsize, shoff_at, counts_at, fields) =
                    if class64 { (64, 64, 40, 58, SHDR64) } else { (52, 40, 32, 46, SHDR32) };
                let names = ehdr + entsize * 3;
                for (kind, flags, size) in [
                    (SHT_NOBITS, 0, 1),
                    (SHT_PROGBITS, SHF_ALLOC, 1),
                    (SHT_PROGBITS, SHF_COMPRESSED, 1),
                    (SHT_PROGBITS, 0, 0),
                ] {
                    let mut image = vec![0; names + 1];
                    image[..6].copy_from_slice(&[
                        0x7f,
                        b'E',
                        b'L',
                        b'F',
                        if class64 { 2 } else { 1 },
                        if big_endian { 2 } else { 1 },
                    ]);
                    format.write(&mut image, shoff_at, format.word(), ehdr as u64);
                    format.write(&mut image, counts_at, 2, entsize as u64);
                    format.write(&mut image, counts_at + 2, 2, 3);
                    format.write(&mut image, counts_at + 4, 2, 1);
                    // The null entry stays ineligible even if its raw fields look compressible.
                    format.write(&mut image, ehdr + fields[1], 4, u64::from(SHT_PROGBITS));
                    format.write(&mut image, ehdr + fields[4], format.word(), 1);
                    let strings = ehdr + entsize;
                    format.write(&mut image, strings + fields[1], 4, 3);
                    format.write(&mut image, strings + fields[3], format.word(), names as u64);
                    format.write(&mut image, strings + fields[4], format.word(), 1);
                    let at = ehdr + 2 * entsize;
                    format.write(&mut image, at + fields[1], 4, u64::from(kind));
                    format.write(&mut image, at + fields[2], format.word(), flags);
                    format.write(&mut image, at + fields[3], format.word(), names as u64 + 1);
                    format.write(&mut image, at + fields[4], format.word(), size);
                    let scheme = |_: &[u8]| -> Option<u32> { panic!("ineligible section reached scheme") };
                    let cache = (CacheHandles::new(None).commit().read(), false, false);
                    assert!(
                        bald_test_support_par::par(|par| cached(par, &image, &scheme, cache, false)).unwrap().is_none()
                    );
                    // With no smaller layout, the whole raw image must
                    // reach the old file, including deferred tables.
                    let mut raw = image.clone();
                    raw.extend_from_slice(&[0; 7]);
                    let mut existing = vec![0x77; raw.len()];
                    let result = bald_test_support_par::par(|par| {
                        compact_mapped(
                            par,
                            raw.as_mut_slice(),
                            &scheme,
                            cache,
                            false,
                            &[(image.len(), b"records")],
                            Some(existing.as_mut_slice()),
                        )
                    })
                    .unwrap();
                    assert!(result.is_none());
                    assert_eq!(&existing[..image.len()], &image);
                    assert_eq!(&existing[image.len()..], b"records");
                    image.pop();
                    assert_eq!(
                        bald_test_support_par::par(|par| cached(par, &image, &scheme, cache, false))
                            .unwrap_err()
                            .to_string(),
                        "section-name table is out of range"
                    );
                }
            }
        }
    }

    #[test]
    fn fixed_width_fields_match_the_original_fold_at_unaligned_and_truncated_offsets() {
        let bytes: Vec<_> = (0..48).map(|i| (i * 37 + 11) as u8).collect();
        for class64 in [false, true] {
            for big_endian in [false, true] {
                let format = Format { class64, big_endian };
                for length in 0..=bytes.len() {
                    let input = &bytes[..length];
                    for offset in 0..=length + 1 {
                        for width in 0..=16 {
                            let expected = input.get(offset..offset + width).map(|field| {
                                let mut value = 0u64;
                                for i in 0..width {
                                    let byte = if big_endian { field[i] } else { field[width - 1 - i] };
                                    value = (value << 8) | u64::from(byte);
                                }
                                value
                            });
                            let actual = format.read(input, offset, width);
                            assert_eq!(
                                actual.as_ref().ok().copied(),
                                expected,
                                "class64={class64}, big={big_endian}, length={length}, offset={offset}, width={width}"
                            );
                            if let Err(error) = actual {
                                assert_eq!(error.to_string(), "relocatable output is truncated");
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn fields_round_trip_in_both_byte_orders() {
        for big_endian in [false, true] {
            let format = Format { class64: true, big_endian };
            let mut bytes = [0u8; 8];
            format.write(&mut bytes, 0, 8, 0x0102_0304_0506_0708);
            assert_eq!(format.read(&bytes, 0, 8).unwrap(), 0x0102_0304_0506_0708);
            assert_eq!(bytes[0], if big_endian { 1 } else { 8 });
        }
    }
}
