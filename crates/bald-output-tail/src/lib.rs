mod symbols64;
use anyhow::{Context, Result};
use bald_error::implementation::{integer_context as int_context, literal, message, missing};
use bytemuck::Zeroable;
use rayon::prelude::*;

use bald_elf_abi::{Elf32RangeError, Shdr, Shdr32, Sym, Sym32};
use bald_elf_types::{
    Arch, SHF_INFO_LINK, SHF_LINK_ORDER, SHN_LORESERVE, SHN_XINDEX, SHT_ANDROID_RELR, SHT_DYNAMIC, SHT_DYNSYM,
    SHT_FINI_ARRAY, SHT_GNU_HASH, SHT_GNU_VERDEF, SHT_GNU_VERNEED, SHT_GNU_VERSYM, SHT_HASH, SHT_INIT_ARRAY,
    SHT_PREINIT_ARRAY, SHT_REL, SHT_RELA, SHT_RELR, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::sym_size;
use bald_layout_types::OutputRelocationSection;
use bald_layout_types::SymChunk;
use bald_output_digest::{DIGEST_CHUNK, DigestPartial, digest_chunk_partial};

#[derive(Clone, Copy)]
pub struct TailLayout<'a> {
    pub arch: Arch,
    pub lld: bool,
    pub dynamic_tables: Option<(OutputSectionId, OutputSectionId)>,
    pub plt_relocations: Option<(OutputSectionId, OutputSectionId)>,
    pub outsecs: &'a [OutputSection],
    pub order: &'a [OutputSectionId],
    pub emit_relocs: &'a [OutputRelocationSection],
    pub link_order_targets: &'a [LinkOrderTarget],
    pub verneed_count: usize,
    pub verdef_count: usize,
}

pub struct SymbolTablePlan<'a, 'link> {
    pub local_chunks: &'a [SymChunk<'link>],
    pub global_syms: &'a [(Sym, &'link [u8])],
    pub local_meta: &'a [usize],
    pub global_meta: &'a [usize],
    pub gchunk: usize,
    pub strip: bool,
    pub symtab_off: u64,
    pub symtab_size: u64,
    pub strtab_off: u64,
    pub strtab_size: u64,
    pub first_global: u32,
}

/// `.symtab_shndx`: the true section index of each symbol whose `st_shndx`
/// says `SHN_XINDEX`, which a symbol table needs once the section count
/// reaches `SHN_LORESERVE`. It sits between `.strtab` and `.shstrtab`.
#[derive(Clone, Copy)]
pub struct ShndxTable {
    pub name: u32,
    pub offset: u64,
    pub size: u64,
}

impl ShndxTable {
    /// The table for `symbols` entries after a `.strtab` ending at
    /// `strtab_end`, when `section_names` gave it a name.
    pub fn after(name: Option<u32>, strtab_end: u64, symbols: u64) -> Option<Self> {
        name.map(|name| Self { name, offset: strtab_end.next_multiple_of(4), size: symbols * 4 })
    }

    pub fn end(self) -> u64 {
        self.offset + self.size
    }
}

/// A header plan borrows one complete section-name table.
#[cfg_attr(doctest, doc = include_str!("../tests/sections.md"))]
pub struct SectionHeaderPlan<'a> {
    shstrtab_off: u64,
    shoff: u64,
    no_shdrs: bool,
    shstrtab: &'a [u8],
    name_offsets: &'a [u32],
    /// `.symtab`'s and `.strtab`'s names, or `None` under `-s`, which
    /// leaves both headers out as GNU ld and lld do.
    symtab_name: Option<u32>,
    strtab_name: Option<u32>,
    symtab_shndx: Option<ShndxTable>,
    shstrtab_name: u32,
}

impl SectionHeaderPlan<'_> {
    #[inline]
    pub fn shoff(&self) -> u64 {
        self.shoff
    }

    #[inline]
    pub fn has_symtab_shndx(&self) -> bool {
        self.symtab_shndx.is_some()
    }
}

#[derive(Clone, Copy)]
pub struct TailMode {
    pub compare_reused: bool,
    pub hash_id: bool,
    pub tail_chunk: usize,
    pub streaming_write: bool,
    pub giant_write: bool,
    pub prepared_covers_output: bool,
}

pub struct TailRequest<'a, 'link> {
    /// Only shared file mappings may discard the finished bytes.
    pub pages: Option<bald_output_unmap::pages::FilePages<'a>>,
    pub layout: TailLayout<'a>,
    pub symbols: SymbolTablePlan<'a, 'link>,
    pub sections: SectionHeaderPlan<'a>,
    pub mode: TailMode,
}

#[derive(Clone, Copy)]
struct SectionNumbering {
    output_count: usize,
    symtab: u32,
    strtab: u32,
}

#[derive(Clone, Copy, Default)]
struct SectionLinks {
    relocation_target: Option<u32>,
    order_target: Option<u32>,
}

/// Resolve section relationships once instead of searching the output order
/// and link-order list for every header. Ordinary links allocate nothing.
/// The caller has already validated every section in `order`.
// Keep this optional indexing pass out of write_tail: inlining it slowed
// ordinary small links even when neither kind of relationship was present.
#[cold]
#[inline(never)]
fn index_section_links(
    output_count: usize,
    order: &[OutputSectionId],
    numbering: SectionNumbering,
    relocations: &[OutputRelocationSection],
    ordered: &[LinkOrderTarget],
) -> Vec<SectionLinks> {
    if relocations.is_empty() && ordered.is_empty() {
        return Vec::new();
    }
    let mut indices = vec![0u32; output_count];
    for (position, section) in order.iter().enumerate() {
        // The first header wins if an ID occurs more than once.
        if indices[section.index()] == 0 {
            indices[section.index()] = numbering.output(position);
        }
    }
    let index_of = |section: OutputSectionId| indices.get(section.index()).copied().unwrap_or(0);
    let mut links = vec![SectionLinks::default(); output_count];
    for relocation in relocations {
        if let Some(link) = links.get_mut(relocation.section.index()) {
            // The last relocation record for a section wins.
            link.relocation_target = Some(index_of(relocation.target));
        }
    }
    for target in ordered {
        if let Some(link) = links.get_mut(target.section.index()) {
            // The first link-order record wins.
            link.order_target.get_or_insert_with(|| index_of(target.target));
        }
    }
    links
}

impl SectionNumbering {
    fn new(output_count: usize) -> Result<Self> {
        // The four mandatory headers, and room for `.symtab_shndx`.
        let section_count = output_count.checked_add(5).context("ELF section count overflows usize")?;
        let section_count =
            u32::try_from(section_count).map_err(|e| int_context(e, "ELF section count exceeds u32"))?;
        Ok(Self { output_count, symtab: section_count - 4, strtab: section_count - 3 })
    }

    #[inline]
    fn output(self, index: usize) -> u32 {
        debug_assert!(index < self.output_count);
        // `new` proved that output_count + the four mandatory section
        // headers fits u32, so every preceding output index does too.
        index as u32 + 1
    }
}

/// `.shstrtab`'s bytes and the offsets of the names the headers use.
pub struct SectionNames {
    bytes: Vec<u8>,
    offsets: Vec<u32>,
    symtab: Option<u32>,
    strtab: Option<u32>,
    symtab_shndx: Option<u32>,
    shstrtab: u32,
}

impl SectionNames {
    /// Borrow the name bytes and their offsets together, including the
    /// optional extended-index table selected for this header order.
    pub fn headers(&self, strtab_end: u64, symbols: u64, no_shdrs: bool) -> SectionHeaderPlan<'_> {
        let symtab_shndx = ShndxTable::after(self.symtab_shndx, strtab_end, symbols);
        let shstrtab_off = symtab_shndx.map_or(strtab_end, ShndxTable::end);
        SectionHeaderPlan {
            shstrtab_off,
            shoff: if no_shdrs { 0 } else { (shstrtab_off + self.bytes.len() as u64).next_multiple_of(8) },
            no_shdrs,
            shstrtab: &self.bytes,
            name_offsets: &self.offsets,
            symtab_name: self.symtab,
            strtab_name: self.strtab,
            symtab_shndx,
            shstrtab_name: self.shstrtab,
        }
    }
}

/// Build `.shstrtab`: each output section's name in header order, then
/// `.symtab` and `.strtab` when `symbol_tables` (and `.symtab_shndx` when
/// a section index reaches `SHN_LORESERVE`), then `.shstrtab`.
pub fn section_names(outsecs: &[OutputSection], order: &[OutputSectionId], symbol_tables: bool) -> SectionNames {
    let mut bytes = vec![0];
    let mut offsets = Vec::with_capacity(outsecs.len());
    for &i in order {
        let section = &outsecs[i];
        offsets.push(bytes.len() as u32);
        bytes.extend_from_slice(&section.name);
        bytes.push(0);
    }
    let (symtab, strtab) = if symbol_tables {
        let symtab = bytes.len() as u32;
        bytes.extend_from_slice(b".symtab\0");
        let strtab = bytes.len() as u32;
        bytes.extend_from_slice(b".strtab\0");
        (Some(symtab), Some(strtab))
    } else {
        (None, None)
    };
    let symtab_shndx = (symbol_tables && order.len() >= usize::from(SHN_LORESERVE)).then(|| {
        let name = bytes.len() as u32;
        bytes.extend_from_slice(b".symtab_shndx\0");
        name
    });
    let shstrtab = bytes.len() as u32;
    bytes.extend_from_slice(b".shstrtab\0");
    SectionNames { bytes, offsets, symtab, strtab, symtab_shndx, shstrtab }
}

pub fn write_tail(
    par: &bald_par::Par,
    request: TailRequest<'_, '_>,
    tail: &mut [u8],
) -> Result<Option<Vec<DigestPartial>>> {
    let TailRequest {
        pages,
        layout,
        symbols:
            SymbolTablePlan {
                local_chunks,
                global_syms,
                local_meta,
                global_meta,
                gchunk,
                strip,
                symtab_off,
                symtab_size,
                strtab_off,
                strtab_size,
                ..
            },
        sections: SectionHeaderPlan { shstrtab_off, symtab_shndx: shndx_table, .. },
        mode: TailMode { compare_reused, hash_id, prepared_covers_output, .. },
    } = request;
    let tail_off = usize::try_from(symtab_off).map_err(|e| int_context(e, "symbol-table offset exceeds usize"))?;
    if !strip {
        // Assemble .symtab/.strtab in place. Fresh mmap pages are zero, so
        // the null symbol and every NUL terminator come for free. The
        // per-chunk (count, name-bytes) totals give every chunk its exact
        // (symbol index, string offset) base, so the scatter runs in parallel.
        let symtab_end =
            symtab_off.checked_add(symtab_size).ok_or_else(|| missing("symbol-table range overflows u64"))?;
        if symtab_end != strtab_off {
            return Err(literal("symbol table does not end at the string-table offset"));
        }
        let strtab_end =
            strtab_off.checked_add(strtab_size).ok_or_else(|| missing("string-table range overflows u64"))?;
        let tables_end = shndx_table.map_or(strtab_end, |table| {
            if table.offset < strtab_end {
                return u64::MAX;
            }
            table.end()
        });
        if tables_end != shstrtab_off {
            return Err(literal("symbol tables do not end at the section-name table offset"));
        }
        let tables_size = usize::try_from(
            shstrtab_off
                .checked_sub(symtab_off)
                .ok_or_else(|| missing("section-name table precedes the symbol table"))?,
        )
        .map_err(|e| int_context(e, "symbol and string tables exceed usize"))?;
        let symtab_size =
            usize::try_from(symtab_size).map_err(|e| int_context(e, "symbol-table size exceeds usize"))?;
        let table_region =
            tail.get_mut(..tables_size).ok_or_else(|| missing("symbol and string tables exceed the tail buffer"))?;
        let (sym_region, str_region) = table_region.split_at_mut(symtab_size);
        let strtab_len = usize::try_from(strtab_size).map_err(|e| int_context(e, "string-table size exceeds usize"))?;
        let (str_region, shndx_region) = str_region.split_at_mut(strtab_len.min(str_region.len()));
        // Clear the padding and null index here. Each writer clears its
        // remaining indices before comparing or replacing its symbols.
        let shndx_region = shndx_table.map(|table| {
            let pad = (table.offset - strtab_end) as usize;
            let (padding, indices) = shndx_region.split_at_mut(pad.min(shndx_region.len()));
            padding.fill(0);
            indices
        });
        // One entry's width in the FILE, which is the only place the two
        // ELF classes differ here: the table is built out of 64-bit
        // symbols either way and narrowed as each is stored.
        let stride = usize::try_from(sym_size(layout.arch))
            .map_err(|e| int_context(e, "ELF symbol-table stride exceeds usize"))?;
        if local_meta.len() != local_chunks.len() {
            return Err(literal("local symbol metadata count does not match the local chunks"));
        }
        if gchunk == 0 && !global_syms.is_empty() {
            return Err(literal("global symbol chunk size is zero"));
        }
        let gchunk = gchunk.max(1);
        let global_chunk_count = global_syms.len().div_ceil(gchunk);
        if global_meta.len() != global_chunk_count {
            return Err(literal("global symbol metadata count does not match the global chunks"));
        }
        let symbol_count = local_chunks
            .iter()
            .try_fold(1usize, |total, chunk| total.checked_add(chunk.len()))
            .ok_or_else(|| missing("symbol count overflows usize"))?
            .checked_add(global_syms.len())
            .ok_or_else(|| missing("symbol count overflows usize"))?;
        let expected_symtab =
            symbol_count.checked_mul(stride).ok_or_else(|| missing("symbol-table size overflows usize"))?;
        if shndx_region.as_ref().is_some_and(|region| region.len() != symbol_count * 4) {
            return Err(literal("extended section-index table does not hold one entry per symbol"));
        }
        if expected_symtab != sym_region.len() {
            return Err(message(format!(
                "symbol table has {} bytes, but {} symbols require {expected_symtab}",
                sym_region.len(),
                symbol_count
            )));
        }
        let expected_strtab = local_meta
            .iter()
            .chain(global_meta)
            .try_fold(1usize, |total, &size| total.checked_add(size))
            .ok_or_else(|| missing("string-table size overflows usize"))?;
        if expected_strtab != str_region.len() {
            return Err(message(format!(
                "string table has {} bytes, but symbol names require {expected_strtab}",
                str_region.len()
            )));
        }
        let class32 = layout.arch.is_32bit();
        // A large table is assembled by digest chunk after the entries.
        let background = !compare_reused
            && strtab_size >= bald_output_strtab::MIN
            && cfg!(target_os = "linux")
            && !bald_execution::embedded();
        let staged = background && !class32 && shndx_region.is_none();
        // On a reused mapping nothing is pre-zeroed: the null symbol,
        // the strtab's leading NUL, and every terminator are written
        // explicitly (free on a fresh mapping, required on reuse).
        sym_region[..stride].fill(0);
        str_region[0] = 0;
        // `st_name` is u32 in both ELF classes. Validate the largest
        // possible offset once before writing either class.
        u32::try_from(str_region.len().saturating_sub(1)).map_err(|_| Elf32RangeError::new("symbol-name offset"))?;
        #[derive(Default)]
        struct Output<'a> {
            symbols: &'a mut [u8],
            strings: &'a mut [u8],
            indices: Option<&'a mut [u8]>,
            start: usize,
        }

        impl<'a> Output<'a> {
            // The totals checked above bound every prefix of these same chunks.
            fn take(&mut self, count: usize, stride: usize, name_bytes: usize) -> Output<'a> {
                let start = self.start;
                self.start += name_bytes;
                Output {
                    symbols: self.symbols.split_off_mut(..count * stride).unwrap(),
                    strings: self.strings.split_off_mut(..name_bytes).unwrap(),
                    indices: self.indices.as_mut().map(|table| table.split_off_mut(..count * 4).unwrap()),
                    start,
                }
            }
        }

        let mut output = Output {
            symbols: &mut sym_region[stride..],
            strings: &mut str_region[1..],
            indices: shndx_region.map(|table| {
                table[..4].fill(0);
                &mut table[4..]
            }),
            start: 1,
        };
        let big_endian = layout.arch.big_endian();
        let write_units = |out: &mut Output<'_>, chunks: &[SymChunk<'_>], sizes: &[usize]| {
            // Keep the three slice cursors local across the whole group.
            let mut job = std::mem::take(out);
            for (&entries, &size) in chunks.iter().zip(sizes) {
                let Output { symbols, strings, mut indices, start } = job.take(entries.len(), stride, size);
                // Only generated section-symbol units use the leading NUL.
                // Empty FILE scope markers retain their allocated string offset.
                let unnamed = strings.len() == entries.len()
                    && entries.iter().all(|(symbol, _)| symbol.sym_type() == bald_elf_types::STT_SECTION);
                if let Some(indices) = &mut indices {
                    indices.fill(0);
                }
                if compare_reused && !big_endian {
                    let compare =
                        if unnamed { bald_output_tail_compare::unnamed } else { bald_output_tail_compare::unchanged };
                    if compare(entries, symbols, strings, indices.as_deref(), start, class32)? {
                        continue;
                    }
                }
                // Until st_name is replaced it carries the extended section index.
                if let Some(indices) = indices {
                    for ((sym, _), slot) in entries.iter().zip(indices.as_chunks_mut::<4>().0) {
                        if sym.st_shndx == SHN_XINDEX {
                            *slot = if big_endian { sym.st_name.to_be_bytes() } else { sym.st_name.to_le_bytes() };
                        }
                    }
                }
                if !class32 {
                    let batch = symbols64::Batch::new(entries, symbols);
                    if staged {
                        if unnamed {
                            batch.write_entries::<true>(start);
                        } else {
                            batch.write_entries::<false>(start);
                        }
                    } else if unnamed {
                        batch.write::<true>(strings, start);
                    } else {
                        batch.write::<false>(strings, start);
                    }
                    continue;
                }
                let symbols: &mut [Sym32] = bytemuck::cast_slice_mut(symbols);
                assert_eq!(symbols.len(), entries.len());
                let mut strings = strings;
                let mut offset = start;
                for (&(mut sym, name), slot) in entries.iter().zip(symbols) {
                    sym.st_name = if unnamed { 0 } else { offset as u32 };
                    *slot = Sym32::try_from(&sym)?;
                    let (output, rest) = strings.split_at_mut(name.len() + 1);
                    strings = rest;
                    symbols64::copy_name(name, &mut output[..name.len()]);
                    output[name.len()] = 0;
                    offset += name.len() + 1;
                }
            }
            *out = job;
            Ok::<_, Elf32RangeError>(())
        };
        if rayon::current_num_threads() == 1 {
            write_units(&mut output, local_chunks, local_meta)?;
            for (entries, &bytes) in global_syms.chunks(gchunk).zip(global_meta) {
                write_units(&mut output, std::slice::from_ref(&entries), &[bytes])?;
            }
        } else {
            // Amortize slice setup across small files. Close the group at a
            // large input so two large chunks never have to run on one worker.
            let max_units = if prepared_covers_output && strtab_len >= 1 << 20 { 1 } else { usize::MAX };
            let mut locals = Vec::with_capacity(local_chunks.len().div_ceil(64));
            let (mut from, mut count, mut bytes) = (0, 0, 0);
            for (i, (entries, &size)) in local_chunks.iter().zip(local_meta).enumerate() {
                count += entries.len();
                bytes += size;
                let to = i + 1;
                if to - from == 64 || count >= 256 || bytes >= 16 << 10 || to == local_chunks.len() {
                    locals.push((from..to, output.take(count, stride, bytes)));
                    (from, count, bytes) = (to, 0, 0);
                }
            }
            // Global chunks are large enough to keep independently stealable.
            let mut globals: Vec<_> = global_syms
                .chunks(gchunk)
                .zip(global_meta)
                .map(|(entries, &size)| output.take(entries.len(), stride, size))
                .collect();
            let (locals, globals) = par.join(
                |par| {
                    par.iter_mut(&mut locals).with_max_len(max_units).try_for_each(|(range, job)| {
                        write_units(job, &local_chunks[range.clone()], &local_meta[range.clone()])
                    })
                },
                |par| {
                    par.iter_mut(&mut globals).zip(par.chunks(global_syms, gchunk)).with_max_len(1).try_for_each(
                        |(job, entries)| write_units(job, std::slice::from_ref(&entries), &[job.strings.len()]),
                    )
                },
            );
            locals?;
            globals?;
        }
        if big_endian {
            bald_elf_byteorder::swap_records(par, sym_region, bald_elf_byteorder::Class::of(class32).sym);
        }
        if background {
            let start = usize::try_from(strtab_off).map_err(|e| int_context(e, "string-table offset exceeds usize"))?;
            let end = usize::try_from(strtab_end).map_err(|e| int_context(e, "string-table end exceeds usize"))?;
            let chunks = start.div_ceil(DIGEST_CHUNK)..end / DIGEST_CHUNK;
            let staged_hashes = staged.then(|| {
                let mut offset = 1;
                let names: Vec<_> = local_chunks
                    .iter()
                    .copied()
                    .zip(local_meta)
                    .chain(global_syms.chunks(gchunk).zip(global_meta))
                    .map(|(entries, &bytes)| {
                        let start = offset;
                        offset += bytes;
                        (start, entries)
                    })
                    .collect();
                bald_output_strtab::write(par, &names, str_region, start, hash_id).1
            });
            // Both cuts are digest boundaries inside the checked string table.
            let suffix_start = chunks.end * DIGEST_CHUNK - tail_off;
            let (tables, suffix) = tail.split_at_mut(suffix_start);
            let (prefix, whole) = tables.split_at_mut(chunks.start * DIGEST_CHUNK - tail_off);
            let tail_chunk = request.mode.tail_chunk;
            let (result, hashed) =
                bald_output_strtab::with_background(whole, chunks.start, pages, hash_id && !staged, || {
                    finish_tail(par, request, prefix, suffix, suffix_start)
                })
                .map_err(|_| literal("string-table digest thread panicked"))?;
            let mut partials = result?;
            if let Some(slots) = &mut partials {
                for (chunk, partial) in chunks.zip(staged_hashes.unwrap_or(hashed)) {
                    if let Some(slot) = chunk.checked_sub(tail_chunk).and_then(|at| slots.get_mut(at)) {
                        *slot = partial;
                    }
                }
            }
            return Ok(partials);
        }
    }
    finish_tail(par, request, &[], tail, 0)
}

// The worker owns the gap between prefix and tail. All headers lie in tail.
fn finish_tail(
    par: &bald_par::Par,
    request: TailRequest<'_, '_>,
    prefix: &[u8],
    tail: &mut [u8],
    suffix_start: usize,
) -> Result<Option<Vec<DigestPartial>>> {
    let TailRequest {
        pages,
        layout,
        symbols: SymbolTablePlan { symtab_off, symtab_size, strtab_off, strtab_size, first_global, .. },
        sections:
            SectionHeaderPlan {
                shstrtab_off,
                shoff,
                no_shdrs,
                shstrtab,
                name_offsets,
                symtab_name,
                strtab_name,
                symtab_shndx: shndx_table,
                shstrtab_name,
            },
        mode: TailMode { compare_reused, hash_id, tail_chunk, streaming_write, giant_write, .. },
    } = request;
    #[cfg(not(target_os = "linux"))]
    let _ = (streaming_write, giant_write, compare_reused, pages);
    let base = symtab_off + suffix_start as u64;
    // -z nosectionheader: the file ends with the last section. No
    // header table, and none of the name and symbol tables that only
    // a header table could have pointed at.
    if !no_shdrs {
        if name_offsets.len() != layout.order.len() {
            return Err(literal("section-name offset count does not match output-section order"));
        }
        for &section in layout.order {
            if layout.outsecs.get(section.index()).is_none() {
                return Err(literal("output-section order contains an out-of-range index"));
            }
        }
        let numbering = SectionNumbering::new(layout.order.len())?;
        let verneed_count =
            u32::try_from(layout.verneed_count).map_err(|e| int_context(e, "ELF version-need count exceeds u32"))?;
        let verdef_count = u32::try_from(layout.verdef_count)
            .map_err(|e| int_context(e, "ELF version-definition count exceeds u32"))?;
        let shstr_start = usize::try_from(
            shstrtab_off.checked_sub(base).ok_or_else(|| missing("section-name table precedes the tail"))?,
        )
        .map_err(|e| int_context(e, "section-name table offset exceeds usize"))?;
        let shstr_end = shstr_start
            .checked_add(shstrtab.len())
            .ok_or_else(|| missing("section-name table range overflows usize"))?;
        let shoff_relative =
            usize::try_from(shoff.checked_sub(base).ok_or_else(|| missing("section-header table precedes the tail"))?)
                .map_err(|e| int_context(e, "section-header table offset exceeds usize"))?;
        if shstr_end > shoff_relative {
            return Err(literal("section-name table overlaps the section-header table"));
        }
        tail.get_mut(shstr_start..shstr_end)
            .ok_or_else(|| missing("section-name table exceeds the tail buffer"))?
            .copy_from_slice(shstrtab);
        // Alignment pad up to the section header table (<= 7 bytes).
        tail.get_mut(shstr_end..shoff_relative)
            .ok_or_else(|| missing("section-header padding exceeds the tail buffer"))?
            .fill(0);

        // Section metadata readers (readelf, gdb) expect: dynsym/rela link
        // to their string/symbol tables with the right entry sizes.
        let shdr_index = |name: &[u8]| -> u32 {
            layout
                .order
                .iter()
                .position(|section| layout.outsecs[*section].name.as_ref() == name)
                .map(|p| numbering.output(p))
                .unwrap_or(0)
        };
        // Backend IDs can remain private after a script absorbs their bytes.
        // Prefer identity; otherwise require containment in both file and virtual
        // address space so an overlapping VMA alone cannot select the host.
        let table_index = |id: OutputSectionId| {
            let host = layout.outsecs[id].combined_host().unwrap_or(id);
            layout
                .order
                .iter()
                .position(|&section| section == host)
                .or_else(|| {
                    let target = &layout.outsecs[host];
                    layout.order.iter().position(|&section| {
                        let output = &layout.outsecs[section];
                        target.size != 0
                            && (output.flags & bald_elf_types::SHF_ALLOC) == (target.flags & bald_elf_types::SHF_ALLOC)
                            && target.addr >= output.addr
                            && target.offset >= output.offset
                            && target.addr - output.addr == (target.offset - output.offset)
                            && (target.offset - output.offset) <= output.size.saturating_sub(target.size)
                            && target.size <= output.size
                    })
                })
                .map_or(0, |position| numbering.output(position))
        };
        let (dynsym_shndx, dynstr_shndx) = layout
            .dynamic_tables
            .map(|(symbols, strings)| (table_index(symbols), table_index(strings)))
            .unwrap_or_else(|| (shdr_index(b".dynsym"), shdr_index(b".dynstr")));

        let plt_links =
            layout.plt_relocations.map(|(relocations, target)| (table_index(relocations), table_index(target)));

        // --emit-relocs sections point at the static symbol table and at the
        // section they describe, not at .dynsym like the loader's own.
        let symtab_shndx = numbering.symtab;
        let links = index_section_links(
            layout.outsecs.len(),
            layout.order,
            numbering,
            layout.emit_relocs,
            layout.link_order_targets,
        );

        let mut shdrs: Vec<Shdr> = vec![Shdr::zeroed()];
        for (k, &i) in layout.order.iter().enumerate() {
            let osec = &layout.outsecs[i];
            let links = links.get(i.index()).copied().unwrap_or_default();
            if let Some(target) = links.relocation_target {
                shdrs.push(Shdr {
                    sh_name: name_offsets[k],
                    sh_type: if layout.arch.uses_rela() { SHT_RELA } else { SHT_REL },
                    sh_flags: osec.flags,
                    sh_addr: 0,
                    sh_offset: osec.offset.get(),
                    sh_size: osec.size,
                    sh_link: symtab_shndx,
                    sh_info: target,
                    sh_addralign: osec.align,
                    // i386 emits REL here, eight bytes an entry; RV32
                    // Elf32_Rela, twelve.
                    sh_entsize: layout.arch.reloc_entry_size(),
                });
                continue;
            }
            let word = layout.arch.word_size();
            let (sh_link, sh_info, sh_entsize) = match osec.sh_type {
                bald_elf_types::SHT_PROGBITS if osec.name.as_ref() == b".stab" => {
                    let strings = layout.order.iter().position(|section| {
                        let section = &layout.outsecs[*section];
                        section.sh_type == SHT_STRTAB && section.name.as_ref() == b".stabstr"
                    });
                    strings.map_or((0, 0, osec.entsize), |index| (numbering.output(index), 0, 12))
                }
                SHT_DYNSYM => (dynstr_shndx, 1, sym_size(layout.arch)),
                // A 32-bit image's dynamic relocations are REL: eight
                // bytes, addend in the content.
                // The PLT's relocations name the GOT they patch, as ld's
                // and lld's do (`.plt` is that GOT on PPC).
                SHT_RELA | SHT_REL => (
                    dynsym_shndx,
                    match plt_links {
                        Some((relocations, target)) if relocations == numbering.output(k) => target,
                        _ => match osec.name.as_ref() {
                            b".rela.plt" | b".rel.plt" => match shdr_index(b".got.plt") {
                                0 => shdr_index(b".plt"),
                                got => got,
                            },
                            _ => 0,
                        },
                    },
                    if osec.sh_type == SHT_RELA { layout.arch.reloc_entry_size() } else { 8 },
                ),
                // .relr.dyn: word-sized entries, no symbol table (relative
                // only). sh_entsize MUST be set — bfd (gdb/objdump/strip)
                // rejects the whole file as "not recognized" if a SHT_RELR
                // section has entsize 0, even though the kernel loads it fine.
                SHT_RELR | SHT_ANDROID_RELR | bald_aarch64_pauth::SHT_AARCH64_AUTH_RELR => (0, 0, word),
                bald_android_relocs::SHT_REL | bald_android_relocs::SHT_RELA if osec.backend_metadata.produced() => {
                    (dynsym_shndx, 0, 1)
                }
                SHT_HASH => (dynsym_shndx, 0, layout.arch.sysv_hash_word()),
                // bfd: `arch_size == 64 ? 0 : 4`; lld writes 0.
                SHT_GNU_HASH => (dynsym_shndx, 0, if layout.lld || word == 8 { 0 } else { 4 }),
                SHT_DYNAMIC => (dynstr_shndx, 0, word * 2),
                SHT_GNU_VERSYM => (dynsym_shndx, 0, 2),
                // sh_info = number of Verneed entries.
                SHT_GNU_VERNEED => (dynstr_shndx, verneed_count, 0),
                // sh_info = number of Verdef entries.
                SHT_GNU_VERDEF => (dynstr_shndx, verdef_count, 0),
                // The arrays are tables of pointers, and ld says so:
                // an entry size of one word is what a reader uses to walk one.
                SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY => (0, 0, word),
                _ if osec.name.as_ref() == b".stab" && shdr_index(b".stabstr") != 0 => (shdr_index(b".stabstr"), 0, 12),
                _ => (0, u32::from(osec.mbind_node), osec.entsize),
            };
            // SHF_LINK_ORDER survives into the output, pointing at the
            // output section this one describes — the header a reader
            // needs to know the two run in parallel.
            let (sh_flags, sh_link) = match links.order_target {
                Some(target) => (osec.flags | SHF_LINK_ORDER, target),
                None => (osec.flags, sh_link),
            };
            let sh_info = if osec.flags & 0x0100_0000 != 0 { u32::from(osec.mbind_node) } else { sh_info };
            let sh_flags = match osec.sh_type {
                SHT_RELA | SHT_REL if sh_info != 0 => sh_flags | SHF_INFO_LINK,
                _ => sh_flags,
            };
            shdrs.push(Shdr {
                sh_name: name_offsets[k],
                sh_type: osec.sh_type,
                sh_flags,
                sh_addr: osec.addr,
                sh_offset: osec.offset.get(),
                sh_size: osec.size,
                sh_link,
                sh_info,
                // LLD keeps the requested alignment after warning about an
                // unaligned script address; BFD reduces it to divide the VMA.
                sh_addralign: if layout.lld {
                    osec.align.max(1)
                } else {
                    (osec.align.max(1) | osec.addr).isolate_lowest_one()
                },
                sh_entsize,
            });
        }
        let strtab_shndx = numbering.strtab;
        if let (Some(symtab_name), Some(strtab_name)) = (symtab_name, strtab_name) {
            shdrs.push(Shdr {
                sh_name: symtab_name,
                sh_type: SHT_SYMTAB,
                sh_offset: symtab_off,
                sh_size: symtab_size,
                sh_link: strtab_shndx,
                sh_info: first_global,
                sh_addralign: layout.arch.word_size(),
                sh_entsize: sym_size(layout.arch),
                ..Shdr::zeroed()
            });
            shdrs.push(Shdr {
                sh_name: strtab_name,
                sh_type: SHT_STRTAB,
                sh_offset: strtab_off,
                sh_size: strtab_size,
                sh_addralign: 1,
                ..Shdr::zeroed()
            });
            if let Some(table) = shndx_table {
                shdrs.push(Shdr {
                    sh_name: table.name,
                    sh_type: SHT_SYMTAB_SHNDX,
                    sh_offset: table.offset,
                    sh_size: table.size,
                    sh_link: symtab_shndx,
                    sh_addralign: 4,
                    sh_entsize: 4,
                    ..Shdr::zeroed()
                });
            }
        }
        shdrs.push(Shdr {
            sh_name: shstrtab_name,
            sh_type: SHT_STRTAB,
            sh_offset: shstrtab_off,
            sh_size: u64::try_from(shstrtab.len()).map_err(|e| int_context(e, "section-name table exceeds u64"))?,
            sh_addralign: 1,
            ..Shdr::zeroed()
        });
        let section_count = shdrs.len();
        let section_name_index = section_count - 1;
        if section_count >= usize::from(SHN_LORESERVE) {
            shdrs[0].sh_size =
                u64::try_from(section_count).map_err(|e| int_context(e, "ELF section-header count exceeds u64"))?;
        }
        if section_name_index >= usize::from(SHN_LORESERVE) {
            shdrs[0].sh_link = u32::try_from(section_name_index)
                .map_err(|e| int_context(e, "section-name table index exceeds u32"))?;
        }
        let narrowed: Vec<Shdr32>;
        let shdr_bytes: &[u8] = if layout.arch.is_32bit() {
            narrowed = shdrs.iter().map(Shdr32::try_from).collect::<Result<_, _>>()?;
            bytemuck::cast_slice(&narrowed)
        } else {
            bytemuck::cast_slice(&shdrs)
        };
        let shdr_end = shoff_relative
            .checked_add(shdr_bytes.len())
            .ok_or_else(|| missing("section-header table range overflows usize"))?;
        tail.get_mut(shoff_relative..shdr_end)
            .ok_or_else(|| missing("section-header table exceeds the tail buffer"))?
            .copy_from_slice(shdr_bytes);
    }
    if layout.arch.big_endian() && !no_shdrs {
        let class = bald_elf_byteorder::Class::of(layout.arch.is_32bit());
        let at = usize::try_from(shoff - base).map_err(|e| int_context(e, "section headers exceed usize"))?;
        bald_elf_byteorder::swap_records(par, &mut tail[at..], class.shdr);
    }
    if !hash_id {
        return Ok(None);
    }
    let tail_off = symtab_off as usize;
    let len = suffix_start + tail.len();
    let tail_start = tail_chunk
        .checked_mul(DIGEST_CHUNK)
        .ok_or_else(|| missing("tail digest offset overflows usize"))?
        .checked_sub(tail_off)
        .ok_or_else(|| missing("tail digest begins before the tail buffer"))?
        .min(len);
    let digest_chunk_count = (len - tail_start).div_ceil(DIGEST_CHUNK);
    tail_chunk
        .checked_add(digest_chunk_count.saturating_sub(1))
        .ok_or_else(|| missing("tail chunk count overflows usize"))?;
    let partials: Vec<DigestPartial> = par
        .into_iter(0..digest_chunk_count)
        .map(|k| {
            let chunk_index = tail_chunk + k;
            let at = tail_start + k * DIGEST_CHUNK;
            let bytes = if at >= suffix_start {
                &tail[at - suffix_start..]
            } else if at < prefix.len() {
                &prefix[at..]
            } else {
                // Filled from the worker or staged hashes after the join.
                return DigestPartial::default();
            };
            let chunk = &bytes[..bytes.len().min(DIGEST_CHUNK)];
            let partial = digest_chunk_partial(chunk_index, chunk);
            #[cfg(target_os = "linux")]
            if ((streaming_write && !giant_write) || compare_reused)
                && let Some(pages) = pages
            {
                pages.discard(&chunk[..chunk.len() & !4095]);
            }
            partial
        })
        .collect();
    Ok(Some(partials))
}

#[cfg(test)]
mod tests {
    include!("../tests/unit/sections.rs");
}
