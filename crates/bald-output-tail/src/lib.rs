use anyhow::Result;
use bald_error::implementation::{integer_context as int_context, literal, message, missing};
use rayon::prelude::*;

use bald_elf_abi::{Elf32RangeError, Sym, Sym32};
use bald_elf_types::SHN_XINDEX;
use bald_layout_locals::LocalChunk;
use bald_layout_placement::sym_size;
use bald_output_digest::{DIGEST_CHUNK, DigestPartial, digest_chunk_partial};
use bald_output_section_headers::{SectionHeaderPlan, SymbolTables, TailLayout};

const LOCAL_RUN: usize = 1 << 15;

/// One file normally owns a whole local-symbol unit. Large units would
/// make one worker write every symbol and name in a monolithic object.
/// The layout keeps the original units for symbol ownership and indices.
fn split_locals<'link>(
    par: &bald_par::Par,
    chunks: &[LocalChunk<'link>],
    sizes: &[usize],
) -> Option<(Vec<LocalChunk<'link>>, Vec<usize>)> {
    if !chunks.iter().any(|entries| entries.len() >= 2 * LOCAL_RUN) {
        return None;
    }
    let mut units = Vec::with_capacity(chunks.len());
    let mut bytes = Vec::with_capacity(chunks.len());
    for (&entries, &size) in chunks.iter().zip(sizes) {
        // A run made up of unnamed section symbols could change the
        // interpretation of st_name. Keep those units intact.
        let LocalChunk::Full(entries) = entries else {
            units.push(entries);
            bytes.push(size);
            continue;
        };
        if entries.len() < 2 * LOCAL_RUN
            || size == entries.len()
            || entries.chunks(LOCAL_RUN).any(|run| run.iter().all(|(_, name)| name.is_empty()))
        {
            units.push(LocalChunk::Full(entries));
            bytes.push(size);
            continue;
        }
        let lengths: Vec<usize> =
            par.chunks(entries, LOCAL_RUN).map(|run| run.iter().map(|(_, name)| name.len() + 1).sum()).collect();
        if lengths.iter().sum::<usize>() != size {
            return None;
        }
        units.extend(entries.chunks(LOCAL_RUN).map(LocalChunk::Full));
        bytes.extend(lengths);
    }
    Some((units, bytes))
}

pub struct SymbolTablePlan<'a, 'link> {
    pub local_chunks: &'a [LocalChunk<'link>],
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
        ref sections,
        mode: TailMode { compare_reused, hash_id, prepared_covers_output, .. },
    } = request;
    let (shstrtab_off, shndx_table) = (sections.shstrtab_off(), sections.symtab_shndx());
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
        // Without a digest we can write names and symbols together. Avoid
        // revisiting input symbols and staging a second copy of the names.
        let staged = background && hash_id && !class32 && shndx_region.is_none();
        // A large local table can outlast the other section writers.
        // Recount names only when the tables outweigh the file prefix.
        // This also bounds the repeated scans for staged string chunks.
        let split = if tables_size >= tail_off && symbol_count > 2 * LOCAL_RUN && rayon::current_num_threads() > 1 {
            split_locals(par, local_chunks, local_meta)
        } else {
            None
        };
        let (local_chunks, local_meta) =
            split.as_ref().map_or((local_chunks, local_meta), |(chunks, sizes)| (&chunks[..], &sizes[..]));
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
        let write_units = |out: &mut Output<'_>, chunks: &[LocalChunk<'_>], sizes: &[usize]| {
            // Keep the three slice cursors local across the whole group.
            let mut job = std::mem::take(out);
            for (&entries, &size) in chunks.iter().zip(sizes) {
                let Output { symbols, strings, mut indices, start } = job.take(entries.len(), stride, size);
                let entries = match entries {
                    LocalChunk::Full(s) => s,
                    LocalChunk::Indexed(f) => {
                        // Only ordinary little-endian ELF64 files with direct section
                        // indices can use this representation.
                        assert!(!class32 && !big_endian);
                        if let Some(ix) = indices {
                            ix.fill(0);
                        }
                        let mut names = strings;
                        let mut offset = start;
                        let symbols: &mut [Sym] = bytemuck::cast_slice_mut(symbols);
                        for ((mut symbol, name), dest) in f.records().zip(symbols) {
                            symbol.st_name = offset as u32;
                            *dest = symbol;
                            if !staged {
                                let (out, rest) = names.split_at_mut(name.len() + 1);
                                names = rest;
                                bald_output_symbols64::copy_name(name, &mut out[..name.len()]);
                                out[name.len()] = 0;
                            }
                            offset += name.len() + 1;
                        }
                        debug_assert_eq!(offset, start + size);
                        continue;
                    }
                };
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
                    let batch = bald_output_symbols64::Batch::new(entries, symbols);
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
                    bald_output_symbols64::copy_name(name, &mut output[..name.len()]);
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
                write_units(&mut output, &[LocalChunk::Full(entries)], &[bytes])?;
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
                        |(job, entries)| write_units(job, &[LocalChunk::Full(entries)], &[job.strings.len()]),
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
                    .chain(global_syms.chunks(gchunk).map(LocalChunk::Full).zip(global_meta))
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
        sections,
        mode: TailMode { compare_reused, hash_id, tail_chunk, streaming_write, giant_write, .. },
    } = request;
    #[cfg(not(target_os = "linux"))]
    let _ = (streaming_write, giant_write, compare_reused, pages);
    let base = symtab_off + suffix_start as u64;
    // -z nosectionheader: the file ends with the last section. No
    // header table, and none of the name and symbol tables that only
    // a header table could have pointed at.
    if !sections.no_shdrs() {
        let tables = SymbolTables { symtab_off, symtab_size, strtab_off, strtab_size, first_global };
        bald_output_section_headers::write(tail, base, &layout, &sections, tables)?;
    }
    if layout.arch.big_endian() && !sections.no_shdrs() {
        let class = bald_elf_byteorder::Class::of(layout.arch.is_32bit());
        let at =
            usize::try_from(sections.shoff() - base).map_err(|e| int_context(e, "section headers exceed usize"))?;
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
