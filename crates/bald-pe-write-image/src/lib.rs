#![forbid(clippy::pub_use)]

use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SCN_CNT_CODE;
use bald_error::implementation::integer_context as int_context;
use bald_pe_fast_reloc::thunk::{write_i386, write_import_thunk};
use bald_pe_import as import;
use bald_pe_write_plan::{aligned_size, output_range};
use bald_pe_write_prepare::{IdataSection, Prepared};
use rayon::prelude::*;

use bald_pe_image_layout::symbols::ImportAddresses;
use bald_pe_image_section_layout::ImageLayout;

pub fn build(
    par: &bald_par::Par,
    prepared: &Prepared<'_>,
    layout: &ImageLayout,
    extra_room: usize,
    target: Option<&bald_pe_write_plan::ImageTarget<'_>>,
) -> Result<bald_pe_image_buf::ImageBuf> {
    let file_size =
        usize::try_from(layout.next_file_offset).map_err(|e| int_context(e, "PE file size exceeds usize"))?;
    // Spare zeroed room for the base-relocation table appended after
    // relocation, and `extra_room` for what follows it: growing a full
    // image reallocates and copies the whole image. Untouched spare pages
    // are never faulted in; a larger table still grows the image, correctly.
    let room = file_size + file_size / 32 + (64 << 10) + extra_room;
    let mut file = match target.and_then(|target| target(par, file_size, room)) {
        Some(file) => file,
        None => bald_pe_image_buf::ImageBuf::heap(zeroed(par, file_size, room)),
    };
    fill_code_padding(par, &mut file, prepared)?;
    write_list_sentinels(&mut file, prepared)?;
    write_debug_directory(&mut file, prepared)?;
    Ok(file)
}

/// `size` zero bytes with room for `room`.
///
/// The allocator zeroes memory that an earlier phase used and freed, the room
/// too, on one thread: 80-340 ms of a debug LLD. So a large image is zeroed
/// here, in parallel, and its room not at all.
fn zeroed(par: &bald_par::Par, size: usize, room: usize) -> Vec<u8> {
    const CHUNK: usize = 1 << 20;
    if size < 16 * CHUNK {
        let mut bytes = vec![0; room];
        bytes.truncate(size);
        return bytes;
    }
    let mut bytes = Vec::with_capacity(room);
    let fresh = &mut bytes.spare_capacity_mut()[..size];
    par.chunks_mut(fresh, CHUNK).for_each(|chunk| chunk.fill(std::mem::MaybeUninit::new(0)));
    // SAFETY: the chunks, each filled, cover the first `size` bytes.
    unsafe { bytes.set_len(size) };
    bytes
}

fn fill_code_padding(par: &bald_par::Par, file: &mut [u8], prepared: &Prepared<'_>) -> Result<()> {
    const PIECE: usize = 2 << 20;
    for &id in &prepared.order {
        let section = &prepared.outsecs[id.index()];
        // lld-link fills only x64 and x86 images' code padding: an ARM64EC image's stays zero.
        if !section.has_raw || section.chars & IMAGE_SCN_CNT_CODE == 0 || prepared.arm64ec {
            continue;
        }
        let width = usize::try_from(aligned_size(section.raw_size(), prepared.file_align)?)
            .map_err(|e| int_context(e, "PE code-section size exceeds usize"))?;
        let range = output_range(file.len(), section.file_off, width, "code section")?;
        if prepared.arm64 {
            for word in file[range].as_chunks_mut::<4>().0 {
                word.copy_from_slice(&0xd420_0020u32.to_le_bytes());
            }
        } else {
            par.chunks_mut(&mut file[range], PIECE).for_each(|piece| piece.fill(0xcc));
        }
    }
    Ok(())
}

fn write_list_sentinels(file: &mut [u8], prepared: &Prepared<'_>) -> Result<()> {
    for out in [prepared.ctor_list_out, prepared.dtor_list_out].into_iter().flatten() {
        let section =
            prepared.outsecs.get(out.index()).context("PE constructor list references a missing output section")?;
        // A pointer of all ones: 4 bytes in a 32-bit x86 image.
        let width = if prepared.i386 { 4 } else { 8 };
        let range = output_range(file.len(), section.file_off, width, "constructor-list sentinel")?;
        file[range].fill(0xff);
        let used = prepared
            .reserves
            .get(out.index())
            .filter(|reserve| reserve.1 != 0)
            .map_or(prepared.original_size(out), |reserve| reserve.0);
        let range =
            output_range(file.len(), section.file_off + used - width as u64, width, "constructor-list terminator")?;
        file[range].fill(0);
    }
    Ok(())
}

fn write_debug_directory(file: &mut [u8], prepared: &Prepared<'_>) -> Result<()> {
    let Some(debug) = &prepared.debug_plan else {
        return Ok(());
    };
    let section =
        prepared.outsecs.get(debug.out.index()).context("PE debug plan references a missing output section")?;
    let directory_offset =
        section.file_off.checked_add(debug.directory_off).context("PE debug-directory file offset overflows u64")?;
    // A code section merged over them was trap-filled: zero what the debug
    // data leaves zero (reserved fields, the path's NUL, a zeroed record).
    let end = (debug.cet_off).map_or(debug.record_off + u64::from(debug.record_size), |at| at + 4);
    let span = usize::try_from(end - debug.directory_off)?;
    let zeroed = output_range(file.len(), directory_offset, span, "debug directory")?;
    file[zeroed].fill(0);
    if let Some(cet) = debug.cet_off {
        let directory = directory_offset + if debug.record_size == 0 { 0 } else { 28 };
        let directory = output_range(file.len(), directory, 28, "extended DLL characteristics directory")?.start;
        let payload = output_range(file.len(), section.file_off + cet, 4, "extended DLL characteristics record")?.start;
        Le::put_at::<u32>(file, directory + 4, debug.timestamp);
        Le::put_at::<u32>(file, directory + 12, 20); // IMAGE_DEBUG_TYPE_EX_DLLCHARACTERISTICS
        Le::put_at::<u32>(file, directory + 16, 4);
        Le::put_at::<u32>(file, directory + 20, u32::try_from(section.rva + cet)?);
        Le::put_at::<u32>(file, directory + 24, u32::try_from(payload)?);
        Le::put_at::<u32>(file, payload, debug.ex_characteristics);
    }
    if debug.record_size == 0 {
        return Ok(());
    }
    let record_offset =
        section.file_off.checked_add(debug.record_off).context("PE CodeView-record file offset overflows u64")?;
    let directory_range = output_range(file.len(), directory_offset, 28, "debug directory")?;
    let directory = directory_range.start;
    let record_size =
        usize::try_from(debug.record_size).map_err(|e| int_context(e, "PE CodeView record exceeds usize"))?;
    let record_range = output_range(file.len(), record_offset, record_size, "CodeView record")?;
    let record = record_range.start;
    let required_record_size = 24usize
        .checked_add(bald_input_file_name::decode(&debug.pdb_path).len())
        .and_then(|size| size.checked_add(1))
        .context("PE CodeView record size overflows usize")?;
    if required_record_size > record_size {
        anyhow::bail!("PE CodeView record is {record_size} bytes, but its path requires {required_record_size}");
    }
    let record_rva = section.rva.checked_add(debug.record_off).context("PE CodeView-record RVA overflows u64")?;
    let record_rva = u32::try_from(record_rva).map_err(|e| int_context(e, "PE CodeView-record RVA exceeds u32"))?;
    let record_pointer = u32::try_from(record).map_err(|e| int_context(e, "PE CodeView file offset exceeds u32"))?;
    Le::put_at::<u32>(file, directory + 4, debug.timestamp);
    Le::put_at::<u32>(file, directory + 12, 2);
    Le::put_at::<u32>(file, directory + 16, debug.record_size);
    Le::put_at::<u32>(file, directory + 20, record_rva);
    Le::put_at::<u32>(file, directory + 24, record_pointer);
    if !debug.unsigned_record {
        file[record..record + 4].copy_from_slice(b"RSDS");
        file[record + 4..record + 20].copy_from_slice(&debug.guid);
        Le::put_at::<u32>(file, record + 20, 1);
    }
    let path = bald_input_file_name::decode(&debug.pdb_path);
    file[record + 24..record + 24 + path.len()].copy_from_slice(&path);
    Ok(())
}

/// Write the import thunks and tables. `i386_base`: a 32-bit x86 image's
/// base, whose thunks name their slot by address, each with the HIGHLOW
/// base relocation returned.
pub fn write_imports(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    addresses: &ImportAddresses,
    i386_base: Option<u64>,
) -> Result<Vec<(u64, u16)>> {
    let mut base_relocations = Vec::new();
    if let Some(text) = prepared.text_idx {
        for (index, name) in prepared.thunk_syms.iter().enumerate() {
            let offset = prepared
                .thunk_offset(index)
                .and_then(|offset| prepared.thunk_base.checked_add(offset))
                .context("PE import-thunk offset overflows u64")?;
            let text_section =
                prepared.outsecs.get(text.index()).context("PE import thunks reference a missing text section")?;
            let file_offset =
                text_section.file_off.checked_add(offset).context("PE import-thunk file offset overflows u64")?;
            let thunk_size = if prepared.arm64 { 12 } else { 6 };
            anyhow::ensure!(offset + thunk_size as u64 <= text_section.size, "import thunk is outside its section");
            let range = output_range(file.len(), file_offset, thunk_size, "import thunk")?;
            let thunk_rva = text_section.rva.checked_add(offset).context("PE import-thunk RVA overflows u64")?;
            let slot_rva =
                addresses.slots.get(name).with_context(|| format!("PE import thunk `{name}` has no IAT slot"))?;
            if let Some(image_base) = i386_base {
                // jmp dword [slot]: the slot's address, which the loader
                // moves with the image.
                let slot = u32::try_from(image_base + *slot_rva)
                    .map_err(|error| int_context(error, "a 32-bit import slot's address exceeds u32"))?;
                write_i386(&mut file[range], slot)?;
                base_relocations.push((thunk_rva + 2, bald_pe_write_plan::IMAGE_REL_BASED_HIGHLOW));
                continue;
            }
            write_import_thunk(&mut file[range], prepared.arm64, thunk_rva, *slot_rva)?;
        }
    }
    // An ARM64EC image's tables are `bald_pe_arm64ec`'s to write.
    if let Some(idata_section) = prepared.idata_section.filter(|_| !prepared.arm64ec) {
        let idata = idata_section.id().index();
        let at = usize::try_from(prepared.outsecs[idata].file_off)
            .map_err(|e| int_context(e, "PE import-table file offset exceeds usize"))?;
        if matches!(idata_section, IdataSection::Mixed(_)) {
            let size = usize::try_from(prepared.original_size(idata_section.id()))
                .map_err(|e| int_context(e, "PE import-table size exceeds usize"))?;
            let end = at.checked_add(size).context("PE import-table output range overflows usize")?;
            let output = file.get_mut(at..end).context("PE import-table output range exceeds the image")?;
            import::write_into(&prepared.idata_plan, addresses.idata_rva, output)?;
        } else {
            let bytes = import::write(&prepared.idata_plan, addresses.idata_rva)?;
            let end = at.checked_add(bytes.len()).context("PE import-table output range overflows usize")?;
            let output = file.get_mut(at..end).context("PE import-table output range exceeds the image")?;
            output.copy_from_slice(&bytes);
        }
    }
    Ok(base_relocations)
}

/// The image edits that follow the headers: `/DEPENDENTLOADFLAG`, then the
/// `/Brepro` timestamps and the `/RELEASE` checksum, which cover the rest.
pub fn finish(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    opts: &bald_pe_write_plan::PeOptions,
    prepared: &Prepared<'_>,
    symbols: &bald_pe_image_layout::symbols::Symbols<'_>,
    warnings: &mut Vec<bald_pe_warning::Warning>,
) {
    let load_config = bald_pe_security::config_definition(objects, prepared.i386, symbols);
    if opts.guard_cf && load_config.is_none() {
        warnings.push(bald_pe_warning::LoadConfig::MissingGuardConfig.into());
    }
    warnings.extend(bald_pe_security::config_warning(file, (objects, symbols), opts, prepared, load_config));
    if let Some(flags) = opts.dependent_load_flags {
        let load_config = load_config.map(|def| {
            let section = &prepared.outsecs[def.out.index()];
            (section.file_off + def.rva - section.rva) as usize
        });
        warnings.extend(bald_pe_write_headers::write_dependent_load_flags(file, load_config, flags, prepared.i386));
    }
    if opts.repro {
        let entries: Vec<usize> = prepared.debug_plan.as_ref().map_or_else(Vec::new, |debug| {
            let start = prepared.outsecs[debug.out.index()].file_off + debug.directory_off;
            (0..debug.directory_size / 28).map(|entry| (start + u64::from(entry) * 28) as usize).collect()
        });
        // The last entry, otherwise empty, is IMAGE_DEBUG_TYPE_REPRO: it says
        // the timestamps are a hash, as lld-link and link.exe write it.
        if let Some(&last) = entries.last() {
            Le::put_at::<u32>(file, last + 12, 16);
        }
        bald_pe_write_headers::write_reproducible_timestamp(file, &entries);
    }
    if opts.checksum {
        bald_pe_write_headers::write_checksum(par, file);
    }
}
