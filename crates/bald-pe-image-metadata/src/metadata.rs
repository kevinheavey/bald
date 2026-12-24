use anyhow::{Context, Result, bail, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_index::SectionFamilies;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE};
use bald_error::implementation::integer_context as int_context;
use bald_pe_export as export;
use bald_pe_resolve_target::resolve_name;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::ExportSymbol;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};

/// Write the export table. A target resolves as an undefined reference to
/// it would: to a definition, the image base (RVA 0), or an import's thunk
/// or `__imp_` slot, as lld-link exports them. An absolute target exports
/// its value less `image_base`, which must fit an unsigned RVA on PE32+.
/// PE32 keeps native address wrapping; forced unresolved exports are inspection output.
/// The other target of a duplicate export lld-link ignored must resolve too.
pub fn write_exports(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    (symbols, imports): (&Symbols<'_>, &ImportAddresses),
    image_base: u64,
    export_timestamp: Option<u32>,
    // A relink's reuse, and an ARM64EC image's export thunks' RVAs.
    (reuse, thunks): (Option<&bald_relink_reuse::Session>, &FxHashMap<bstr::BString, u64>),
    error_limit: (usize, bool),
) -> Result<[u64; 2]> {
    let (Some(section_index), Some(plan)) = (prepared.edata_idx, &prepared.edata_plan) else {
        return Ok(input_edata(prepared));
    };
    let context = symbols.name_context(prepared, imports);
    let mut rvas = FxHashMap::default();
    let mut missing = Vec::new();
    for request in &prepared.export_requests {
        if request.is_forwarder() {
            continue;
        }
        let which = if *request.target_name() == request.name {
            format!("exported symbol `{}`", request.name)
        } else {
            format!("exported symbol `{}` targets symbol `{}`, which", request.name, request.target_name())
        };
        match resolve_name(request.target_name().as_slice(), &context, || None) {
            Ok(target) if target.absolute() => {
                let rva = if prepared.i386 || target.unresolved() {
                    target.rva.wrapping_sub(image_base) & u64::from(u32::MAX)
                } else {
                    target.rva.checked_sub(image_base).and_then(|rva| u32::try_from(rva).ok()).map(u64::from)
                        .with_context(|| format!(
                            "{which}: absolute address {:#x} cannot be represented as a 32-bit RVA relative to image base {image_base:#x}",
                            target.rva,
                        ))?
                };
                rvas.insert(request.target_name().clone(), rva);
            }
            Ok(target) => {
                rvas.insert(request.target_name().clone(), target.rva);
            }
            Err(_) => missing.push(format!("{which} is undefined")),
        }
    }
    // An ARM64EC image's exported functions' entries are export thunks.
    rvas.extend(thunks.iter().map(|(key, &rva)| (key.clone(), rva)));
    for (name, target) in &prepared.dropped_exports {
        if resolve_name(target.as_slice(), &context, || None).is_err() {
            missing.push(format!(
                "exported symbol `{name}` targets symbol `{target}` in an ignored duplicate \
                 export, which is undefined"
            ));
        }
    }
    if !missing.is_empty() {
        return Err(bald_pe_locations::failure(missing, error_limit));
    }
    let section = &prepared.outsecs[section_index.index()];
    let bytes = if let Some(session) = reuse {
        let mut key = bald_relink_reuse::Key::default();
        key.bytes(b"pe-exports");
        key.bytes(format!("{plan:?}").as_bytes());
        key.word(section.rva + prepared.edata_offset);
        let mut ordered: Vec<_> = rvas.iter().collect();
        ordered.sort_by_key(|(name, _)| *name);
        for (name, rva) in ordered {
            key.bytes(name.as_slice());
            key.word(*rva);
        }
        session.generate_export_metadata(key.finish(), || {
            export::write(plan, section.rva + prepared.edata_offset, &rvas)
        })?
    } else {
        std::sync::Arc::from(export::write(plan, section.rva + prepared.edata_offset, &rvas)?)
    };
    let at = usize::try_from(section.file_off + prepared.edata_offset)
        .map_err(|e| int_context(e, "PE export file offset exceeds usize"))?;
    let end = at.checked_add(bytes.len()).context("PE export output range overflows usize")?;
    file.get_mut(at..end).context("PE export output range exceeds the image")?.copy_from_slice(&bytes);
    if let Some(timestamp) = export_timestamp {
        Le::put_at::<u32>(file, at + 4, timestamp);
    }
    Ok([section.rva + prepared.edata_offset, plan.size])
}

/// An input `.edata` section, when no table was synthesized, is the
/// export directory, as lld-link and GNU ld advertise it.
fn input_edata(prepared: &Prepared<'_>) -> [u64; 2] {
    let Some(&index) = prepared.out_index.get(b".edata".as_slice()) else {
        return [0, 0];
    };
    let section = &prepared.outsecs[index.index()];
    let size = prepared.original_size(index);
    if section.name != b".edata" || section.rva == 0 || size == 0 {
        return [0, 0];
    }
    [section.rva, size]
}

pub fn exception_directory(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<[u64; 2]> {
    let record_size = if prepared.arm64 { 8usize } else { 12usize };
    let Some(&index) = prepared.out_index.get(b".pdata".as_slice()) else {
        return Ok([0, 0]);
    };
    let section = &prepared.outsecs[index.index()];
    // An incremental link's reserve after the records is not part of the table.
    let size = prepared
        .reserves
        .get(index.index())
        .filter(|reserve| reserve.1 != 0)
        .map_or(prepared.original_size(index), |reserve| reserve.0);
    let section_size = usize::try_from(size).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
    if prepared.i386 {
        // x86 has no x64 RUNTIME_FUNCTION format. Preserve the input table
        // and advertise its range as LLD does, without sorting x64 records.
        return Ok(if section.rva == 0 || size == 0 { [0, 0] } else { [section.rva, size] });
    }
    if !section_size.is_multiple_of(record_size) {
        let sizes = (size, record_size as u64);
        return Err(bald_pe_image_layout::pdata::partial_records(objects, prepared, index, sizes, |_, _| true));
    }
    if section.rva == 0 || section_size < record_size {
        return Ok([0, 0]);
    }
    let count = section_size / record_size;
    let base = usize::try_from(section.file_off).map_err(|e| int_context(e, "PE .pdata file offset exceeds usize"))?;
    let end = count.checked_mul(record_size).and_then(|size| base.checked_add(size));
    if end.is_none_or(|end| end > file.len()) {
        bail!(
            ".pdata claims {count} records of {record_size} bytes at {base:#x}, past the {:#x}-byte image",
            file.len()
        );
    }
    let records = &mut file[base..end.unwrap()];
    let key = reuse.map(|_| {
        let mut key = bald_relink_reuse::Key::default();
        key.bytes(b"pe-exception-order");
        key.word(record_size as u64);
        key.bytes(records);
        key.finish()
    });
    if !reuse.zip(key).is_some_and(|(session, key)| session.reuse::<false>(key, records)) {
        if prepared.arm64 {
            sort_exception_records::<8>(par, records);
        } else {
            sort_exception_records::<12>(par, records);
        }
        if let Some((session, key)) = reuse.zip(key) {
            session.record(key, records);
        }
    }
    // GNU strip and objcopy take the whole section for the table: repeat the
    // last record over the reserve, so that it stays sorted.
    if prepared.gnu_ld
        && let Some(&(start, len)) = prepared.reserves.get(index.index()).filter(|reserve| reserve.1 != 0)
    {
        let at = base + usize::try_from(start).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
        let len = usize::try_from(len).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
        let (table, reserve) = file.split_at_mut(at);
        let last = &table[at - record_size..];
        let len = len.min(reserve.len());
        reserve[..len].chunks_exact_mut(record_size).for_each(|record| record.copy_from_slice(last));
    }
    Ok([section.rva, size])
}

fn sort_exception_records<const N: usize>(par: &bald_par::Par, bytes: &mut [u8]) {
    let (records, remainder) = bytes.as_chunks_mut::<N>();
    debug_assert!(remainder.is_empty());
    par.sort_by_key(records, |record| Le::get_at::<u32>(record, 0));
}

pub fn import_directories(prepared: &Prepared<'_>, addresses: &ImportAddresses) -> [u64; 4] {
    if let Some(import) = prepared.traditional_import {
        let section = &prepared.outsecs[import.out.index()];
        let rva = section.rva;
        return [
            rva + import.dir_off,
            if prepared.gnu_ld { section.size - import.dir_off } else { import.dir_size },
            rva + import.iat_off,
            import.iat_size,
        ];
    }
    if prepared.idata_section.is_some() {
        return [
            addresses.idata_rva + prepared.idata_plan.dir_off,
            if prepared.gnu_ld { prepared.idata_plan.size } else { prepared.idata_plan.dir_size },
            addresses.idata_rva + prepared.idata_plan.iat_off,
            prepared.idata_plan.iat_size,
        ];
    }
    [0; 4]
}

pub fn type_sources<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    omit_lto_summaries: bool,
) -> Result<Vec<bald_pdb_model::TypeSource<'a>>> {
    par.iter(objects)
        .filter(|object| !(omit_lto_summaries && object.lto_summary.is_some()))
        .map(|object| Ok(bald_pdb_model::TypeSource { name: &object.name, types: object.codeview_types()? }))
        .collect()
}

pub fn exported_symbols(prepared: &Prepared<'_>, symbols: &Symbols<'_>, gnu: bool) -> Vec<ExportSymbol> {
    prepared
        .export_requests
        .iter()
        .map(|request| {
            // Deliberately unlike lld-link and GNU ld, which import such an
            // export as code: a client naming it without dllimport would
            // read its thunk's bytes. As DATA, MinGW auto-imports it and an
            // MSVC-style link reports it undefined.
            let inferred_data = !gnu
                && !request.is_forwarder()
                && symbols.definitions.get(request.target_name().as_slice()).is_some_and(|definition| {
                    // Code is executable or flagged code; a function in
                    // an executable section lacking CNT_CODE still needs
                    // its thunk.
                    prepared.outsecs[definition.out.index()].chars & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) == 0
                });
            ExportSymbol {
                name: request.name.clone(),
                target: Some(request.export_target()),
                ordinal: request.ordinal,
                explicit_ordinal: request.explicit_ordinal,
                is_data: request.data || inferred_data,
                noname: request.noname,
                private: request.private,
                is_constant: request.constant,
                renames: request.renames.clone(),
            }
        })
        .collect()
}

#[derive(Clone, Copy)]
enum TlsDirectory {
    Pe32,
    Pe32Plus,
}
impl TlsDirectory {
    fn symbol(self) -> &'static [u8] {
        match self {
            Self::Pe32 => b"__tls_used",
            Self::Pe32Plus => b"_tls_used",
        }
    }
    fn size(self) -> u64 {
        match self {
            Self::Pe32 => 24,
            Self::Pe32Plus => 40,
        }
    }
}

type TlsMetadata = ([u64; 2], Vec<(u32, u16)>);

pub fn tls(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    i386: bool,
    record: bool,
) -> Result<TlsMetadata> {
    let format = if i386 { TlsDirectory::Pe32 } else { TlsDirectory::Pe32Plus };
    let Some(definition) = symbols.definitions.get(format.symbol()) else {
        return Ok(([0, 0], Vec::new()));
    };
    let directory = tls_directory(objects, prepared, definition, format)?;
    let alignments = if prepared.gnu_ld {
        Vec::new()
    } else {
        set_tls_alignment(par, file, objects, prepared, definition, format, record)
    };
    Ok((directory, alignments))
}

/// A TLS directory must fit initialized storage before its fields are patched
/// or its fixed-size data-directory entry is advertised to the loader.
fn tls_directory(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    definition: &bald_pe_write_plan::Def,
    format: TlsDirectory,
) -> Result<[u64; 2]> {
    let size = format.size();
    let section = &prepared.outsecs[definition.out.index()];
    ensure!(
        section.has_raw
            && definition
                .rva
                .checked_sub(section.rva)
                .and_then(|offset| offset.checked_add(size))
                .is_some_and(|end| end <= section.raw_size()),
        "TLS directory extends past its initialized output section"
    );
    if let Some((object, symbol)) = definition.source() {
        let object = &objects[object];
        let symbol = &object.symbols[symbol];
        let section = &object.sections[symbol.section_number as usize - 1];
        ensure!(
            section.pointer_to_raw_data != 0
                && section.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                && u64::from(symbol.value) + size <= u64::from(section.size_of_raw_data),
            "TLS directory extends past its containing input section"
        );
    }
    Ok([definition.rva, size])
}

/// The TLS directory's Characteristics carry the largest input TLS alignment.
fn set_tls_alignment(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    directory: &bald_pe_write_plan::Def,
    format: TlsDirectory,
    record: bool,
) -> Vec<(u32, u16)> {
    let mut providers = Vec::new();
    let Some(_) = prepared.out_index.get(b".tls".as_slice()) else {
        return providers;
    };
    let alignments: Vec<_> = par
        .iter(&prepared.placements)
        .zip(objects)
        .map(|(placements, object)| {
            if !object.has_sections(SectionFamilies::TLS) {
                return 0;
            }
            placements
                .iter()
                .zip(&object.sections)
                .enumerate()
                .filter(|(index, (placement, _))| {
                    let name = object.section_name_at(*index);
                    !placement.dropped() && !placement.folded && bald_coff_types::section_family::is_tls(name)
                })
                .map(|(_, (_, header))| bald_coff_types::align_of_characteristics(header.characteristics))
                .max()
                .unwrap_or(0)
                .min(8192)
        })
        .collect();
    if record {
        let nonzero = alignments.iter().enumerate().filter(|&(_, &alignment)| alignment != 0);
        providers.extend(nonzero.map(|(oi, &alignment)| (oi as u32, alignment as u16)));
    }
    let align = alignments.into_iter().max().unwrap_or(0).min(8192);
    let section = &prepared.outsecs[directory.out.index()];
    // `tls_directory` has already bounded the directory by the section's
    // initialized bytes; never patch beyond them into a neighbour.
    let Some(at) = (directory.rva + (format.size() - 4))
        .checked_sub(section.rva)
        .filter(|&offset| offset + 4 <= section.raw_size())
        .and_then(|offset| usize::try_from(section.file_off + offset).ok())
    else {
        return providers;
    };
    let Some(field) = file.get_mut(at..at + 4) else {
        return providers;
    };
    let bits = if align == 0 { 0 } else { (align.trailing_zeros() + 1) << 20 };
    let value = u32::from_le_bytes(field.try_into().unwrap());
    let value = (value & !bald_coff_types::IMAGE_SCN_ALIGN_MASK) | bits;
    field.copy_from_slice(&value.to_le_bytes());
    providers
}

pub fn write_delay_imports(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    addresses: &ImportAddresses,
    image_base: u64,
) -> Result<Vec<(u64, u16)>> {
    let Some(layout) = prepared.delay_layout else {
        return Ok(Vec::new());
    };
    // The helper is stdcall on x86: `___delayLoadHelper2@8`.
    let helper_name: &[u8] = if prepared.i386 { b"___delayLoadHelper2@8" } else { b"__delayLoadHelper2" };
    let context = symbols.name_context(prepared, addresses);
    // An ARM64EC helper may be defined only in its ARM64EC spelling, which
    // the plain name aliases as it does for the entry point.
    let mut helper = bald_pe_resolve_target::resolve_name(helper_name, &context, || None);
    if helper.is_err()
        && let Some(ec) = bald_pe_arm64ec_names::mangled(helper_name).filter(|_| prepared.arm64ec)
        && let Ok(found) = bald_pe_resolve_target::resolve_name(&ec, &context, || None)
    {
        helper = Ok(found);
    }
    let helper =
        helper.with_context(|| format!("undefined delay import helper {}", String::from_utf8_lossy(helper_name)))?;
    let helper_rva = if helper.absolute() { helper.rva.wrapping_sub(image_base) } else { helper.rva };
    let rva = |id: bald_pe_write_types::OutputSectionId, offset| prepared.outsecs[id.index()].rva + offset;
    let output = bald_pe_delay_import::write(
        &prepared.delay_plan,
        (rva(layout.data, 0), rva(layout.writable, layout.writable_off)),
        rva(layout.text, layout.text_off),
        rva(layout.xdata, layout.xdata_off),
        image_base,
        helper_rva,
    )?;
    for (id, offset, bytes) in [
        (layout.data, 0, &output.data),
        (layout.writable, layout.writable_off, &output.writable),
        (layout.text, layout.text_off, &output.text),
        (layout.pdata, layout.pdata_off, &output.pdata),
        (layout.xdata, layout.xdata_off, &output.xdata),
    ] {
        let range = bald_pe_write_plan::output_range(
            file.len(),
            prepared.outsecs[id.index()].file_off + offset,
            bytes.len(),
            "delayed imports",
        )?;
        file[range].copy_from_slice(bytes);
    }
    Ok(output.base_relocations)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_exception_sort_preserves_equal_rva_order_and_payloads() {
        fn check<const N: usize>() {
            let mut records: Vec<[u8; N]> = (0..32768u32)
                .map(|i| {
                    let mut record = [0xa5; N];
                    Le::put_at::<u32>(&mut record, 0, i.wrapping_mul(7919) % 8192);
                    Le::put_at::<u32>(&mut record, 4, i);
                    record
                })
                .collect();
            let mut expected = records.clone();
            expected.sort_by_key(|record| Le::get_at::<u32>(record, 0));
            let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
            bald_test_support_par::install(&pool, |par| sort_exception_records::<N>(par, records.as_flattened_mut()));
            assert_eq!(records, expected);
        }
        check::<8>();
        check::<12>();
    }
}
