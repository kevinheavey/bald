#![forbid(unsafe_code)]
//! Exports in a patch of an lld-link DLL. When the objects a patch lays out
//! change their `/EXPORT` directives, the patch writes the whole export
//! table a full link would, from every object's recorded directives, into
//! `.rdata`'s reserve, and points the export directory at it. From then on
//! each patch rewrites the table's address cells itself, in place of the
//! full link's `Export` roots, which name the cells of the table it wrote.

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_EXTERNAL};
use bald_pe_export_request::{AssignedExport, ExportRequest, parse_export};
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::{ObjectOrigin, Resolved};
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_incr_tables::headers::Headers;
use bald_pe_write_types::ExportSymbol;
use bald_relink_reason::Decline;
use bstr::BString;
use rustc_hash::FxHashMap;

const DIRECTORY_EXPORT: usize = 0;

/// Compare the export directives of the objects the patch lays out with
/// the recorded ones, and record those that changed. A change links in full
/// unless the image's exports are all objects' directives
/// (`Exports::patchable`) and the object is no archive member, whose
/// exports decide whether a full link pulls it in.
pub fn note(state: &mut State, objects: &[(usize, CoffObject<'_>)]) -> Result<(), Decline> {
    for (index, object) in objects {
        if let Some(name) = changed_kind(state, object) {
            let name = String::from_utf8_lossy(name);
            return Err(format!("{} moves the export `{name}` between code and data", object.name).into());
        }
        let automatic = state.exports.as_deref().is_some_and(|exports| exports.automatic);
        let values: Vec<Vec<u8>> =
            bald_pe_incr_export_state::export_values(object, automatic).map(<[u8]>::to_vec).collect();
        let member = state.objects.get(*index).is_none_or(|o| o.origin == ObjectOrigin::ArchiveMember);
        let Some(exports) = state.exports.as_deref_mut() else {
            if values.is_empty() {
                continue;
            }
            return Err(format!("{} has export directives the image does not record", object.name).into());
        };
        let oi = u32::try_from(*index).map_err(|_| "too many objects")?;
        if exports.of(oi) == values.as_slice() {
            continue;
        }
        if !exports.patchable {
            return Err(format!("{}'s exports changed", object.name).into());
        }
        if member {
            return Err(format!("{}, an archive member, changed its exports", object.name).into());
        }
        exports.update(oi, values);
        exports.changed = true;
    }
    Ok(())
}

/// An exported name `object` moves between code and data: the import library
/// and definition file say which it is, and a patch does not write them.
fn changed_kind<'a>(state: &State, object: &'a CoffObject<'_>) -> Option<&'a [u8]> {
    const CODE: u32 = IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE;
    let roots = state.roots.as_ref()?;
    let cells = state.exports.as_deref().and_then(|exports| exports.cells.as_deref()).unwrap_or_default();
    let names = &state.new_names;
    // GNU ld marks what it exports by itself, and by the symbol's type.
    if names.gnu() && !names.exports_all {
        return None;
    }
    object.symbols.iter().find_map(|symbol| {
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
            return None;
        }
        let name = object.symbol_name(&symbol);
        let key = name_key(name);
        let Some(Resolved::Defined { out, .. }) = state.resolve_key(key) else { return None };
        let (before, now) = if names.gnu() {
            (!names.is_gnu_data(key), bald_coff_types::is_function_type(symbol.sym_type))
        } else {
            let section = object.sections.get(symbol.section_number as usize - 1)?;
            (state.outputs.get(out as usize)?.chars & CODE != 0, section.characteristics & CODE != 0)
        };
        (before != now && (roots.address_cell(key) || cells.iter().any(|cell| cell.0 == key))).then_some(name)
    })
}

pub struct Rebuilt {
    /// The section headers, if giving `.rdata`'s reserve file backing
    /// changed them.
    pub headers: Option<Headers>,
    /// The exports, for the import library.
    pub exports: Vec<ExportSymbol>,
    pub machine: u16,
    /// The name the import library gives the DLL.
    pub dll_name: Vec<u8>,
    pub mingw: bool,
}

/// Write the export table again if the patch changed an object's exports,
/// else rewrite the address cells of a table an earlier patch wrote.
/// Run once every name the patch binds resolves as it will.
pub fn rewrite(
    par: &bald_par::Par,
    state: &mut State,
    headers: &Headers,
    image: &mut Image<'_>,
) -> Result<Option<Rebuilt>, Decline> {
    let Some(exports) = state.exports.as_deref() else {
        return Ok(None);
    };
    if !exports.changed {
        for &(key, cell) in exports.cells.iter().flatten() {
            let rva = target_rva(state, key, None)?;
            write_cell(state, image, cell, rva)?;
        }
        return Ok(None);
    }
    let mut requests: Vec<ExportRequest> = Vec::new();
    for (oi, values) in &exports.objects {
        let name = &state.objects[*oi as usize].name;
        for value in values {
            let request = parse_export(value, name).map_err(|error| format!("{name}: {error}"))?;
            if request.import_name().is_some() {
                return Err(format!("{name}: an /EXPORT names an import").into());
            }
            requests.push(request);
        }
    }
    let options = bald_pe_write_exports::ExportOptions {
        requests: &[],
        all_symbols: false,
        filter: bald_pe_auto_export::filter::AutoExportFilter { lld: true, ..Default::default() },
        dll_name: &exports.dll_name,
        stdcall: bald_pe_write_types::StdcallExports {
            kill_at: false,
            add_alias: false,
            fixup: false,
            fixup_warnings: false,
            msvc: true,
            mingw: exports.mingw,
            warn_duplicates: false,
        },
    };
    let plan = bald_pe_write_exports::plan(par, (&[], &[]), &FxHashMap::default(), options, false, requests, false)
        .map_err(|error| format!("the new exports: {error}"))?;
    if !plan.warnings.is_empty() {
        return Err("a full link warns of the new exports".into());
    }
    for (name, target) in &plan.dropped {
        if state.resolve(target).is_none() {
            return Err(format!("exported symbol `{name}` targets `{target}`, which is undefined").into());
        }
    }
    let mut rvas: FxHashMap<BString, u64> = FxHashMap::default();
    let mut symbols = Vec::with_capacity(plan.requests.len());
    for request in &plan.requests {
        let mut data = false;
        if !request.is_forwarder() {
            let key = name_key(request.target_name());
            rvas.insert(request.target_name().clone(), target_rva(state, key, Some(&mut data))?);
        }
        symbols.push(symbol(request, data));
    }
    let mut updated = None;
    let mut cells = Vec::new();
    let (rva, size) = match &plan.edata {
        None => (0, 0),
        Some(edata) => {
            let (rva, file, headers) = take(state, headers, image, edata.size)?;
            updated = headers;
            let bytes =
                bald_pe_export::write(edata, rva, &rvas).map_err(|error| format!("the new exports: {error}"))?;
            image.write(file, &bytes)?;
            for request in plan.requests.iter().filter(|request| !request.is_forwarder()) {
                let at = edata.cell_offset(request.ordinal).ok_or("an export has no address cell")?;
                let cell = u32::try_from(rva + at).map_err(|_| "an export cell is past 4 GiB")?;
                cells.push((name_key(request.target_name()), cell));
            }
            (u32::try_from(rva).map_err(|_| "the export table is past 4 GiB")?, edata.size as u32)
        }
    };
    let at = headers.directory_at(DIRECTORY_EXPORT);
    // Nothing uses the old table's place again: leave no removed name there.
    if let (Some(old), Some(len)) = (image.read_u32(at), image.read_u32(at + 4))
        && let Some(file) = state.file_offset(u64::from(old), u64::from(len))
    {
        image.fill(file, len as usize, 0)?;
    }
    image.write(at, &rva.to_le_bytes())?;
    image.write(at + 4, &size.to_le_bytes())?;
    let machine = state.machine;
    let exports = state.exports.as_deref_mut().ok_or("the image records no exports")?;
    exports.cells = Some(cells);
    let (dll_name, mingw) = (exports.dll_name.clone(), exports.mingw);
    Ok(Some(Rebuilt { headers: updated, exports: symbols, machine, dll_name, mingw }))
}

/// What a full link puts in a cell: the target's RVA. `data` learns
/// whether the target is a definition outside code, which the import
/// library marks DATA (`exported_symbols`).
fn target_rva(state: &State, key: u128, data: Option<&mut bool>) -> Result<u64, Decline> {
    match state.resolve_key(key) {
        Some(Resolved::Defined { rva, out }) => {
            if let Some(data) = data {
                let chars = state.outputs.get(out as usize).ok_or("an export's output is unknown")?.chars;
                *data = chars & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) == 0;
            }
            Ok(rva)
        }
        Some(Resolved::Address(rva)) => Ok(rva),
        Some(Resolved::Absolute(_)) => Err("an export targets an absolute symbol".into()),
        Some(Resolved::Gone) | None => Err("an export's target is undefined".into()),
    }
}

fn write_cell(state: &State, image: &mut Image<'_>, cell: u32, rva: u64) -> Result<(), Decline> {
    let at = state.file_offset(u64::from(cell), 4).ok_or("an export cell is outside the image")?;
    let rva = u32::try_from(rva).map_err(|_| "an export's RVA is past 4 GiB")?;
    Ok(image.write(at, &rva.to_le_bytes())?)
}

fn symbol(request: &AssignedExport, inferred_data: bool) -> ExportSymbol {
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
}

/// Room for the table in `.rdata`'s reserve: (RVA, file offset, updated
/// headers).
fn take(
    state: &mut State,
    headers: &Headers,
    image: &mut Image<'_>,
    len: u64,
) -> Result<(u64, usize, Option<Headers>), Decline> {
    let out = (state.outputs.iter())
        .position(|o| o.name == b".rdata" && o.reserve.1 != 0)
        .ok_or("the image has no .rdata reserve for new exports")?;
    let o = &state.outputs[out];
    let at = o.cursor.next_multiple_of(8);
    if at.checked_add(len).is_none_or(|end| end > o.reserve.1) {
        let detail = "the reserve of .rdata is full";
        return Err(Decline {
            cause: bald_relink_reason::Cause::ReserveFull(b".rdata".to_vec()),
            ..Decline::proof(detail)
        });
    }
    let (number, _) = headers.section_at(o.rva).ok_or(".rdata has no section header")?;
    let o = &mut state.outputs[out];
    let reserve = o.reserve.1;
    let headers = bald_pe_incr_sections::backing::ensure(o, headers, number, reserve, true, image)
        .map_err(|error| error.to_string())?;
    o.cursor = at + len;
    let file = usize::try_from(o.file_off + at).map_err(|_| "the export table is past the file")?;
    Ok((o.rva + at, file, headers))
}
