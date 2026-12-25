use bald_binary_read::endian::{ByteOrder, Le};
mod gc;

use anyhow::{Context, Result, bail};
use bald_binary_read::{read_u16_le, read_u32_le};
use bald_coff::CoffObject;
#[cfg(test)]
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
use bald_coff_types::{
    CodeViewTypeSections, IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_REMOVE, IMAGE_SYM_CLASS_EXTERNAL, section_family,
};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::{C13Patch, Module, PublicSymbol};
use bald_pdb_source_names::{Interner, SourceId};
use bald_pe_comdat::{Comdat, comdat_info};
use bald_pe_debug_relocations::{Context as DebugRelocationContext, relocate as relocate_debug_section};
use bald_pe_names::names::NameMap;
use bald_pe_placements::Placements;
use bald_pe_write_plan::{Def, NO_RVA, OutSec};
use rayon::prelude::*;
use std::ops::Range;

fn checked_range(start: usize, width: usize, what: &str) -> Result<Range<usize>> {
    bald_arithmetic::checked_range(start, width).with_context(|| format!("{what} range overflows usize"))
}

pub struct ModuleMetadata<'a, 'data> {
    pub record_patches: bool,
    pub patch_inputs: Option<&'a rustc_hash::FxHashSet<String>>,
    pub comdats: Option<&'a [Vec<Option<Comdat<'data>>>]>,
    /// Selected input symbol indices in each object's original symbol order.
    /// Invalidate these if an input definition is subsequently replaced.
    pub public_sources: Option<&'a [Vec<usize>]>,
    /// GNU ld's `--pdb` rule for public functions: any definition in a code
    /// section. Otherwise lld-link's: the COFF function type alone.
    pub code_publics: bool,
    pub relocation_target: &'a bald_pe_debug_relocations::Fallback<'a>,
    pub image_base: u64,
    /// Given each object's module as it is collected, by the same worker.
    pub collected: Option<&'a Collected<'a, 'data>>,
    /// Where modules' source files are interned, if not named in each.
    pub source_names: Option<&'a Interner<'data, 'a>>,
}

pub type Collected<'a, 'data> = dyn Fn(&bald_par::Par, usize, &mut Module<'data>) + Sync + 'a;

pub fn collect_pdb_modules_with_metadata<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    placements: &[Placements],
    defs: &NameMap<'_, Def>,
    local_rva: &bald_pe_local_rvas::LocalRvas,
    outsecs: &[OutSec],
    metadata: ModuleMetadata<'_, 'a>,
) -> Result<Vec<Module<'a>>> {
    Ok(collect_pdb_modules_and_scopes(par, objects, placements, defs, local_rva, outsecs, metadata)?.0)
}

pub fn collect_pdb_modules_and_scopes<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    placements: &[Placements],
    defs: &NameMap<'_, Def>,
    local_rva: &bald_pe_local_rvas::LocalRvas,
    outsecs: &[OutSec],
    metadata: ModuleMetadata<'_, 'a>,
) -> Result<(Vec<Module<'a>>, bald_pe_msvc_ltcg::Sources<'a>)> {
    let ltcg = bald_pe_msvc_ltcg::Sources::new(objects);
    let section_starts = bald_pe_debug_relocations::section_starts(outsecs);
    let relocation_context = DebugRelocationContext {
        placements,
        definitions: defs,
        local_rvas: local_rva,
        output_sections: outsecs,
        section_starts: &section_starts,
        fallback: metadata.relocation_target,
        image_base: metadata.image_base,
    };
    // Modules are taken in order, so that their streams get their places in
    // the PDB soon after they are built; errors are the first by order.
    let modules = bald_par_in_order::in_order(par, objects.len(), |par, object_index| -> Result<Module<'a>> {
        let object = &objects[object_index];
        let source = ltcg.source(object)?;
        let owner = source.as_ref().map_or(object_index, |(i, _)| *i);
        let mut module = collect_pdb_module(
            par,
            (&objects[owner], owner, source.as_ref().map(|(_, map)| map.as_slice())),
            object,
            object_index,
            &relocation_context,
            metadata.record_patches && metadata.patch_inputs.is_none_or(|inputs| inputs.contains(&object.name)),
            metadata.comdats.map(|rows| rows[owner].as_slice()),
            metadata.public_sources.map(|rows| rows[object_index].as_slice()),
            metadata.code_publics,
            metadata.source_names,
        )?;
        if let Some(collected) = metadata.collected {
            collected(par, object_index, &mut module);
        }
        Ok(module)
    });
    Ok((modules.into_iter().collect::<Result<_>>()?, ltcg))
}

#[expect(clippy::too_many_arguments, reason = "Phase A: `par` joins the module's inputs")]
fn collect_pdb_module<'a>(
    par: &bald_par::Par,
    (origin, origin_index, sections): (&'a CoffObject<'a>, usize, Option<&[usize]>),
    object: &'a CoffObject<'a>,
    object_index: usize,
    context: &DebugRelocationContext<'_, '_>,
    record_patches: bool,
    comdats: Option<&[Option<Comdat<'a>>]>,
    public_sources: Option<&[usize]>,
    code_publics: bool,
    source_names: Option<&Interner<'a, '_>>,
) -> Result<Module<'a>> {
    let (object_rvas, object_placements) = context.object(object, object_index, "PDB")?;
    let public_capacity = public_sources.map_or_else(|| object.defined_external_count(), <[_]>::len);
    let mut symbols = Vec::with_capacity(public_capacity);
    let count = public_sources.map_or(object.symbols.len(), <[_]>::len);
    for position in 0..count {
        let symbol_index = public_sources.map_or(position, |indices| indices[position]);
        let symbol = &object.symbols[symbol_index];
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
            continue;
        }
        let rva = object_rvas
            .get(symbol_index)
            .with_context(|| format!("{}: PDB symbol state is missing symbol {symbol_index}", object.name))?;
        if rva == NO_RVA {
            continue;
        }
        let name = object.symbol_name(symbol);
        if public_sources.is_none()
            && context.definitions.get(name).is_none_or(|def| !def.is_source(object_index, symbol_index))
        {
            continue;
        }
        let input_section = symbol.section_number as usize - 1;
        let out = object_placements
            .get(input_section)
            .with_context(|| {
                format!("{}: PDB symbol names missing input section {}", object.name, symbol.section_number)
            })?
            .out;
        let output = context.output_sections.get(out.index()).with_context(|| {
            format!("{}: PDB symbol references missing output section {}", object.name, out.index())
        })?;
        let Some(section) = output.number else { continue };
        let section = section.get();
        let offset = rva
            .checked_sub(context.section_start(output))
            .and_then(|value| u32::try_from(value).ok())
            .with_context(|| {
                format!("{}: symbol `{}` has an invalid PDB section offset", object.name, String::from_utf8_lossy(name))
            })?;
        symbols.push(PublicSymbol {
            name,
            section,
            offset,
            // lld-link's isFunctionDefinition(): the function type alone,
            // not the section (a MinGW import thunk has none). GNU ld's
            // `--pdb` takes the section instead.
            function: if code_publics {
                output.chars & IMAGE_SCN_CNT_CODE != 0
            } else {
                bald_coff_types::is_function_type(symbol.sym_type)
            },
        });
    }

    let mut module = Module { name: object.name.clone(), symbols, ..Module::default() };
    // For split MSVC modules, use the original object's local RVAs,
    // associative COMDATs and relocations with the module's C13 bytes.
    let record_patches = record_patches && sections.is_none();
    let (_, object_placements) = context.object(origin, origin_index, "PDB")?;
    let parsed_comdats;
    let comdats = if let Some(comdats) = comdats {
        comdats
    } else {
        parsed_comdats = comdat_info(origin)?;
        &parsed_comdats
    };
    let has_discarded_code_or_data = object_placements.iter().enumerate().any(|(index, placement)| {
        placement.dropped() && !(origin.is_droppable_section(index) && is_metadata(origin, index))
    });
    // Function-level .debug$S contributions share the object's string table;
    // a FILESTATIC/DEFRANGE record need not be in the section defining it.
    let mut strings = &[][..];
    for (index, section) in object.codeview_sections() {
        if object.section_name_at(index) == b".debug$S"
            && let Some(table) = c13_strings(object.section_data(section))
                .with_context(|| format!("{}: reading its .debug$S", object.name))?
        {
            strings = table;
            break;
        }
    }
    let mut types = CodeViewTypeSections::default();
    let mut debug = Vec::new();
    let mut sources = Seen { interner: source_names, ..Seen::default() };
    for (section_index, section) in object.codeview_sections() {
        let name = object.section_name_at(section_index);
        let fpo = name == b".debug$F";
        if name != b".debug$S" && !fpo {
            types.observe(&object.name, name, || object.section_data(section))?;
            continue;
        }
        let section_index = sections.map_or(section_index, |map| map[section_index]);
        // Metadata itself is marked droppable from the PE image. Follow its
        // associative COMDAT to the code/data owner to decide PDB liveness.
        let owner = bald_pe_comdat::association_owner(comdats, section_index)
            .with_context(|| format!("{}: cyclic debug COMDAT association", object.name))?;
        if owner != section_index && object_placements[owner].dropped() {
            continue;
        }
        debug.clear();
        debug.extend_from_slice(object.section_data(section));
        // lld-link ends the link too: there is no room for the signature.
        anyhow::ensure!(fpo || !(1..4).contains(&debug.len()), "{}: the section is too short: .debug$S", object.name);
        // The relocations of what the image leaves out.
        let mut dead = Vec::new();
        let gone = has_discarded_code_or_data.then_some(&mut dead);
        relocate_debug_section(origin, section_index, &mut debug, origin_index, context, gone)?;
        dead.sort_unstable();
        dead.dedup();
        if fpo {
            // x86 FPO_DATA records, their RVAs relocated, go to the old FPO
            // stream as lld-link copies them; those of discarded code do not.
            for (index, record) in debug.as_chunks::<16>().0.iter().enumerate() {
                if dead.binary_search(&(index * 16)).is_err() {
                    module.old_fpo.extend_from_slice(record);
                }
            }
            continue;
        }
        if !dead.is_empty() {
            debug = gc::prune(&debug, &dead).with_context(|| format!("{}: reading its .debug$S", object.name))?;
        }
        let before = module.c13_patches.len();
        append_c13_records(
            par,
            &debug,
            strings,
            &mut module,
            (record_patches
                && dead.is_empty()
                && !matches!(comdats[section_index], Some(Comdat::Leader { selection, .. })
                    if !selection.is_any()))
            .then_some(section_index),
            &mut sources,
        )
        .with_context(|| format!("{}: collecting CodeView symbols", object.name))?;
        // A direct patch must never overwrite a relocation, even in unusual COFF inputs.
        let patches = module.c13_patches.split_off(before);
        if !patches.is_empty() {
            // A Debug object's sections hold thousands of patches and
            // relocations: test each patch against the sorted offsets.
            let mut relocations: Vec<usize> =
                object.relocs(section_index).map(|r| r.virtual_address as usize).collect();
            relocations.sort_unstable();
            module.c13_patches.extend(patches.into_iter().filter(|p| {
                // A relocation writes up to 8 bytes from its offset.
                let first = relocations.partition_point(|&at| at.saturating_add(8) <= p.input);
                relocations.get(first).is_none_or(|&at| at >= p.input + p.len)
            }));
        }
    }
    module.types = types.selected();
    Ok(module)
}

/// Whether a droppable section never is in the image. A patch marks the code and data it leaves out as droppable, too.
fn is_metadata(object: &CoffObject<'_>, section: usize) -> bool {
    let name = object.section_name_at(section);
    object.sections[section].characteristics & IMAGE_SCN_LNK_REMOVE != 0
        || section_family::is_codeview(name)
        || section_family::is_dwarf(name)
}

fn c13_strings(debug: &[u8]) -> Result<Option<&[u8]>> {
    if debug.get(..4) != Some(&4u32.to_le_bytes()) {
        return Ok(None);
    }
    let mut at = 4usize;
    while at < debug.len() {
        let (kind, data, next) = c13_subsection_at(debug, at)?;
        if kind == 0xf3 {
            return Ok(Some(data));
        }
        at = next;
    }
    Ok(None)
}

// Only values copied verbatim into C13 are mutable. Preserve record counts,
// source IDs, checksum kinds/sizes, relocation addends and all type references.
fn direct_c13_ranges(kind: u32, data: &[u8]) -> Option<Vec<Range<usize>>> {
    let u32_at = |at| read_u32_le(data, at).map(|v| v as usize);
    let mut ranges = Vec::new();
    match kind {
        0xf2 => {
            data.get(..12)?;
            let columns = read_u16_le(data, 6)? & 1 != 0;
            let mut at = 12;
            while at < data.len() {
                let count = u32_at(at + 4)?;
                let size = u32_at(at + 8)?;
                let length = count.checked_mul(if columns { 12 } else { 8 })?;
                if size != 12usize.checked_add(length)? {
                    return None;
                }
                let end = at.checked_add(size)?;
                data.get(at..end)?;
                if length != 0 {
                    ranges.push(at + 12..end);
                }
                at = end;
            }
        }
        0xf4 => {
            let mut at = 0;
            while at < data.len() {
                let head = data.get(at..at.checked_add(6)?)?;
                let len = head[4] as usize;
                let end = at.checked_add(6)?.checked_add(len)?;
                data.get(at..end)?;
                if len != 0 {
                    ranges.push(at + 6..end);
                }
                at = end.checked_add(3)? & !3;
                data.get(..at)?;
            }
        }
        _ => {}
    }
    Some(ranges)
}

/// `sources`: the source names `module.sources` holds; a linear search of
/// that list took CPython's /Gy objects time quadratic in
/// their checksum entries.
/// The source files a module has named so far: a linear search of its list
/// would be quadratic.
#[derive(Default)]
struct Seen<'s, 'i> {
    interner: Option<&'i Interner<'s, 'i>>,
    names: rustc_hash::FxHashSet<std::borrow::Cow<'s, str>>,
    ids: rustc_hash::FxHashSet<SourceId>,
}

fn append_c13_records<'s>(
    par: &bald_par::Par,
    debug: &[u8],
    strings: &'s [u8],
    module: &mut Module<'_>,
    section: Option<usize>,
    sources: &mut Seen<'s, '_>,
) -> Result<()> {
    if debug.get(..4) != Some(&4u32.to_le_bytes()) {
        if let Some(&signature) = debug.first_chunk::<4>() {
            let signature = u32::from_le_bytes(signature);
            module.warnings.push(format!("ignoring a .debug$S section of unknown signature {signature:#x}"));
        }
        return Ok(());
    }
    if debug.len() < PARALLEL_C13_BYTES || rayon::current_num_threads() < 2 {
        return append_c13_range(debug, 4..debug.len(), strings, module, section, sources);
    }
    // One large section (SQLite's amalgamation: 2.4 MB, 3,000 subsections)
    // was one worker's job. Its subsections convert in runs, each into a
    // module of its own, merged in order; a malformed subsection header is
    // reported after any error a run before it finds, as one pass would.
    let mut starts = Vec::new();
    let mut at = 4;
    let mut malformed = None;
    while at < debug.len() {
        match c13_subsection_at(debug, at) {
            Ok((_, _, next)) => {
                starts.push(at);
                at = next;
            }
            Err(error) => {
                malformed = Some(error);
                break;
            }
        }
    }
    let end = at.min(debug.len());
    let runs = (rayon::current_num_threads() * 4).min(end / C13_RUN_BYTES).max(1);
    let target = end.div_ceil(runs);
    let mut bounds = vec![4];
    for &start in &starts {
        if start - bounds[bounds.len() - 1] >= target {
            bounds.push(start);
        }
    }
    bounds.push(end);
    let interner = sources.interner;
    let parts = par
        .windows(&bounds, 2)
        .map(|run| {
            let mut part = Module::default();
            let mut sources = Seen { interner, ..Seen::default() };
            append_c13_range(debug, run[0]..run[1], strings, &mut part, section, &mut sources)?;
            Ok(part)
        })
        .collect::<Vec<Result<Module<'_>>>>();
    for part in parts {
        let part = part?;
        let (chunks, c13) = (module.codeview_symbols.len(), module.c13.len());
        module.codeview_symbols.extend(part.codeview_symbols);
        module.symbol_names.extend(part.symbol_names.into_iter().map(|(chunk, at, name)| (chunk + chunks, at, name)));
        module.c13.extend_from_slice(&part.c13);
        module.c13_patches.extend(part.c13_patches.into_iter().map(|patch| C13Patch { c13: patch.c13 + c13, ..patch }));
        module.inlinee_indices.extend(part.inlinee_indices.into_iter().map(|at| at + c13));
        module.checksum_names.extend(part.checksum_names.into_iter().map(|(at, name)| (at + c13, name)));
        module.checksum_ids.extend(part.checksum_ids.into_iter().map(|(at, id)| (at + c13, id)));
        module.source_ids.extend(part.source_ids.into_iter().filter(|&id| sources.ids.insert(id)));
        module.frame_data.extend(part.frame_data);
        module.warnings.extend(part.warnings);
        for source in part.sources {
            if sources.names.insert(std::borrow::Cow::Owned(source.clone())) {
                module.sources.push(source);
            }
        }
    }
    malformed.map_or(Ok(()), Err)
}

/// Below this many bytes a `.debug$S` section converts on one worker.
const PARALLEL_C13_BYTES: usize = 256 << 10;
/// The least bytes of subsections a parallel run is given.
const C13_RUN_BYTES: usize = 32 << 10;

/// `append_c13_records` of the subsections starting in `range`.
fn append_c13_range<'s>(
    debug: &[u8],
    range: Range<usize>,
    strings: &'s [u8],
    module: &mut Module<'_>,
    section: Option<usize>,
    sources: &mut Seen<'s, '_>,
) -> Result<()> {
    let mut at = range.start;
    while at < range.end {
        let (kind, data, next) = c13_subsection_at(debug, at)?;
        let input = at + 8;
        at = next;
        // lld-link knows 0xf1 to 0xfd and the XFG hashes, 0xff and 0x100,
        // and skips subsections whose kind has its top bit set.
        if !matches!(kind, 0xf1..=0xfd | 0xff | 0x100) && kind & 0x8000_0000 == 0 {
            module.warnings.push(format!("ignoring a CodeView subsection of unknown kind {kind:#x}"));
        }
        if kind == 0xf1 && data.is_empty() {
            module.warnings.push("ignoring an empty CodeView symbols subsection".into());
        }
        if kind == 0xf1 {
            append_symbols(data, strings, module)?;
            continue;
        }
        if kind == 0xf5 {
            // DEBUG_S_FRAMEDATA: the relocated RVA of the function, when the
            // size says it is there, and records relative to it.
            let (base, records) = match data.len() % 32 {
                0 => (0, data),
                4 => (read_u32_le(data, 0).context("truncated frame data")?, &data[4..]),
                _ => bail!("truncated CodeView frame data"),
            };
            for record in records.as_chunks::<32>().0 {
                let mut frame = *record;
                let rva = u32::from_le_bytes(frame[..4].try_into()?).wrapping_add(base);
                Le::put_at::<u32>(&mut frame, 0, rva);
                let program = u32::from_le_bytes(frame[20..24].try_into()?) as usize;
                let program = bald_input_file_name::encode(c13_string(strings, program)).into_owned();
                module.frame_data.push((frame, program));
            }
            continue;
        }
        if kind != 0xf2 && kind != 0xf4 && kind != 0xf6 {
            continue;
        }
        let record = module.c13.len();
        module.c13.extend_from_slice(&kind.to_le_bytes());
        let data_len = u32::try_from(data.len()).map_err(|e| int_context(e, "CodeView subsection exceeds 4 GiB"))?;
        module.c13.extend_from_slice(&data_len.to_le_bytes());
        module.c13.extend_from_slice(data);
        while !module.c13.len().is_multiple_of(4) {
            module.c13.push(0);
        }
        if let Some(section) = section {
            let ranges = direct_c13_ranges(kind, data);
            module.c13_patches.extend(ranges.into_iter().flatten().map(|range| C13Patch {
                section,
                input: input + range.start,
                c13: record + 8 + range.start,
                len: range.len(),
            }));
        }
        if kind == 0xf6 {
            let signature = read_u32_le(data, 0).context("truncated inlinee lines")?;
            if signature > 1 {
                bail!("unsupported inlinee lines signature {signature}");
            }
            let mut entry = 4;
            while entry < data.len() {
                data.get(checked_range(entry, 12, "inlinee line")?).context("truncated inlinee line")?;
                module.inlinee_indices.push(record + 8 + entry);
                entry += 12;
                if signature == 1 {
                    let count = read_u32_le(data, entry).context("truncated inlinee extra file count")? as usize;
                    let size =
                        count.checked_mul(4).and_then(|n| n.checked_add(4)).context("inlinee extra files overflow")?;
                    data.get(checked_range(entry, size, "inlinee extra files")?)
                        .context("truncated inlinee extra files")?;
                    entry += size;
                }
            }
            continue;
        }
        if kind != 0xf4 {
            continue;
        }
        let mut entry = 0usize;
        while entry < data.len() {
            let head = data
                .get(checked_range(entry, 6, "CodeView file-checksum header")?)
                .context("truncated CodeView file checksum")?;
            let name_offset = read_u32_le(head, 0).context("truncated CodeView file checksum")? as usize;
            let checksum_size = head[4] as usize;
            let entry_size = 6usize
                .checked_add(checksum_size)
                .context("CodeView checksum size overflow")?
                .checked_add(3)
                .map(|size| size & !3)
                .context("CodeView checksum padding overflows usize")?;
            data.get(checked_range(entry, entry_size, "CodeView checksum bytes")?)
                .context("truncated CodeView checksum bytes")?;
            let patch = record
                .checked_add(8)
                .and_then(|offset| offset.checked_add(entry))
                .context("CodeView checksum patch offset overflows usize")?;
            let source = c13_string(strings, name_offset);
            if let Some(interner) = sources.interner.filter(|_| !source.is_empty()) {
                let id = interner.intern(source);
                module.checksum_ids.push((patch, id));
                if sources.ids.insert(id) {
                    module.source_ids.push(id);
                }
            } else if !source.is_empty() {
                let source = bald_input_file_name::encode(source);
                module.checksum_names.push((patch, source.clone().into_owned()));
                if !sources.names.contains(&source) {
                    module.sources.push(source.clone().into_owned());
                    sources.names.insert(source);
                }
            } else {
                module
                    .c13
                    .get_mut(checked_range(patch, 4, "CodeView checksum patch")?)
                    .context("CodeView checksum patch exceeds its subsection")?
                    .copy_from_slice(&0u32.to_le_bytes());
            }
            entry = entry.checked_add(entry_size).context("CodeView checksum offset overflows usize")?;
        }
    }
    Ok(())
}

fn append_symbols(data: &[u8], strings: &[u8], module: &mut Module<'_>) -> Result<()> {
    let mut at = 0;
    while at < data.len() {
        let length = read_u16_le(data, at).context("truncated CodeView symbol")? as usize + 2;
        if length < 4 {
            bail!("CodeView symbol is shorter than its header");
        }
        let record = data.get(checked_range(at, length, "CodeView symbol")?).context("truncated CodeView symbol")?;
        let kind = read_u16_le(record, 2).context("truncated CodeView symbol kind")?;
        // FILESTATIC's module filename and DEFRANGE's program expression
        // address the object's string table, not its type table.
        let string_field = match kind {
            0x1153 => Some(8),
            0x113f | 0x1140 => Some(4),
            _ => None,
        };
        if let Some(field) = string_field {
            let offset = read_u32_le(record, field).context("truncated CodeView string reference")? as usize;
            let name = c13_string(strings, offset);
            if offset != 0 && name.is_empty() {
                bail!("CodeView symbol references a missing string");
            }
            module.symbol_names.push((
                module.codeview_symbols.len(),
                at + field,
                bald_input_file_name::encode(name).into_owned(),
            ));
        }
        at += length;
    }
    module.codeview_symbols.push(data.to_vec());
    Ok(())
}

fn c13_subsection_at(debug: &[u8], at: usize) -> Result<(u32, &[u8], usize)> {
    let header = debug
        .get(checked_range(at, 8, "CodeView debug subsection header")?)
        .context("truncated CodeView debug subsection header")?;
    let kind = read_u32_le(header, 0).context("truncated CodeView debug subsection header")?;
    let len = read_u32_le(header, 4).context("truncated CodeView debug subsection header")? as usize;
    // The header range check above guarantees `at + 8` fits.
    let data_start = at + 8;
    let end = data_start.checked_add(len).context("CodeView debug subsection size overflow")?;
    let next =
        end.checked_add(3).map(|value| value & !3).context("CodeView debug subsection padding overflows usize")?;
    let data = debug.get(data_start..end).context("truncated CodeView debug subsection")?;
    Ok((kind, data, next))
}

fn c13_string(strings: &[u8], offset: usize) -> &[u8] {
    let Some(rest) = strings.get(offset..) else {
        return &[];
    };
    &rest[..memchr::memchr(0, rest).unwrap_or(rest.len())]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolved_public_indices_match_the_original_collector() {
        let mut bytes = vec![0u8; 60];
        Le::put_at::<u16>(&mut bytes, 0, IMAGE_FILE_MACHINE_AMD64);
        Le::put_at(&mut bytes, 2, 1u16);
        Le::put_at(&mut bytes, 8, 60u32);
        Le::put_at(&mut bytes, 12, 4u32);
        bytes[20..25].copy_from_slice(b".text");
        // `keep` has the function type; `dup`, code without it, does not.
        for (name, class, section, kind) in [
            (b"dup".as_slice(), IMAGE_SYM_CLASS_EXTERNAL, 1i16, 0u16),
            (b"keep".as_slice(), IMAGE_SYM_CLASS_EXTERNAL, 1, 0x20),
            (b"local".as_slice(), 3, 1, 0),
            (b"undef".as_slice(), IMAGE_SYM_CLASS_EXTERNAL, 0, 0),
        ] {
            let start = bytes.len();
            bytes.resize(start + 18, 0);
            bytes[start..start + name.len()].copy_from_slice(name);
            Le::put_at(&mut bytes, start + 12, section);
            Le::put_at::<u16>(&mut bytes, start + 14, kind);
            bytes[start + 16] = class;
        }
        bytes.extend_from_slice(&4u32.to_le_bytes());
        let objects = [CoffObject::parse("first", &bytes).unwrap(), CoffObject::parse("second", &bytes).unwrap()];
        let placements = vec![Placements::from(vec![bald_pe_write_plan::Placement::default()]); 2];
        let out = placements[0][0].out;
        let defs = bald_test_support_par::par(|par| {
            NameMap::from_groups(
                par,
                &[vec![
                    (b"dup".as_slice(), Def::from_input(100, out, 1, 0)),
                    (b"keep".as_slice(), Def::from_input(101, out, 0, 1)),
                    (b"alias".as_slice(), Def::from_input(101, out, 0, 1)),
                    (b"synthetic".as_slice(), Def::synthetic(100, out)),
                ]],
                |_, _| {},
            )
        });
        let rvas = vec![vec![100, 101, 102, NO_RVA]; 2];
        let outputs = [OutSec {
            number: std::num::NonZeroU16::new(1),
            name: b".text".to_vec(),
            chars: bald_coff_types::IMAGE_SCN_CNT_CODE,
            align: 1,
            size: 4,
            rva: 100,
            file_off: 0,
            has_raw: true,
            initialized_size: None,
        }];
        let indices = [vec![1], vec![0]];
        let collect = |sources| {
            bald_test_support_par::par(|par| {
                collect_pdb_modules_with_metadata(
                    par,
                    &objects,
                    &placements,
                    &defs,
                    &bald_pe_local_rvas::LocalRvas::listed(rvas.clone()),
                    &outputs,
                    ModuleMetadata {
                        collected: None,
                        source_names: None,
                        record_patches: false,
                        patch_inputs: None,
                        comdats: None,
                        public_sources: sources,
                        code_publics: false,
                        relocation_target: &|_, _| None,
                        image_base: 0,
                    },
                )
            })
            .unwrap()
            .into_iter()
            .map(|module| {
                module
                    .symbols
                    .into_iter()
                    .map(|symbol| (symbol.name.to_vec(), symbol.section, symbol.offset, symbol.function))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
        };
        assert_eq!(collect(Some(&indices)), collect(None));
        assert_eq!(
            collect(Some(&indices)),
            vec![vec![(b"keep".to_vec(), 1, 1, true)], vec![(b"dup".to_vec(), 1, 0, false)],]
        );
    }

    fn empty_module() -> Module<'static> {
        Module { name: "object.o".to_string(), ..Module::default() }
    }

    /// A section of many subsections (symbols naming strings, lines,
    /// checksums repeating sources, inlinee lines, frame data) converts in
    /// parallel runs to what one pass makes.
    #[test]
    fn parallel_runs_match_one_pass() {
        let mut strings = vec![0u8];
        let names: Vec<usize> = ["a.c", "b.h", "c.h"]
            .iter()
            .map(|name| {
                let at = strings.len();
                strings.extend_from_slice(name.as_bytes());
                strings.push(0);
                at
            })
            .collect();
        let mut debug = Vec::from(4u32.to_le_bytes());
        let subsection = |debug: &mut Vec<u8>, kind: u32, data: &[u8]| {
            debug.extend_from_slice(&kind.to_le_bytes());
            debug.extend_from_slice(&u32::try_from(data.len()).unwrap().to_le_bytes());
            debug.extend_from_slice(data);
            while !debug.len().is_multiple_of(4) {
                debug.push(0);
            }
        };
        let mut index = 0usize;
        while debug.len() < 2 * PARALLEL_C13_BYTES {
            let mut symbols = Vec::new();
            for _ in 0..1 + index % 3 {
                symbols.extend_from_slice(&14u16.to_le_bytes());
                symbols.extend_from_slice(&0x1153u16.to_le_bytes()); // S_FILESTATIC
                symbols.extend_from_slice(&0x74u32.to_le_bytes());
                symbols.extend_from_slice(&u32::try_from(names[index % 3]).unwrap().to_le_bytes());
                symbols.extend_from_slice(&[0, 0, b'x', 0]);
            }
            subsection(&mut debug, 0xf1, &symbols);
            let mut lines = vec![0u8; 12];
            lines.extend_from_slice(&0u32.to_le_bytes());
            lines.extend_from_slice(&1u32.to_le_bytes());
            lines.extend_from_slice(&20u32.to_le_bytes());
            lines.extend_from_slice(&[7; 8]);
            subsection(&mut debug, 0xf2, &lines);
            if index.is_multiple_of(5) {
                let mut checksums = Vec::new();
                for name in [names[index % 3], names[(index + 1) % 3], 0] {
                    checksums.extend_from_slice(&u32::try_from(name).unwrap().to_le_bytes());
                    checksums.extend_from_slice(&[0, 0, 0, 0]);
                }
                subsection(&mut debug, 0xf4, &checksums);
                let mut inlinees = 0u32.to_le_bytes().to_vec();
                inlinees.extend_from_slice(&[1; 24]);
                subsection(&mut debug, 0xf6, &inlinees);
            }
            if index.is_multiple_of(7) {
                subsection(&mut debug, 0xf5, &[3; 36]);
            }
            index += 1;
        }
        let strings = &strings[..];
        let one_pass = |section| {
            let mut module = empty_module();
            append_c13_range(&debug, 4..debug.len(), strings, &mut module, section, &mut Default::default()).unwrap();
            module
        };
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        for section in [None, Some(3)] {
            let serial = one_pass(section);
            let mut parallel = empty_module();
            bald_test_support_par::install(&pool, |par| {
                append_c13_records(par, &debug, strings, &mut parallel, section, &mut Default::default())
            })
            .unwrap();
            assert_eq!(parallel.codeview_symbols, serial.codeview_symbols);
            assert_eq!(parallel.symbol_names, serial.symbol_names);
            assert_eq!(parallel.c13, serial.c13);
            assert_eq!(parallel.inlinee_indices, serial.inlinee_indices);
            assert_eq!(parallel.checksum_names, serial.checksum_names);
            assert_eq!(parallel.frame_data, serial.frame_data);
            assert_eq!(parallel.sources, serial.sources);
            let patch = |p: &C13Patch| (p.section, p.input, p.c13, p.len);
            assert_eq!(
                parallel.c13_patches.iter().map(patch).collect::<Vec<_>>(),
                serial.c13_patches.iter().map(patch).collect::<Vec<_>>()
            );
            assert_eq!(serial.c13_patches.is_empty(), section.is_none());
        }
        // A truncated last header fails after the runs before it, as in one pass.
        let mut truncated = debug.clone();
        truncated.extend_from_slice(&0xf1u32.to_le_bytes());
        let error = bald_test_support_par::install(&pool, |par| {
            append_c13_records(par, &truncated, strings, &mut empty_module(), None, &mut Default::default())
        })
        .unwrap_err();
        assert!(error.to_string().contains("truncated CodeView debug subsection header"), "{error}");
    }

    #[test]
    fn checked_range_rejects_overflow() {
        let error = checked_range(usize::MAX, 1, "test").unwrap_err();
        assert!(error.to_string().contains("range overflows"), "{error}");
    }

    #[test]
    fn symbol_strings_can_live_in_another_debug_contribution() {
        let mut table = Vec::from(4u32.to_le_bytes());
        table.extend_from_slice(&0xf3u32.to_le_bytes());
        table.extend_from_slice(&7u32.to_le_bytes());
        table.extend_from_slice(b"\0a.cpp\0\0");
        let strings = c13_strings(&table).unwrap().unwrap();
        let mut debug = Vec::from(4u32.to_le_bytes());
        debug.extend_from_slice(&0xf1u32.to_le_bytes());
        debug.extend_from_slice(&16u32.to_le_bytes());
        debug.extend_from_slice(&14u16.to_le_bytes());
        debug.extend_from_slice(&0x1153u16.to_le_bytes()); // S_FILESTATIC
        debug.extend_from_slice(&0x74u32.to_le_bytes()); // int
        debug.extend_from_slice(&1u32.to_le_bytes()); // a.cpp in other section
        debug.extend_from_slice(&[0, 0, b'x', 0]);
        let mut module = empty_module();
        bald_test_support_par::par(|par| {
            append_c13_records(par, &debug, strings, &mut module, None, &mut Default::default())
        })
        .unwrap();
        assert_eq!(module.symbol_names, [(0, 8, "a.cpp".into())]);
        assert!(
            bald_test_support_par::par(|par| append_c13_records(
                par,
                &debug,
                &[],
                &mut empty_module(),
                None,
                &mut Default::default()
            ))
            .is_err()
        );
    }

    #[test]
    fn rejects_truncated_codeview_subsections() {
        let mut debug = Vec::from(4u32.to_le_bytes());
        debug.extend_from_slice(&0xf4u32.to_le_bytes());
        debug.extend_from_slice(&u32::MAX.to_le_bytes());

        let error = bald_test_support_par::par(|par| {
            append_c13_records(par, &debug, &[], &mut empty_module(), None, &mut Default::default())
        })
        .unwrap_err();
        assert!(error.to_string().contains("truncated CodeView debug subsection"), "{error}");
    }

    #[test]
    fn rejects_truncated_codeview_checksums() {
        let mut debug = Vec::from(4u32.to_le_bytes());
        debug.extend_from_slice(&0xf4u32.to_le_bytes());
        debug.extend_from_slice(&8u32.to_le_bytes());
        debug.extend_from_slice(&[0, 0, 0, 0, u8::MAX, 0, 0, 0]);

        let error = bald_test_support_par::par(|par| {
            append_c13_records(par, &debug, &[], &mut empty_module(), None, &mut Default::default())
        })
        .unwrap_err();
        assert!(error.to_string().contains("truncated CodeView checksum bytes"), "{error}");
    }
}
