//! The COFF symbol table a GNU ld PE image ends with: the inputs' named
//! function and data symbols at their image addresses, which `nm` and
//! gdb read, and the string table holding long symbol and section names
//! (`/N` in a section header names offset N). lld-link writes long names
//! only for discardable sections and cuts the rest, which are mapped at
//! run time, to their first 8 bytes.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::sections::long_section_name;
use bald_coff_types::{
    IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_LABEL, IMAGE_SYM_CLASS_STATIC,
    IMAGE_SYM_CLASS_WEAK_EXTERNAL,
};
use bald_pe_coff_symtab_table::{Claim, Claims, Row, Table};
use bald_pe_names::names::NameMap;
use bald_pe_placements::{Placements, spans::Spans};
use bald_pe_write_plan::{Def, OutSec};
use bald_pe_write_types::{OutputSectionId, RangeThunk, RelocationSite};
use bstr::BString;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::ops::Range;

type LinkerSymbol<'a> = (Cow<'a, [u8]>, u64, i16, u16);

/// What goes at the end of the image.
pub struct Inputs<'a> {
    pub objects: &'a [CoffObject<'a>],
    pub placements: &'a [Placements],
    pub outsecs: &'a [OutSec],
    pub order: &'a [OutputSectionId],
    /// Section number of each output section (1-based, 0 for none).
    /// Each input symbol's RVA (`u64::MAX` for none).
    pub local_rvas: &'a bald_pe_local_rvas::LocalRvas,
    /// The definitions resolution chose: an input's external symbol is
    /// listed only where it won, and the linker's own are listed too.
    pub definitions: &'a NameMap<'a, Def>,
    /// Referenced /ALTERNATENAME symbols cloned from native fallback definitions.
    pub alias_publics: &'a [&'a [u8]],
    pub absolutes: &'a FxHashMap<&'a [u8], u64>,
    pub unresolved: &'a FxHashSet<&'a [u8]>,
    /// Import address slots (`__imp_NAME`) and jump thunks (`NAME`) by name.
    pub import_slots: &'a FxHashMap<BString, u64>,
    pub import_thunks: &'a FxHashMap<BString, u64>,
    /// ARM64 branch sites share one named synthetic symbol per written slot.
    pub range_thunks: &'a FxHashMap<RelocationSite, RangeThunk>,
    /// Whether to list symbols, or only hold long section names.
    pub symbols: bool,
    /// LLVM COFF tables merge suffixes and order strings by reversed bytes.
    pub tail_merge_strings: bool,
    /// lld-link's table: the linker's own symbols only where an input
    /// refers to them (it lists the symbols of its input files).
    pub referenced_only: bool,
    /// lld-link's: long names only for discardable sections (the headers
    /// hold the others' first 8 bytes).
    pub discardable_long_names: bool,
    /// lld-link's warning for each long name written.
    pub warn_long_names: bool,
    /// GNU `--disable-long-section-names`: no long names at all.
    pub short_names: Option<bool>,
    /// GNU `-x`: no local (static) symbols.
    pub discard_locals: bool,
    /// GNU `--retain-symbols-file`: only these names.
    pub retain: Option<&'a [Vec<u8>]>,
}

const OBJECTS_PER_PART: usize = 16;

/// The output sections in the image's order, to find the one at an address.
struct Sections<'a>(&'a Inputs<'a>, Spans);

impl<'a> Sections<'a> {
    fn new(inputs: &'a Inputs<'_>) -> Self {
        let outsecs = inputs.order.iter().map(|id| &inputs.outsecs[id.index()]);
        Self(inputs, Spans::new(outsecs.map(|out| (out.rva, out.rva + out.size.max(1)))))
    }

    /// Where the output section holding `rva` starts, and its number.
    fn at(&self, rva: u64) -> Option<(u64, i16)> {
        let out = &self.0.outsecs[self.0.order[self.1.holding(rva)?].index()];
        Some((out.rva, out.number() as i16))
    }
}

/// Append the symbol and string tables to `file` and point the COFF header
/// and long section names at them. Nothing when there is neither.
pub fn append(
    par: &bald_par::Par,
    file: &mut bald_pe_image_buf::ImageBuf,
    inputs: &Inputs<'_>,
    warnings: &mut Vec<bald_pe_warning::Warning>,
) {
    let retain = (inputs.retain).map(|names| names.iter().map(Vec::as_slice).collect());
    let mut table = Table::new(vec![0u8; 4], retain.as_ref());
    let short_names = inputs.short_names.unwrap_or_else(|| {
        !inputs.discardable_long_names
            && !inputs.order.iter().any(|id| inputs.outsecs[id.index()].name.starts_with(b".debug"))
    });
    let long_names: Vec<usize> = (0..inputs.order.len())
        .filter(|&k| {
            let out = &inputs.outsecs[inputs.order[k].index()];
            out.name.len() > 8
                && !short_names
                && (!inputs.discardable_long_names || out.chars & IMAGE_SCN_MEM_DISCARDABLE != 0)
        })
        .collect();
    if !inputs.symbols && long_names.is_empty() {
        return;
    }
    let pe = u32::from_le_bytes(file[0x3c..0x40].try_into().unwrap()) as usize;
    let coff = pe + 4;
    let optional = usize::from(u16::from_le_bytes([file[coff + 16], file[coff + 17]]));
    let headers = coff + 20 + optional;
    for &k in &long_names {
        let name = &inputs.outsecs[inputs.order[k].index()].name;
        if inputs.warn_long_names {
            warnings.push(
                format!(
                    "section name {} is longer than 8 characters and will use a non-standard string table",
                    String::from_utf8_lossy(name)
                )
                .into(),
            );
        }
        let field = long_section_name(table.strings.len());
        let at = headers + k * 40;
        file[at..at + 8].fill(0);
        file[at..at + field.len()].copy_from_slice(&field);
        table.strings.extend_from_slice(name);
        table.strings.push(0);
    }
    if inputs.symbols {
        symbols(par, inputs, &mut table);
    }
    if inputs.tail_merge_strings {
        let (strings, offsets) = bald_coff_tail_merge::merge_strings(par, &table.strings);
        table.set_name_offsets(par, &offsets[long_names.len()..]);
        for (id, k) in long_names.into_iter().enumerate() {
            let field = long_section_name(offsets[id] as usize);
            let at = headers + k * 40;
            file[at..at + 8].fill(0);
            file[at..at + field.len()].copy_from_slice(&field);
        }
        table.strings = strings;
    }
    warnings.append(&mut table.warnings);
    let Table { records, mut strings, count, .. } = table;
    if count == 0 && strings.len() == 4 {
        return;
    }
    let size = strings.len() as u32;
    Le::put_at::<u32>(&mut strings, 0, size);
    let at = file.len() as u32;
    Le::put_at::<u32>(&mut file[..], coff + 8, at);
    Le::put_at::<u32>(&mut file[..], coff + 12, count);
    file.extend_parallel(par, &records);
    file.extend_parallel(par, &strings);
}

// A site's GNU fallback must never be emitted as an absolute definition.
// A real absolute can also have all bits set.
enum LinkerValue {
    Undefined,
    Absolute(u64),
}

impl LinkerValue {
    fn classify(value: u64, name: &[u8], unresolved: &FxHashSet<&[u8]>) -> Self {
        if value == u64::MAX && unresolved.contains(name) { Self::Undefined } else { Self::Absolute(value) }
    }

    fn fields(self) -> (u64, i16) {
        match self {
            Self::Undefined => (0, 0),
            Self::Absolute(value) => (value, bald_coff_types::IMAGE_SYM_ABSOLUTE as i16),
        }
    }
}

/// The inputs' named symbols where they stand in the image, then the
/// linker's: its own definitions, absolute values and import entries.
fn symbols<'a>(par: &bald_par::Par, inputs: &'a Inputs<'_>, table: &mut Table<'_>) {
    const FUNCTION: u16 = 0x20;
    let sections = &Sections::new(inputs);
    let mut aliases = FxHashSet::default();
    let claims =
        inputs.referenced_only.then(|| Claims::new(par, inputs.objects.iter().map(|object| object.symbols.len())));
    let gather = |oi, run, rows: &mut Vec<Row<'a>>| match &claims {
        Some(claims) => lld_input(sections, oi, run, claims, rows),
        None => gnu_input(sections, oi, run, rows),
    };
    // A single compiler object may contain the entire program. Share
    // both the symbol lookups and Table's ordered write of the rows.
    let parts = if inputs.objects.len() <= OBJECTS_PER_PART
        && inputs.objects.iter().any(|o| o.symbols.len() >= 1 << 16)
        && rayon::current_num_threads() > 1
    {
        let mut jobs = Vec::new();
        for (oi, object) in inputs.objects.iter().enumerate() {
            let mut first = 0;
            while first < object.symbols.len() {
                let end = object.symbols.run_end(first, 1 << 14);
                jobs.push((oi, first..end));
                first = end;
            }
        }
        par.into_iter(jobs)
            .map(|(oi, run)| {
                let mut rows = Vec::new();
                // Reserve once for dense runs. Many inputs lose nearly
                // all their records to collection or symbol filtering.
                let middle = inputs.objects[oi].symbols.run_end(run.start, 128).min(run.end);
                gather(oi, run.start..middle, &mut rows);
                if middle < run.end {
                    if rows.len() * 2 >= middle - run.start {
                        rows.reserve_exact(run.end - middle);
                    }
                    gather(oi, middle..run.end, &mut rows);
                }
                rows
            })
            .collect()
    } else {
        (par.chunks(inputs.objects, OBJECTS_PER_PART).enumerate())
            .map(|(part, objects)| {
                let mut rows = Vec::new();
                for oi in (part * OBJECTS_PER_PART..).take(objects.len()) {
                    gather(oi, 0..inputs.objects[oi].symbols.len(), &mut rows);
                }
                rows
            })
            .collect()
    };
    table.extend(par, parts, claims.as_ref(), &mut aliases);
    // These labels have one spelling and several addresses, unlike named
    // definitions below. Keep them outside name dedup and reference filters.
    let mut thunks: Vec<_> = inputs.range_thunks.values().filter(|thunk| thunk.writes()).collect();
    thunks.sort_unstable_by_key(|thunk| (thunk.out, thunk.off));
    for thunk in thunks {
        let number = inputs.outsecs[thunk.out.index()].number();
        if number != 0 {
            table.push(b"range_extension_thunk", thunk.off, number as i16, FUNCTION, IMAGE_SYM_CLASS_EXTERNAL);
        }
    }
    // The rest in name order, for a reproducible table: (name, value,
    // section number, type).
    let referenced = inputs.referenced_only.then(|| referenced(par, inputs));
    if aliases.is_empty()
        && inputs.alias_publics.is_empty()
        && paired_imports(par, sections, table, referenced.as_ref())
    {
        return;
    }
    let mut linker: Vec<LinkerSymbol<'a>> = Vec::new();
    let mut place = |name: Cow<'a, [u8]>, rva: u64, out: Option<OutputSectionId>, kind: u16| {
        let in_out = out
            .map(|id| (inputs.outsecs[id.index()].rva, inputs.outsecs[id.index()].number() as i16))
            .filter(|&(base, number)| number != 0 && rva >= base);
        if let Some((base, number)) = in_out.or_else(|| sections.at(rva)) {
            linker.push((name, rva - base, number, kind));
        }
    };
    for &name in inputs.alias_publics {
        if aliases.insert(name)
            && let Some(definition) = inputs.definitions.get(name)
            && let Some((oi, si)) = definition.source()
        {
            place(
                Cow::Borrowed(name),
                definition.rva,
                Some(definition.out),
                inputs.objects[oi].symbols.at(si).sym_type,
            );
        }
    }
    let synthetic: Vec<(&[u8], Def)> = inputs
        .definitions
        .par_iter(par)
        // Input records above require a matching Some(source) definition.
        // These unique, source-less definitions therefore cannot be listed yet.
        .filter(|(name, definition)| definition.source().is_none() && !aliases.contains(name))
        .map(|(name, &definition)| (name, definition))
        .collect();
    for (name, definition) in synthetic {
        place(Cow::Borrowed(name), definition.rva, Some(definition.out), 0);
    }
    for (name, &rva) in inputs.import_thunks {
        if !inputs.definitions.contains_key(name.as_slice()) && !aliases.contains(name.as_slice()) {
            place(Cow::Borrowed(name.as_slice()), rva, None, FUNCTION);
        }
    }
    for (name, &rva) in inputs.import_slots {
        let slot = [b"__imp_".as_slice(), name.as_slice()].concat();
        if !inputs.definitions.contains_key(&slot) && !aliases.contains(slot.as_slice()) {
            place(Cow::Owned(slot), rva, None, 0);
        }
    }
    for (&name, &value) in inputs.absolutes {
        if !inputs.definitions.contains_key(name)
            && !aliases.contains(name)
            && !(inputs.referenced_only && matches!(name, b"@feat.00" | b"@comp.id"))
        {
            let (value, section) = LinkerValue::classify(value, name, inputs.unresolved).fields();
            linker.push((Cow::Borrowed(name), value, section, 0));
        }
    }
    if let Some(referenced) = &referenced {
        linker.retain(|(name, ..)| {
            aliases.contains(name.as_ref())
                || referenced.contains(name.as_ref())
                || name
                    .strip_prefix(b"__imp_")
                    .is_some_and(|bare| referenced.contains(bare) && inputs.import_thunks.contains_key(bare))
        });
    }
    let prefiltered = if let Some(retain) = table.retain
        && retain.len() < linker.len() / 4
    {
        // Retention depends only on the name, so duplicate survivors stay
        // unchanged. Compact sparse selections before sorting; dense ones
        // keep the original path to avoid an extra pass and repeated hashes.
        linker.retain(|(name, ..)| retain.contains(name.as_ref()));
        true
    } else {
        false
    };
    sort_linker(&mut linker);
    linker.dedup_by(|a, b| a.0 == b.0);
    if prefiltered {
        for (name, value, section, kind) in linker {
            table.push_kept(&name, value, section, kind, IMAGE_SYM_CLASS_EXTERNAL);
        }
    } else {
        for (name, value, section, kind) in linker {
            table.push(&name, value, section, kind, IMAGE_SYM_CLASS_EXTERNAL);
        }
    }
}

/// The names that inputs refer to, but for those that inputs define: the
/// linker's rows have none of these, unless as the thunk of an import.
fn referenced<'a>(par: &bald_par::Par, inputs: &'a Inputs<'_>) -> FxHashSet<&'a [u8]> {
    let parts: Vec<FxHashSet<&[u8]>> = par
        .chunks(inputs.objects, OBJECTS_PER_PART)
        .map(|objects| {
            let mut names = FxHashSet::default();
            for object in objects {
                let definition = inputs.definitions.of_object(object);
                for (at, symbol) in object.symbols.iter().enumerate() {
                    // References, weak ones, and absolute definitions,
                    // which resolve to the linker's values.
                    if !(symbol.section_number <= 0
                        && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && !object.name.starts_with("<auto-import")
                        || symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL)
                    {
                        continue;
                    }
                    let name = object.symbol_name(&symbol);
                    if definition(at, name).is_none_or(|definition| definition.source().is_none())
                        || inputs.import_thunks.contains_key(name)
                    {
                        names.insert(name);
                    }
                }
            }
            names
        })
        .collect();
    parts.into_iter().flatten().collect()
}

/// GNU ld's rows for one input: its named definitions that are in the image.
fn gnu_input<'a>(sections: &Sections<'a>, oi: usize, run: Range<usize>, rows: &mut Vec<Row<'a>>) {
    let inputs = sections.0;
    let object = &inputs.objects[oi];
    let definition = inputs.definitions.of_object(object);
    let locals = inputs.local_rvas.object(oi, object, &inputs.placements[oi]);
    let mut index = run.start;
    while index < run.end {
        let symbol = &object.symbols.at(index);
        let at = index;
        index += 1 + usize::from(symbol.aux_count);
        let class = symbol.storage_class;
        // Auxiliary section definitions are not named input symbols.
        if symbol.section_number <= 0
            || !(class == IMAGE_SYM_CLASS_EXTERNAL
                || matches!(class, IMAGE_SYM_CLASS_STATIC | IMAGE_SYM_CLASS_LABEL) && !inputs.discard_locals)
        {
            continue;
        }
        let place = locals.and_then(|locals| locals.in_image(at, symbol, &inputs.placements[oi]));
        let Some((rva, placement)) = place else { continue };
        let name = object.symbol_name(symbol);
        if name.is_empty() || (class == IMAGE_SYM_CLASS_STATIC && symbol.aux_count != 0 && symbol.sym_type == 0) {
            continue;
        }
        // An external definition resolution passed over (a duplicate,
        // or one the linker's own replaced) is not the symbol.
        if class == IMAGE_SYM_CLASS_EXTERNAL
            && !definition(at, name).is_some_and(|definition| definition.is_source(oi, at))
        {
            continue;
        }
        let out = &inputs.outsecs[placement.out.index()];
        let number = out.number();
        if number == 0 || bald_coff_types::section_family::is_dwarf(&out.name) {
            continue;
        }
        let class = if class == IMAGE_SYM_CLASS_LABEL { IMAGE_SYM_CLASS_STATIC } else { class };
        let (base, number) = if rva >= out.rva {
            (out.rva, number as i16)
        } else if let Some(section) = sections.at(rva) {
            section
        } else {
            continue;
        };
        let value = rva - base;
        rows.push(Row { name, value, section: number, kind: symbol.sym_type, class, claim: Claim::Own });
    }
}

/// LLD lists each resolved public at its first input occurrence. Native
/// definitions use their source slot for linear deduplication; aliases and
/// synthetic symbols use names because several aliases can share a source.
fn lld_input<'a>(sections: &Sections<'a>, oi: usize, run: Range<usize>, claims: &Claims, rows: &mut Vec<Row<'a>>) {
    let inputs = sections.0;
    let object = &inputs.objects[oi];
    if object.name.starts_with("<auto-import") {
        return;
    }
    let definition = inputs.definitions.of_object(object);
    let locals = inputs.local_rvas.object(oi, object, &inputs.placements[oi]);
    let mut push = |name, value, section, kind, class, claim| {
        rows.push(Row { name, value, section, kind, class, claim });
    };
    let mut index = run.start;
    while index < run.end {
        let at = index;
        let symbol = &object.symbols.at(at);
        index += 1 + usize::from(symbol.aux_count);
        let class = symbol.storage_class;
        if class == IMAGE_SYM_CLASS_LABEL
            || class == IMAGE_SYM_CLASS_STATIC && symbol.aux_count != 0
            || symbol.section_number > 0
                && object.is_droppable_section(symbol.section_number as usize - 1)
                && !object.is_kept_dwarf(symbol.section_number as usize - 1)
        {
            continue;
        }
        let name = object.symbol_name(symbol);
        if name.is_empty() || matches!(name, b"@feat.00" | b"@comp.id") || symbol.section_number == -2 {
            continue;
        }
        if matches!(class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
            if let Some(definition) = definition(at, name) {
                let (kind, storage, claim) = if let Some((source, slot)) = definition.source() {
                    let original = &inputs.objects[source].symbols.at(slot);
                    if original.section_number <= 0
                        || original.storage_class == IMAGE_SYM_CLASS_STATIC && original.aux_count != 0
                    {
                        continue;
                    }
                    // A native symbol at its resolver source has this exact
                    // spelling. Only aliases need a second name comparison.
                    if (source == oi && slot == at) || inputs.objects[source].symbol_name(original) == name {
                        let Some(claim) = claims.claim((source, slot), (oi, at)) else {
                            continue;
                        };
                        (original.sym_type, original.storage_class, claim)
                    } else {
                        (original.sym_type, original.storage_class, Claim::Name)
                    }
                } else {
                    (0, IMAGE_SYM_CLASS_EXTERNAL, Claim::Name)
                };
                let id = definition.out.index();
                let base = inputs.outsecs[id].rva;
                let section = (definition.rva >= base && inputs.outsecs[id].number() != 0)
                    .then_some((base, inputs.outsecs[id].number() as i16))
                    .or_else(|| sections.at(definition.rva));
                if let Some((base, number)) = section {
                    push(name, definition.rva - base, number, kind, storage, claim);
                }
            } else if let Some(&value) = inputs.absolutes.get(name) {
                push(name, value, -1, 0, IMAGE_SYM_CLASS_EXTERNAL, Claim::Name);
            } else {
                let address = name
                    .strip_prefix(b"__imp_")
                    .and_then(|n| inputs.import_slots.get(n))
                    .map(|&r| (r, 0))
                    .or_else(|| inputs.import_thunks.get(name).map(|&r| (r, 0x20)))
                    .or_else(|| {
                        name.strip_prefix(b".refptr.").and_then(|n| inputs.import_slots.get(n)).map(|&r| (r, 0))
                    });
                if let Some((rva, kind)) = address
                    && let Some((base, number)) = sections.at(rva)
                {
                    push(name, rva - base, number, kind, IMAGE_SYM_CLASS_EXTERNAL, Claim::Name);
                }
            }
        } else if !inputs.discard_locals {
            if symbol.section_number == -1 {
                let value = u64::from(symbol.value);
                push(name, value, -1, symbol.sym_type, IMAGE_SYM_CLASS_EXTERNAL, Claim::Own);
            } else if symbol.section_number > 0 {
                let rva = locals.and_then(|locals| locals.get(at)).unwrap_or(u64::MAX);
                let placement = inputs.placements[oi][symbol.section_number as usize - 1];
                let out = &inputs.outsecs[placement.out.index()];
                let number = inputs.outsecs[placement.out.index()].number();
                if rva != u64::MAX && number != 0 && !bald_coff_types::section_family::is_dwarf(&out.name) {
                    push(name, rva - out.rva, number as i16, symbol.sym_type, class, Claim::Own);
                }
            }
        }
    }
}

// Paired thunk/IAT namespaces share one bytewise bare-name order.
// Complete eligibility checks precede every output-table write.
fn paired_imports(
    par: &bald_par::Par,
    sections: &Sections<'_>,
    table: &mut Table<'_>,
    referenced: Option<&FxHashSet<&[u8]>>,
) -> bool {
    let inputs = sections.0;
    if inputs.import_thunks.is_empty()
        || inputs.import_slots.len() != inputs.import_thunks.len()
        || table.retain.is_some()
    {
        return false;
    }
    struct Pair<'a> {
        name: &'a [u8],
        prefix: u64,
        thunk: u64,
        slot: u64,
    }
    let first = *inputs.import_thunks.values().next().unwrap();
    let first_slot = *inputs.import_slots.values().next().unwrap();
    let containing = |rva| {
        inputs.order.iter().enumerate().find_map(|(at, &id)| {
            let section = &inputs.outsecs[id.index()];
            let end = section.rva.checked_add(section.size.max(1))?;
            (section.rva <= rva && rva < end).then_some((
                at,
                section.rva,
                end,
                inputs.outsecs[id.index()].number() as i16,
            ))
        })
    };
    let (Some((text_at, text_start, text_end, text_number)), Some((slot_at, slot_start, slot_end, slot_number))) =
        (containing(first), containing(first_slot))
    else {
        return false;
    };
    for (at, start, end) in [(text_at, text_start, text_end), (slot_at, slot_start, slot_end)] {
        if inputs.order[..at].iter().any(|id| {
            let other = &inputs.outsecs[id.index()];
            other.rva.checked_add(other.size.max(1)).is_none_or(|other_end| other.rva < end && start < other_end)
        }) {
            return false;
        }
    }
    // Probe the smaller namespace. Every definition participates, including
    // input-owned names that are not emitted among the synthetic rows below.
    let reverse = inputs.definitions.len().saturating_add(inputs.absolutes.len()) <= inputs.import_thunks.len();
    if reverse {
        let collision = |name: &[u8]| {
            inputs.import_thunks.contains_key(name)
                || name.strip_prefix(b"__imp_").is_some_and(|bare| inputs.import_slots.contains_key(bare))
        };
        if inputs.definitions.entries().any(|(name, _)| collision(name))
            || inputs.absolutes.keys().any(|name| collision(name))
        {
            return false;
        }
    }
    let mut pairs = Vec::with_capacity(inputs.import_thunks.len());
    let mut prefixed = Vec::new();
    for (name, &thunk) in inputs.import_thunks {
        let name = name.as_slice();
        let Some(&slot) = inputs.import_slots.get(name) else {
            return false;
        };
        if !(text_start..text_end).contains(&thunk)
            || !(slot_start..slot_end).contains(&slot)
            || referenced.is_some_and(|set| !set.contains(name))
        {
            return false;
        }
        if !reverse {
            if inputs.definitions.contains_key(name) || inputs.absolutes.contains_key(name) {
                return false;
            }
            prefixed.clear();
            prefixed.extend_from_slice(b"__imp_");
            prefixed.extend_from_slice(name);
            if inputs.definitions.contains_key(&prefixed) || inputs.absolutes.contains_key(prefixed.as_slice()) {
                return false;
            }
        }
        if name.strip_prefix(b"__imp_").is_some_and(|bare| inputs.import_slots.contains_key(bare)) {
            return false;
        }
        let mut prefix = [0; 8];
        let len = name.len().min(8);
        prefix[..len].copy_from_slice(&name[..len]);
        pairs.push(Pair {
            name,
            prefix: u64::from_be_bytes(prefix),
            thunk: thunk - text_start,
            slot: slot - slot_start,
        });
    }
    pairs.sort_unstable_by(|a, b| a.prefix.cmp(&b.prefix).then_with(|| a.name.cmp(b.name)));
    let mut ordinary = Vec::<LinkerSymbol<'_>>::new();
    for (name, definition) in inputs.definitions.par_iter(par).filter(|(_, d)| d.source().is_none()).collect::<Vec<_>>()
    {
        let number = inputs.outsecs[definition.out.index()].number() as i16;
        let (base, number) = if number != 0 {
            (inputs.outsecs[definition.out.index()].rva, number)
        } else if let Some(found) = sections.at(definition.rva) {
            found
        } else {
            continue;
        };
        ordinary.push((Cow::Borrowed(name), definition.rva - base, number, 0));
    }
    for (&name, &value) in inputs.absolutes {
        if !inputs.definitions.contains_key(name) {
            let (value, section) = LinkerValue::classify(value, name, inputs.unresolved).fields();
            ordinary.push((Cow::Borrowed(name), value, section, 0));
        }
    }
    if let Some(referenced) = referenced {
        ordinary.retain(|(name, ..)| {
            referenced.contains(name.as_ref())
                || name
                    .strip_prefix(b"__imp_")
                    .is_some_and(|bare| referenced.contains(bare) && inputs.import_thunks.contains_key(bare))
        });
    }
    sort_linker(&mut ordinary);
    ordinary.dedup_by(|a, b| a.0 == b.0);
    let (mut normal, mut indirect, mut other) = (0, 0, 0);
    prefixed.clear();
    prefixed.extend_from_slice(b"__imp_");
    prefixed.extend_from_slice(pairs[0].name);
    while normal < pairs.len() || indirect < pairs.len() || other < ordinary.len() {
        let mut choice = None::<(u8, &[u8])>;
        if normal < pairs.len() {
            choice = Some((0, pairs[normal].name));
        }
        if indirect < pairs.len() && choice.is_none_or(|(_, name)| prefixed.as_slice() < name) {
            choice = Some((1, &prefixed));
        }
        if other < ordinary.len() && choice.is_none_or(|(_, name)| ordinary[other].0.as_ref() < name) {
            choice = Some((2, &ordinary[other].0));
        }
        match choice.unwrap().0 {
            0 => {
                let pair = &pairs[normal];
                table.push_kept(pair.name, pair.thunk, text_number, 0x20, IMAGE_SYM_CLASS_EXTERNAL);
                normal += 1;
            }
            1 => {
                table.push_kept(&prefixed, pairs[indirect].slot, slot_number, 0, IMAGE_SYM_CLASS_EXTERNAL);
                indirect += 1;
                prefixed.clear();
                if indirect < pairs.len() {
                    prefixed.extend_from_slice(b"__imp_");
                    prefixed.extend_from_slice(pairs[indirect].name);
                }
            }
            _ => {
                let (name, value, section, kind) = &ordinary[other];
                table.push_kept(name, *value, *section, *kind, IMAGE_SYM_CLASS_EXTERNAL);
                other += 1;
            }
        }
    }
    true
}

fn name_prefix(name: &[u8]) -> u128 {
    let mut prefix = [0; 16];
    let length = name.len().min(prefix.len());
    prefix[..length].copy_from_slice(&name[..length]);
    u128::from_be_bytes(prefix)
}

fn sort_linker(rows: &mut [LinkerSymbol<'_>]) {
    if rows.len() < 64 || rows.len() > u32::MAX as usize {
        rows.sort();
        return;
    }
    // Native bytes hold the numeric prefix without u128 alignment padding.
    struct Key {
        prefix: [u8; 16],
        index: u32,
    }
    let mut keys: Vec<_> = rows
        .iter()
        .enumerate()
        .map(|(index, row)| Key { prefix: name_prefix(&row.0).to_ne_bytes(), index: index as u32 })
        .collect();
    keys.sort_unstable_by(|left, right| {
        u128::from_ne_bytes(left.prefix)
            .cmp(&u128::from_ne_bytes(right.prefix))
            .then_with(|| rows[left.index as usize].cmp(&rows[right.index as usize]))
    });
    for sorted in 0..rows.len() {
        let mut original = keys[sorted].index as usize;
        while original < sorted {
            original = keys[original].index as usize;
        }
        keys[sorted].index = original as u32;
        rows.swap(sorted, original);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_unresolved_max_is_undefined() {
        let mut missing = FxHashSet::default();
        missing.insert(b"unknown".as_slice());
        assert_eq!(LinkerValue::classify(u64::MAX, b"unknown", &missing).fields(), (0, 0));
        assert_eq!(LinkerValue::classify(u64::MAX, b"abs", &missing).fields(), (u64::MAX, -1));
        assert_eq!(LinkerValue::classify(0, b"unknown", &missing).fields(), (0, -1));
    }

    #[test]
    fn suffix_strings_keep_each_original_offset() {
        let bytes = b"\0\0\0\0abc_longname1\0c_longname1\0zzzzzzzzzzz\0aaaaaaaaaaaaa\0mainCRTStartup\0";
        let (strings, offsets) = bald_test_support_par::par(|par| bald_coff_tail_merge::merge_strings(par, bytes));
        assert_eq!(strings.len(), 59);
        assert_eq!(&strings[4..16], b"zzzzzzzzzzz\0");
        assert_eq!(offsets[1], offsets[0] + 2);
    }

    use super::*;

    #[test]
    fn paired_import_stream_matches_generic_bytes_fallbacks_and_nonempty_warnings() {
        for case in 0..18 {
            let mut names: Vec<_> = (0..64).map(|i| format!("f{i}").into_bytes()).collect();
            if case == 4 {
                names[0] = b"__imp_f1".to_vec();
            }
            if case == 8 || case == 15 {
                names[0] = b"\xff\x80".to_vec();
            }
            if case == 14 {
                names[0] = b"__imp_f123".to_vec();
            }
            let warned = case == 7;
            let data_start = if warned {
                1u64 << 34
            } else if case == 6 {
                0x1000
            } else {
                0x10000
            };
            let mut thunks = FxHashMap::default();
            let mut slots = FxHashMap::default();
            for (at, name) in names.iter().enumerate() {
                thunks.insert(BString::from(name.clone()), 0x1000 + at as u64 * 16);
                slots.insert(BString::from(name.clone()), data_start + at as u64 * 8);
            }
            if case == 1 {
                let slot = slots.remove(names[0].as_slice()).unwrap();
                slots.insert(BString::from("unpaired"), slot);
            }
            if case == 5 {
                *thunks.get_mut(names[0].as_slice()).unwrap() = 0x8000;
            }
            if warned {
                *thunks.get_mut(names[0].as_slice()).unwrap() = 0x1000 + (1u64 << 32);
                *slots.get_mut(names[1].as_slice()).unwrap() = data_start + (1u64 << 32);
            }
            let text = OutputSectionId::from_usize_unchecked(0);
            let data = OutputSectionId::from_usize_unchecked(1);
            let dense_names: Vec<_> = if matches!(case, 11 | 16 | 17) {
                (0..256).map(|i| format!("native{i}").into_bytes()).collect()
            } else {
                Vec::new()
            };
            let mut groups = vec![vec![(b"__ordinary".as_slice(), Def::synthetic(0x1000, text))]];
            groups[0].extend(dense_names.iter().map(|name| (name.as_slice(), Def::from_input(0x1000, text, 0, 0))));
            let source_slot = [b"__imp_".as_slice(), names[0].as_slice()].concat();
            if case == 3 {
                groups[0].push((names[0].as_slice(), Def::synthetic(0x1000, text)));
            }
            if case == 12 || case == 16 {
                groups[0].push((names[0].as_slice(), Def::from_input(0x1000, text, 0, 0)));
            }
            if matches!(case, 13 | 14 | 17) {
                groups[0].push((source_slot.as_slice(), Def::from_input(0x1000, text, 0, 0)));
            }
            let definitions = bald_test_support_par::par(|par| NameMap::from_groups(par, &groups, |_, _| {}));
            let mut absolutes = FxHashMap::default();
            absolutes.insert(b"_absolute".as_slice(), 42);
            if case == 2 {
                absolutes.insert(names[0].as_slice(), 7);
            }
            if case == 15 {
                absolutes.insert(source_slot.as_slice(), 7);
            }
            if warned {
                absolutes.insert(b"_overflow".as_slice(), u64::MAX - 1);
            }
            let outsecs = [
                OutSec {
                    number: std::num::NonZeroU16::new(1),
                    name: if warned { b".text_warning".to_vec() } else { b".text".to_vec() },
                    chars: 0x60000020,
                    align: 16,
                    size: if warned { 1u64 << 33 } else { 1024 },
                    rva: 0x1000,
                    file_off: 0x200,
                    has_raw: true,
                    initialized_size: None,
                },
                OutSec {
                    number: std::num::NonZeroU16::new(2),
                    name: if warned { b".idata_warning".to_vec() } else { b".idata".to_vec() },
                    chars: 0xc0000040,
                    align: 8,
                    size: if warned { 1u64 << 33 } else { 512 },
                    rva: data_start,
                    file_off: 0x600,
                    has_raw: true,
                    initialized_size: None,
                },
            ];
            let all_names: Vec<_> = definitions
                .entries()
                .map(|(name, _)| name.to_vec())
                .chain(absolutes.keys().map(|name| name.to_vec()))
                .chain(thunks.keys().map(|name| name.to_vec()))
                .chain(slots.keys().map(|name| [b"__imp_".as_slice(), name.as_slice()].concat()))
                .collect();
            let order = if case == 6 { [data, text] } else { [text, data] };
            let inputs = Inputs {
                objects: &[],
                placements: &[],
                outsecs: &outsecs,
                order: &order,
                local_rvas: &Default::default(),
                definitions: &definitions,
                absolutes: &absolutes,
                unresolved: &FxHashSet::default(),
                import_slots: &slots,
                import_thunks: &thunks,
                range_thunks: &FxHashMap::default(),
                symbols: true,
                tail_merge_strings: false,
                alias_publics: &[],
                referenced_only: case == 9,
                discardable_long_names: false,
                warn_long_names: warned,
                short_names: Some(false),
                discard_locals: false,
                retain: (case == 10).then_some(&all_names[..2]),
            };
            let retain = inputs.retain.map(|names| names.iter().map(Vec::as_slice).collect());
            let mut probe = Table::new(vec![0; 4], retain.as_ref());
            let references = FxHashSet::default();
            assert_eq!(
                bald_test_support_par::par(|par| {
                    paired_imports(
                        par,
                        &Sections::new(&inputs),
                        &mut probe,
                        inputs.referenced_only.then_some(&references),
                    )
                }),
                matches!(case, 0 | 7 | 8 | 11),
                "case {case}"
            );
            let generic = Inputs { retain: inputs.retain.or(Some(&all_names)), ..inputs };
            let run = |inputs: &Inputs<'_>| {
                let mut image = bald_pe_image_buf::ImageBuf::heap(vec![0; 0x204]);
                Le::put_at::<u32>(&mut image[..], 60, 0x80u32);
                let mut warnings = Vec::new();
                bald_test_support_par::par(|par| append(par, &mut image, inputs, &mut warnings));
                (image.to_vec(), warnings)
            };
            let actual = run(&inputs);
            assert_eq!(actual, run(&generic), "case {case}");
            if warned {
                assert_eq!(actual.1.len(), 5);
            }
        }
    }

    #[test]
    fn prefix_sort_preserves_symbol_tuple_order_and_duplicate_selection() {
        let mut rows = (0..257)
            .map(|index| {
                let name = format!("__imp_common_prefix_{}", index * 37 % 113).into_bytes();
                (Cow::Owned(name), (index % 19) as u64, (index % 3) as i16, (index % 5) as u16)
            })
            .collect::<Vec<_>>();
        for name in [b"".as_slice(), b"a", b"a\0", b"a\0b", b"\x80", b"\xff", b"__imp_common_prefix_"] {
            rows.push((Cow::Borrowed(name), 0, 1, 0));
        }
        let mut expected = rows.clone();
        expected.sort();
        super::sort_linker(&mut rows);
        assert_eq!(rows, expected);
    }

    #[test]
    fn long_section_offsets_fit_the_eight_byte_header() {
        for offset in [4usize, 9_999_999, 10_000_000, u32::MAX as usize] {
            let field = long_section_name(offset);
            assert!(field.len() <= 8);
            let decoded = if field.starts_with(b"//") {
                field[2..].iter().fold(0usize, |value, byte| {
                    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
                    value * 64 + digits.iter().position(|digit| digit == byte).unwrap()
                })
            } else {
                std::str::from_utf8(&field[1..]).unwrap().parse().unwrap()
            };
            assert_eq!(decoded, offset);
        }
    }
    #[test]
    fn a_large_symbol_table_does_not_overwrite_the_long_named_section_header() {
        let name = "x".repeat(10_000_000);
        let id = OutputSectionId::from_usize_unchecked(0);
        let definitions = bald_test_support_par::par(|par| {
            NameMap::from_groups(par, &[vec![(name.as_bytes(), Def::synthetic(0x1000, id))]], |_, _| {})
        });
        // LLD places section names before symbol names. Make the first
        // section name large too, so the second header needs base-64 digits.
        let outsecs = [(1, name.as_bytes().to_vec()), (2, b".longsection".to_vec())].map(|(number, name)| OutSec {
            number: std::num::NonZeroU16::new(number),
            name,
            chars: 0x40000040,
            align: 1,
            size: 4,
            rva: 0x1000,
            file_off: 0x200,
            has_raw: true,
            initialized_size: None,
        });
        let inputs = Inputs {
            objects: &[],
            placements: &[],
            outsecs: &outsecs,
            order: &[id, OutputSectionId::from_usize_unchecked(1)],
            local_rvas: &Default::default(),
            definitions: &definitions,
            absolutes: &FxHashMap::default(),
            unresolved: &rustc_hash::FxHashSet::default(),
            import_slots: &FxHashMap::default(),
            import_thunks: &FxHashMap::default(),
            range_thunks: &FxHashMap::default(),
            symbols: true,
            tail_merge_strings: false,
            alias_publics: &[],
            referenced_only: false,
            discardable_long_names: false,
            warn_long_names: false,
            short_names: Some(false),
            discard_locals: false,
            retain: None,
        };
        let mut image = bald_pe_image_buf::ImageBuf::heap(vec![0; 0x204]);
        Le::put_at::<u32>(&mut image[..], 60, 0x80u32);
        image[0xc8..0xcc].copy_from_slice(&4u32.to_le_bytes()); // VirtualSize
        bald_test_support_par::par(|par| append(par, &mut image, &inputs, &mut Vec::new()));
        assert!(image[0xc0..0xc8].starts_with(b"//"));
        assert_eq!(&image[0xc8..0xcc], &4u32.to_le_bytes());
        let strings = 0x204 + 18;
        assert_eq!(&image[strings + 4 + name.len() + 1..strings + 4 + name.len() + 14], b".longsection\0");
    }
}
