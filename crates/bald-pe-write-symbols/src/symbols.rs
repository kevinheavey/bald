use anyhow::{Result, bail};
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_READ,
    IMAGE_SCN_MEM_WRITE,
};
use bald_pe_names::names::NameMap;
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::{CommonAlignment, OutputSectionId};
use bald_script_sections::Place;
use rustc_hash::{FxHashMap, FxHashSet};
pub struct SymbolPlan<'a> {
    pub defined: NameMap<'a, ()>,
    pub absolute_names: FxHashSet<&'a [u8]>,
    pub directive_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub alternate_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub weak_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub blocked_anti_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub local_weak: Vec<bald_pe_weak::Alias<'a>>,
    pub coff_weak_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub ctor_list_out: Option<OutputSectionId>,
    pub dtor_list_out: Option<OutputSectionId>,
    pub common_place: FxHashMap<&'a [u8], u64>,
    pub common_out: Option<OutputSectionId>,
    /// Each common symbol's (offset, size) in `common_out`.
    pub common_spans: Vec<(u64, u64)>,
    pub script_commons: Vec<ScriptCommon<'a>>,
}

pub fn plan<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    opts: &'a bald_pe_write_plan::PeOptions,
    sections: &mut SectionPlan<'a>,
    imports: &[ShortImport],
    names: bald_coff::Names<'a>,
) -> Result<SymbolPlan<'a>> {
    let script = opts.script_sections.as_ref();
    let stdcall = opts.stdcall;
    let gnu_ld = opts.gnu_ld;
    let prefer_nonzero_weak = opts.prefer_nonzero_weak();
    let bald_pe_symbol_declarations::Definitions {
        mut defined,
        ctor: references_ctor_list,
        dtor: references_dtor_list,
        absolutes: absolute_names,
        header_refs,
        kinds,
    } = bald_pe_symbol_declarations::collect(
        par,
        objects,
        &sections.placements,
        |oi, si, name| sections.comdats[oi][si].is_some_and(|role| role.replaces_name(name)),
        opts.mingw_symbols(),
        !opts.lld_link,
        opts.leading_underscore(),
        names,
    );
    // GNU/MinGW runtime lists need sentinels even when empty; i386 uses decorated 4-byte lists.
    let i386 = objects.iter().any(|object| object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386);
    let (ctor, dtor): (&'static [u8], &'static [u8]) =
        if i386 { (b"___CTOR_LIST__", b"___DTOR_LIST__") } else { (b"__CTOR_LIST__", b"__DTOR_LIST__") };
    let mut script_ctor = false;
    let mut script_dtor = false;
    if let Some(script) = script {
        for command in script.commands() {
            match command {
                bald_script_sections::Command::Assign(a) if !a.is_dot() && !a.provide => {
                    defined.insert(a.name.as_bytes(), ());
                }
                bald_script_sections::Command::Output(output) => {
                    for body in &output.body {
                        if let bald_script_sections::SecCommand::Assign(a) = body {
                            let name = a.name.as_bytes();
                            // Even PROVIDE inside an output section supplies its own list.
                            script_ctor |= name == ctor;
                            script_dtor |= name == dtor;
                            if !a.is_dot() && !a.provide {
                                defined.insert(name, ());
                            }
                        }
                    }
                }
                bald_script_sections::Command::Assign(_)
                | bald_script_sections::Command::Discard(_)
                | bald_script_sections::Command::Assert(..) => {}
            }
        }
    }
    let mut directive_aliases = bald_coff::alternate_names(objects)?;
    let mut choices = bald_pe_weak::Selection::for_link(gnu_ld, prefer_nonzero_weak, opts.msvc_weak);
    if kinds.weak {
        choices.add_objects::<true>(par, objects, prefer_nonzero_weak, imports)?;
    }
    let width = if i386 { 4 } else { 8 };
    // MinGW's lists precede libgcc's .bss fallbacks. With a custom GNU
    // script, synthesize a missing list only if something references it.
    let default_lists = !gnu_ld || opts.gnu_default_layout();
    let mut runtime_list = |section, name, scripted: bool, referenced: bool| {
        if opts.mingw_symbols() && !scripted && (default_lists || referenced) {
            Some(synthesize_runtime_list(sections, &mut defined, section, name, width))
        } else {
            None
        }
    };
    let ctor_list_out = runtime_list(b".ctors", ctor, script_ctor, references_ctor_list);
    let dtor_list_out = runtime_list(b".dtors", dtor, script_dtor, references_dtor_list);
    let (common_place, common_out, common_spans, script_commons) = if kinds.common {
        allocate_commons(
            par,
            objects,
            sections,
            &mut defined,
            script,
            stdcall.common_alignment(),
            !gnu_ld,
            opts.strict_absolutes,
            &absolute_names,
        )?
    } else {
        Default::default()
    };
    let mut blocked_anti_aliases = Vec::new();
    if !gnu_ld {
        let imported = std::cell::OnceCell::new();
        // A data import defines only its `__imp_` name.
        let imported_names = || {
            imports
                .iter()
                .flat_map(|i| {
                    [
                        Some([b"__imp_", i.name.as_slice()].concat()),
                        (i.import_type == bald_coff_archive::IMPORT_TYPE_CODE).then(|| i.name.to_vec()),
                    ]
                })
                .flatten()
                .collect::<FxHashSet<Vec<u8>>>()
        };
        let resolved = |name: &[u8]| {
            defined.contains_key(name)
                || absolute_names.contains(name)
                || name == b"__ImageBase"
                || imported.get_or_init(imported_names).contains(name)
        };
        choices.ec_alternates(objects, &directive_aliases, resolved);
        choices.stop_anti_chains_and_report(&mut directive_aliases, resolved, |name, target| {
            blocked_anti_aliases.push((name, target))
        });
        // An import library defines its names, so no alias of one applies.
        if !directive_aliases.is_empty() && !imports.is_empty() {
            let imported = imported.get_or_init(imported_names);
            directive_aliases.retain(|&(from, _)| !imported.contains(from));
        }
    }
    let weak_aliases = choices.ordered;
    let local_weak = choices.local;
    let mut coff_weak_by_source = choices.names;
    for (name, function) in bald_pe_arm64ec_aliases::x64_aliases(objects) {
        coff_weak_by_source.entry(name).or_insert(function);
    }
    if header_refs & 1 != 0 {
        directive_aliases.push((b"__image_base__", b"__ImageBase"));
    }
    if i386 || header_refs & 2 != 0 {
        directive_aliases.push((b"___ImageBase", b"__ImageBase"));
    }
    // BFD supplies both C-prefix spellings of the runtime lists.
    if !stdcall.msvc {
        if ctor_list_out.is_some() {
            directive_aliases.push((if i386 { b"__CTOR_LIST__" } else { b"___CTOR_LIST__" }, ctor));
        }
        if dtor_list_out.is_some() {
            directive_aliases.push((if i386 { b"__DTOR_LIST__" } else { b"___DTOR_LIST__" }, dtor));
        }
    }
    let alternate_by_source = directive_aliases.iter().copied().collect();
    Ok(SymbolPlan {
        defined,
        absolute_names,
        directive_aliases,
        alternate_by_source,
        weak_aliases,
        blocked_anti_aliases,
        local_weak,
        coff_weak_by_source,
        ctor_list_out,
        dtor_list_out,
        common_place,
        common_out,
        common_spans,
        script_commons,
    })
}
/// An IMPORT_OBJECT_CONST member (a `.def` file's `CONSTANT` export)
/// defines its bare name as the address slot, like `__imp_` (lld-link's
/// DefinedImportData for both): the bare name of each such import nothing
/// else defines is an alias of its `__imp_` name. Such members are rare,
/// and these few names live as long as the link.
pub fn constant_import_aliases<'a>(
    imports: &[ShortImport],
    defined: &NameMap<'a, ()>,
    alternate_by_source: &mut FxHashMap<&'a [u8], &'a [u8]>,
) {
    for import in imports {
        if import.import_type != bald_coff_archive::IMPORT_TYPE_CONST || defined.contains_key(import.name.as_slice()) {
            continue;
        }
        let name: &'a [u8] = Box::leak(import.name.as_slice().into());
        let slot: &'a [u8] = Box::leak([b"__imp_", name].concat().into_boxed_slice());
        alternate_by_source.insert(name, slot);
    }
}
fn synthesize_runtime_list<'a>(
    sections: &mut SectionPlan<'a>,
    defined: &mut NameMap<'a, ()>,
    section_name: &'static [u8],
    symbol_name: &'static [u8],
    width: u64,
) -> OutputSectionId {
    // As in GNU ld's script, the linker's list takes precedence over an
    // input's definition (libgcc's `_ctors.o` defines one in `.bss`).
    let index = output_section::<true>(sections, section_name, width);
    // Referencing GNU's list symbol requests a single sentinel-terminated
    // array. Coalesce its input variants explicitly, rather than synthesizing
    // an empty canonical array alongside the actual read-only contributions.
    for source in 0..sections.outsecs.len() {
        if source == index.index() || sections.outsecs[source].name != section_name {
            continue;
        }
        let source_size = sections.outsecs[source].size;
        if source_size == 0 {
            continue;
        }
        let source_align = sections.outsecs[source].align;
        let target = &mut sections.outsecs[index.index()];
        let base = align_up(target.size, source_align);
        target.size = base + source_size;
        target.align = target.align.max(source_align);
        target.has_raw = true;
        target.initialized_size = None;
        for placements in &mut sections.placements {
            for placement in placements {
                if !placement.dropped() && placement.out.index() == source {
                    placement.out = index;
                    placement.off += base;
                }
            }
        }
        sections.outsecs[source].size = 0;
        sections.outsecs[source].has_raw = false;
    }
    for object_placements in &mut sections.placements {
        for placement in object_placements {
            if !placement.dropped() && placement.out == index {
                placement.off += width;
            }
        }
    }
    let output = &mut sections.outsecs[index.index()];
    output.size += 2 * width;
    output.align = output.align.max(width);
    output.chars |= IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
    output.has_raw = true;
    output.initialized_size = None;
    defined.insert(symbol_name, ());
    index
}

/// Each common symbol's `.bss` offset, that section when any exist, and
/// each one's (offset, size) there, with what a script places them by.
type CommonLayout<'a> = (FxHashMap<&'a [u8], u64>, Option<OutputSectionId>, Vec<(u64, u64)>, Vec<ScriptCommon<'a>>);

/// A common symbol as a script's `*(COMMON)` sees it.
pub struct ScriptCommon<'a> {
    pub name: &'a [u8],
    pub size: u64,
    pub align: u64,
    /// The object whose `COMMON` section holds it: the first with the largest size.
    pub object: usize,
}

/// Each common symbol's largest copy, and the first object that has it.
fn common_owners<'a>(objects: &'a [CoffObject<'a>]) -> FxHashMap<&'a [u8], (usize, usize)> {
    let mut owners: FxHashMap<&[u8], (usize, usize)> = FxHashMap::default();
    for (index, object) in objects.iter().enumerate() {
        for symbol in &object.symbols {
            let Some(size) = symbol.common_size() else { continue };
            let owner = owners.entry(object.symbol_name(symbol)).or_insert((size as usize, index));
            if size as usize > owner.0 {
                *owner = (size as usize, index);
            }
        }
    }
    owners
}

#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the planning inputs")]
fn allocate_commons<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    sections: &mut SectionPlan<'a>,
    defined: &mut NameMap<'a, ()>,
    script: Option<&'a bald_script_sections::Sections>,
    alignment: CommonAlignment,
    keep_history: bool,
    strict_absolutes: bool,
    absolutes: &FxHashSet<&[u8]>,
) -> Result<CommonLayout<'a>> {
    let mut commons = if keep_history {
        bald_pe_common_chunks::collect(par, objects, &sections.placements, alignment, strict_absolutes)?
    } else {
        // As in GNU ld, an absolute definition replaces a common too.
        let defined = |name: &[u8]| defined.contains_key(name) || absolutes.contains(name);
        bald_pe_common_chunks::gnu(objects, defined, alignment)
    };
    let owners = script.map(|_| common_owners(objects)).unwrap_or_default();
    let common_place = match script {
        Some(script) => scripted_place(objects, script, &commons, &owners)?,
        None => None,
    };
    let common_name = match common_place {
        Some(Place::Discard) => return Ok(CommonLayout::default()),
        Some(Place::Into { name, .. }) => name,
        None => b".bss",
    };
    if commons.is_empty() {
        return Ok(CommonLayout::default());
    }
    let alignments = common_alignments(objects)?;
    // lld-link aligns only a live DefinedCommon; a copy another definition
    // replaced keeps its own alignment.
    for (name, _, align, _) in commons.iter_mut().filter(|common| common.3) {
        if let Some(&minimum) = alignments.get(name) {
            *align = (*align).max(minimum);
        }
    }

    let index = output_section::<false>(sections, common_name, 1);
    let output = &mut sections.outsecs[index.index()];
    output.chars |= IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
    // Commons take no room in the file after initialized data either, unless a
    // script gives them a place among it.
    if output.has_raw && common_place.is_none() {
        output.initialized_size = Some(output.raw_size());
    }
    if output.chars & (IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_CODE) == 0 {
        output.chars |= IMAGE_SCN_CNT_UNINITIALIZED_DATA;
    }
    let mut placements = FxHashMap::default();
    let mut spans = Vec::with_capacity(commons.len());
    for &(name, size, align, active) in &commons {
        let offset = align_up(output.size, align);
        if active {
            placements.insert(name, offset);
            defined.insert(name, ());
        }
        spans.push((offset, size));
        output.size = offset + size;
        output.align = output.align.max(align);
    }
    // Without a script there are no owners, and so nothing to place.
    let script_commons = (commons.iter().filter(|common| common.3))
        .filter_map(|&(name, size, align, _)| Some(ScriptCommon { name, size, align, object: owners.get(name)?.1 }))
        .collect();
    Ok((placements, Some(index), spans, script_commons))
}

/// Where a script puts the common symbols, each of which goes with the file
/// that has the largest copy of it. An image keeps them all in one section.
fn scripted_place<'a>(
    objects: &'a [CoffObject<'a>],
    script: &'a bald_script_sections::Sections,
    commons: &[bald_pe_common_chunks::Chunk<'a>],
    owners: &FxHashMap<&[u8], (usize, usize)>,
) -> Result<Option<Place<'a>>> {
    use bald_script_claim::Claim as _;
    let mut found: Option<(&[u8], Option<Place<'_>>)> = None;
    for &(name, ..) in commons {
        let Some(object) = owners.get(name).map(|owner| &objects[owner.1]) else { continue };
        let place = script.common_place_for(Some(object.origin.source(&object.name)));
        let output = |place: Option<Place<'a>>| match place {
            Some(Place::Into { name, .. }) => Some(name),
            Some(Place::Discard) => None,
            None => Some(b".bss".as_slice()),
        };
        match found {
            Some((first, other)) if output(other) != output(place) => bail!(
                "the linker script puts the common symbols `{}` and `{}` in different output sections, \
                 which is not supported for PE; compile with -fno-common",
                String::from_utf8_lossy(first),
                String::from_utf8_lossy(name)
            ),
            Some(_) => {}
            None => found = Some((name, place)),
        }
    }
    Ok(found.and_then(|(_, place)| place))
}

/// GNU tools record a common symbol's alignment as `-aligncomm:"name",log2`.
pub fn common_alignments<'a>(objects: &'a [CoffObject<'a>]) -> Result<FxHashMap<&'a [u8], u64>> {
    let mut alignments = FxHashMap::default();
    for object in objects {
        for value in object.directive_values(bald_coff_directive_option::DirectiveOption::AlignComm) {
            let parsed = common_alignment(value);
            let Some((name, align)) = parsed else {
                bail!("{}: invalid /ALIGNCOMM value `{}`", object.name, String::from_utf8_lossy(value));
            };
            let entry = alignments.entry(name).or_insert(align);
            *entry = (*entry).max(align);
        }
    }
    Ok(alignments)
}

/// Looks up `name`, creating an empty output section if it does not exist.
fn output_section<'a, const HAS_RAW: bool>(
    sections: &mut SectionPlan<'a>,
    name: &'a [u8],
    align: u64,
) -> OutputSectionId {
    if let Some(&index) = sections.out_index.get(name) {
        return index;
    }
    let data = if HAS_RAW { IMAGE_SCN_CNT_INITIALIZED_DATA } else { IMAGE_SCN_CNT_UNINITIALIZED_DATA };
    let index = OutputSectionId::from_usize_unchecked(sections.outsecs.len());
    sections.outsecs.push(OutSec::unplaced(name, data | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE, align, 0, HAS_RAW));
    sections.out_index.insert(name, index);
    index
}

/// The same exact directive policy is used by scoped incremental proofs.
pub fn common_alignment(value: &[u8]) -> Option<(&[u8], u64)> {
    value.iter().rposition(|&byte| byte == b',').and_then(|comma| {
        let name = &value[..comma];
        let name = name.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(name);
        let log2: u32 = std::str::from_utf8(&value[comma + 1..]).ok()?.parse().ok()?;
        (!name.is_empty() && log2 < 32).then(|| (name, 1u64 << log2))
    })
}

/// A loaded import member defines both X and its __imp_X address slot.
/// Either spelling conflicting with a regular definition is a duplicate.
pub(crate) fn check_import_duplicates(
    imports: &[ShortImport],
    defined: &NameMap<'_, ()>,
    gnu_direct: bool,
    live: impl Fn(&[u8]) -> bool,
) -> Result<()> {
    let mut slot = Vec::new();
    for import in imports {
        if !live(&import.name) {
            continue;
        }
        slot.clear();
        slot.extend_from_slice(b"__imp_");
        slot.extend_from_slice(&import.name);
        if !((import.import_type == bald_coff_archive::IMPORT_TYPE_DATA
            || !defined.contains_key(import.name.as_slice())
            || gnu_direct && import.direct_dll)
            && !defined.contains_key(slot.as_slice()))
        {
            return Err(bald_error::resolution(format!(
                "duplicate symbol: {} is defined by an object and an import library",
                String::from_utf8_lossy(&import.name)
            )));
        }
    }
    Ok(())
}
pub fn export_roots<'a>(exports: &'a [bald_pe_export_request::ExportRequest], entry: &'a str) -> Vec<&'a [u8]> {
    exports
        .iter()
        .filter_map(|r| (!r.is_forwarder()).then_some(r.target_name().as_slice()))
        .chain([entry.as_bytes()])
        .collect()
}
pub fn check_duplicate_weak(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    symbols: &SymbolPlan<'_>,
    placements: &[Vec<bald_pe_write_plan::Placement>],
    warn: bool,
    msvc_weak: bool,
) -> Result<Vec<bald_pe_warning::Warning>> {
    if symbols.weak_aliases.is_empty() {
        return Ok(Vec::new());
    }
    // A strong definition settles the name when symbols resolve, before
    // /OPT:REF can collect it, as in lld-link.
    let duplicates =
        bald_pe_weak::duplicates::definitions(par, objects, msvc_weak, |oi, si| !placements[oi][si].discarded());
    if let Some(first) = duplicates.first().filter(|_| !warn) {
        anyhow::bail!("{first}");
    }
    Ok(duplicates)
}
