use anyhow::{Context, Result};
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
    pub symbols: OutputSymbols<'a>,
}

/// Symbols needed after section planning. The definition and absolute-name
/// indexes in `SymbolPlan` are only needed while preparing the image.
#[derive(Default)]
pub struct OutputSymbols<'a> {
    pub directive_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub alternate_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub weak_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub blocked_anti_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub local_weak: Vec<bald_pe_weak::Alias<'a>>,
    pub coff_weak_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub ctor_list: Option<RuntimeList>,
    pub dtor_list: Option<RuntimeList>,
    pub common_place: FxHashMap<&'a [u8], u64>,
    pub common_out: Option<OutputSectionId>,
    /// Each common symbol's (offset, size) in `common_out`.
    pub common_spans: Vec<(u64, u64)>,
    /// The same symbols, for a script to place.
    pub script_commons: Vec<ScriptCommon<'a>>,
}

impl<'a> OutputSymbols<'a> {
    /// A COFF weak external takes precedence over an alternate name.
    #[inline]
    pub fn alias_target(&self, name: &[u8]) -> Option<&'a [u8]> {
        self.coff_weak_by_source.get(name).or_else(|| self.alternate_by_source.get(name)).copied()
    }

    /// Maximum number of alias edges to follow before a name must repeat.
    #[inline]
    pub fn alias_limit(&self) -> usize {
        self.coff_weak_by_source.len() + self.alternate_by_source.len()
    }

    /// Follow fallback targets in order, taking at most one step per alias.
    #[inline]
    pub fn alias_targets(&self, name: &[u8]) -> impl Iterator<Item = &'a [u8]> {
        std::iter::successors(self.alias_target(name), |name| self.alias_target(name)).take(self.alias_limit())
    }
}

pub fn plan<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    opts: &'a bald_pe_write_plan::PeOptions,
    sections: &mut SectionPlan<'a>,
    imports: &[ShortImport],
    names: bald_coff::Names<'a>,
) -> Result<SymbolPlan<'a>> {
    sections.gather_externals(par, objects, names);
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
        (&sections.placements, &sections.externals),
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
    let mut directive_aliases = bald_coff_distinct_directives::alternate_names(par, objects)?;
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
    let ctor_list = runtime_list(b".ctors", ctor, script_ctor, references_ctor_list);
    let dtor_list = runtime_list(b".dtors", dtor, script_dtor, references_dtor_list);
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
        if ctor_list.is_some() {
            directive_aliases.push((if i386 { b"__CTOR_LIST__" } else { b"___CTOR_LIST__" }, ctor));
        }
        if dtor_list.is_some() {
            directive_aliases.push((if i386 { b"__DTOR_LIST__" } else { b"___DTOR_LIST__" }, dtor));
        }
    }
    let alternate_by_source = directive_aliases.iter().copied().collect();
    Ok(SymbolPlan {
        defined,
        absolute_names,
        symbols: OutputSymbols {
            directive_aliases,
            alternate_by_source,
            weak_aliases,
            blocked_anti_aliases,
            local_weak,
            coff_weak_by_source,
            ctor_list,
            dtor_list,
            common_place,
            common_out,
            common_spans,
            script_commons,
        },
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
/// A list of constructors or destructors, between two words of the linker.
#[derive(Clone, Copy)]
pub struct RuntimeList {
    pub out: OutputSectionId,
    /// The offset of its first word, right ahead of the first entry.
    pub start: u64,
}

fn synthesize_runtime_list<'a>(
    sections: &mut SectionPlan<'a>,
    defined: &mut NameMap<'a, ()>,
    section_name: &'static [u8],
    symbol_name: &'static [u8],
    width: u64,
) -> RuntimeList {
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
        let extent = sections.outsecs[source].extent();
        let target = &mut sections.outsecs[index.index()];
        let base = target.append_section(extent).expect("the lists fit");
        target.has_raw = true;
        target.initialized_size = None;
        for placements in &mut sections.placements {
            for placement in placements.each_mut() {
                if !placement.dropped() && placement.out.index() == source {
                    placement.out = index;
                    placement.off += base;
                }
            }
        }
        sections.outsecs[source].size = 0;
        sections.outsecs[source].has_raw = false;
    }
    // Up by a multiple of the alignment, so that every entry stays aligned.
    let output = &mut sections.outsecs[index.index()];
    output.align = output.align.max(width);
    let first = output.align;
    output.size += first + width;
    for object_placements in &mut sections.placements {
        for placement in object_placements.each_mut() {
            if !placement.dropped() && placement.out == index {
                placement.off += first;
            }
        }
    }
    let output = &mut sections.outsecs[index.index()];
    output.chars |= IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
    output.has_raw = true;
    output.initialized_size = None;
    defined.insert(symbol_name, ());
    RuntimeList { out: index, start: first - width }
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
    /// Its section and offset there, if a script gave it another than `common_out`.
    pub elsewhere: Option<(OutputSectionId, u64)>,
}
impl ScriptCommon<'_> {
    pub fn section(&self, common_out: Option<OutputSectionId>) -> Option<OutputSectionId> {
        self.elsewhere.map(|(out, _)| out).or(common_out)
    }
}

/// Each common symbol's largest copy, and the first object that has it.
fn common_owners<'a>(objects: &'a [CoffObject<'a>]) -> FxHashMap<&'a [u8], (usize, usize)> {
    let mut owners: FxHashMap<&[u8], (usize, usize)> = FxHashMap::default();
    for (index, object) in objects.iter().enumerate() {
        for symbol in object.symbols.iter() {
            let Some(size) = symbol.common_size() else { continue };
            let owner = owners.entry(object.symbol_name(&symbol)).or_insert((size as usize, index));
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
        bald_pe_common_chunks::collect(par, objects, &sections.externals, alignment, strict_absolutes)?
    } else {
        // As in GNU ld, an absolute definition replaces a common too.
        let defined = |name: &[u8]| defined.contains_key(name) || absolutes.contains(name);
        bald_pe_common_chunks::gnu(objects, defined, alignment)
    };
    let owners = script.map(|_| common_owners(objects)).unwrap_or_default();
    // Where the script puts each: with the file that has its largest copy.
    let homes = script.map(|script| {
        // An output whose ONLY_IF_RO or ONLY_IF_RW failed takes none.
        let gone = |command: usize| {
            script.commands()[command].output().is_some()
                && sections.script_outputs.get(command).is_some_and(Option::is_none)
        };
        let homes = bald_script_claim::CommonHomes::new(script, &gone);
        let mut known = FxHashMap::default();
        let home = |&(name, ..): &bald_pe_common_chunks::Chunk<'_>| {
            let owner = owners.get(name)?.1;
            let object = &objects[owner];
            *known.entry(owner).or_insert_with(|| homes.of(object.origin.source(&object.name)))
        };
        let homes: Vec<_> = commons.iter().map(home).collect();
        let mut kept = homes.iter().map(|home| !matches!(home, Some(Place::Discard)));
        commons.retain(|_| kept.next().unwrap());
        homes.into_iter().filter(|home| !matches!(home, Some(Place::Discard))).collect::<Vec<_>>()
    });
    if commons.is_empty() {
        return Ok(CommonLayout::default());
    }
    let alignments = common_alignments(objects);
    // lld-link aligns only a live DefinedCommon; a copy another definition
    // replaced keeps its own alignment.
    for (name, _, align, _) in commons.iter_mut().filter(|common| common.3) {
        if let Some(&minimum) = alignments.get(name) {
            *align = (*align).max(minimum);
        }
    }

    let mut open = |scripted: Option<&'a [u8]>| {
        let index = output_section::<false>(sections, scripted.unwrap_or(b".bss"), 1);
        let output = &mut sections.outsecs[index.index()];
        output.chars |= IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
        // Commons take no room in the file after initialized data either, unless a
        // script gives them a place among it.
        if output.has_raw && scripted.is_none() {
            output.initialized_size = Some(output.raw_size());
        }
        if output.chars & (IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_CNT_CODE) == 0 {
            output.chars |= IMAGE_SCN_CNT_UNINITIALIZED_DATA;
        }
        index
    };
    let place = |at: usize| match homes.as_ref().and_then(|homes| homes[at]) {
        Some(Place::Into { name, .. }) => Some(name),
        Some(Place::Discard) | None => None,
    };
    let main = open(place(0));
    let outs: Option<Vec<_>> = homes.as_ref().map(|homes| (0..homes.len()).map(|at| open(place(at))).collect());
    let mut placements = FxHashMap::default();
    let mut spans = Vec::with_capacity(commons.len());
    let mut script_commons = Vec::new();
    for (at, &(name, size, align, active)) in commons.iter().enumerate() {
        let out = outs.as_ref().map_or(main, |outs| outs[at]);
        let output = &mut sections.outsecs[out.index()];
        let offset = output.append(align, size).context("common symbols overflow u64")?;
        if active {
            defined.insert(name, ());
            // Without a script there are no owners, and so nothing to place.
            if let Some(&(_, object)) = owners.get(name) {
                let elsewhere = (out != main).then_some((out, offset));
                script_commons.push(ScriptCommon { name, size, align, object, elsewhere });
            }
        }
        if out == main {
            if active {
                placements.insert(name, offset);
            }
            spans.push((offset, size));
        }
    }
    Ok((placements, Some(main), spans, script_commons))
}

/// GNU tools record a common symbol's alignment as `-aligncomm:"name",log2`.
pub fn common_alignments<'a>(objects: &'a [CoffObject<'a>]) -> FxHashMap<&'a [u8], u64> {
    let mut alignments = FxHashMap::default();
    for object in objects {
        for value in object.directive_values(bald_coff_directive_option::DirectiveOption::AlignComm) {
            // GNU ld warned of what it cannot parse; lld-link refused it.
            let Some((name, align)) = bald_coff_directive_option::accepted_common_alignment(value) else { continue };
            let entry = alignments.entry(name).or_insert(align);
            *entry = (*entry).max(align);
        }
    }
    alignments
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
    symbols: &OutputSymbols<'_>,
    placements: &[bald_pe_placements::Placements],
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
