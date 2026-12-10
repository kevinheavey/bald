use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_pe_comdat::Comdat;
use bald_pe_export_request::ExportRequest;
use bald_pe_write_plan::collect_forced_symbols;
use bald_pe_write_types::InputSectionRef;
use bstr::ByteSlice;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, Debug)]
pub struct GcOptions<'a> {
    pub script_sections: Option<&'a bald_script_sections::Sections>,
    pub command_absolute_values: &'a [u64],
    pub entry: &'a str,
    pub gnu_ld: bool,
    pub i386: bool,
    pub prefer_nonzero_weak: bool,
    pub msvc_weak: bool,
    pub retain_mingw_personalities: bool,
    /// Parsed exports with targets resolved to COFF spellings.
    pub exports: &'a [ExportRequest],
    pub export_all: bool,
    pub filter: bald_pe_auto_export::filter::AutoExportFilter<'a>,
    pub imports: &'a [ShortImport],
    /// The name table the objects' name IDs refer to, if any.
    pub names: bald_coff::Names<'a>,
}

/// A definition's input identity survives GC; ICF supplies candidate IDs later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Section(InputSectionRef, u32),
    Absolute(u64),
    Common,
    Alternatives(usize),
}

impl Definition {
    fn section(self) -> Option<InputSectionRef> {
        match self {
            Self::Section(input, _) => Some(input),
            Self::Absolute(_) | Self::Common | Self::Alternatives(_) => None,
        }
    }
}

pub struct Definitions<'a> {
    /// Definitions by name ID, with their names, given the link's table;
    /// `names` then holds only names that table lacks.
    by_id: Vec<Option<(&'a [u8], Definition)>>,
    names: bald_pe_names::names::NameMap<'a, Definition>,
    alternatives: Vec<Vec<Definition>>,
}
/// Each object's definitions in symbol order, with name IDs where known.
type Groups<'a> = [Vec<(&'a [u8], Option<u32>, Definition)>];

impl<'a> Definitions<'a> {
    fn from_groups(groups: &Groups<'a>, table: bald_coff::Names<'_>) -> Self {
        let alternatives = std::sync::Mutex::new(Vec::<Vec<Definition>>::new());
        let merge = |old: &mut Definition, new: Definition| {
            if *old == new {
                return;
            }
            // Each name merges in input order. Keep only conflicting
            // histories: GC prefers the first section, whereas ICF prefers
            // the first surviving section or absolute, ignoring commons.
            let mut alternatives = alternatives.lock().unwrap();
            if let Definition::Alternatives(index) = *old {
                alternatives[index].push(new);
            } else {
                let index = alternatives.len();
                alternatives.push(vec![*old, new]);
                *old = Definition::Alternatives(index);
            }
        };
        let mut by_id = vec![None; table.map_or(0, |table| table.count())];
        let named: Vec<Vec<_>> = groups
            .iter()
            .map(|group| {
                let mut named = Vec::new();
                for &(name, id, definition) in group {
                    let id = table.and_then(|table| id.map(|id| id as usize).or_else(|| table.lookup(name)));
                    match id.and_then(|id| by_id.get_mut(id)) {
                        Some(Some((_, old))) => merge(old, definition),
                        Some(slot) => *slot = Some((name, definition)),
                        None => named.push((name, definition)),
                    }
                }
                named
            })
            .collect();
        let names = bald_pe_names::names::NameMap::from_groups(&named, merge);
        Self { by_id, names, alternatives: alternatives.into_inner().unwrap() }
    }

    /// `name`'s definition, given the table the IDs are of.
    fn get(&self, name: &[u8], table: bald_coff::Names<'_>) -> Option<&Definition> {
        match table.and_then(|table| table.lookup(name)) {
            Some(id) => self.by_id.get(id)?.as_ref().map(|(_, definition)| definition),
            None => self.names.get(name),
        }
    }
    fn insert_if_absent(&mut self, name: &'a [u8], definition: Definition, table: bald_coff::Names<'_>) {
        match table.and_then(|table| table.lookup(name)).and_then(|id| self.by_id.get_mut(id)) {
            Some(slot) => _ = slot.get_or_insert((name, definition)),
            None => self.names.insert_if_absent(name, definition),
        }
    }
    fn remove(&mut self, name: &[u8], table: bald_coff::Names<'_>) {
        match table.and_then(|table| table.lookup(name)).and_then(|id| self.by_id.get_mut(id)) {
            Some(slot) => *slot = None,
            None => _ = self.names.remove(name),
        }
    }
    fn values(&self) -> impl Iterator<Item = &Definition> {
        self.by_id.iter().flatten().map(|(_, definition)| definition).chain(self.names.values())
    }

    fn candidates<'s>(&'s self, definition: &'s Definition) -> &'s [Definition] {
        match definition {
            Definition::Alternatives(index) => &self.alternatives[*index],
            Definition::Section(..) | Definition::Absolute(_) | Definition::Common => std::slice::from_ref(definition),
        }
    }

    fn section(&self, definition: &Definition) -> Option<InputSectionRef> {
        self.candidates(definition).iter().find_map(|definition| definition.section())
    }

    pub fn into_icf<T: Copy + Send + Sync>(
        self,
        kept: &[Vec<bool>],
        map: impl Fn(Definition) -> T + Sync,
    ) -> bald_pe_names::names::NameMap<'a, T> {
        let Self { by_id, names, alternatives } = self;
        let icf = |definition: Definition| {
            let candidates = match &definition {
                Definition::Alternatives(index) => alternatives[*index].as_slice(),
                Definition::Section(..) | Definition::Absolute(_) | Definition::Common => {
                    std::slice::from_ref(&definition)
                }
            };
            Self::first_live(candidates, kept).map(&map)
        };
        if by_id.is_empty() {
            return names.filter_map(icf);
        }
        let named = by_id.into_iter().flatten().chain(names.entries().map(|(name, &definition)| (name, definition)));
        let pairs = named.filter_map(|(name, definition)| Some((name, icf(definition)?))).collect();
        bald_pe_names::names::NameMap::from_groups(&[pairs], |_, _| {})
    }

    #[cfg(test)]
    fn icf(&self, name: &[u8], kept: &[Vec<bool>]) -> Option<Definition> {
        Self::first_live(self.candidates(self.get(name, None)?), kept)
    }

    fn first_live(candidates: &[Definition], kept: &[Vec<bool>]) -> Option<Definition> {
        candidates
            .iter()
            .copied()
            .find(|definition| match definition {
                Definition::Section(input, _) => kept[input.object().index()][input.section().index()],
                Definition::Absolute(_) | Definition::Common | Definition::Alternatives(_) => false,
            })
            .or_else(|| candidates.iter().copied().find(|definition| matches!(definition, Definition::Absolute(_))))
    }
}

#[cfg(test)]
fn retain_reachable<'a>(
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat>>],
    kept: &mut [Vec<bool>],
    options: GcOptions<'_>,
    phase: &mut dyn FnMut(&str),
) -> Result<Definitions<'a>> {
    retain_reachable_reusing(objects, roles, kept, options, phase, None)
}
pub fn retain_reachable_reusing<'a>(
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat>>],
    kept: &mut [Vec<bool>],
    options: GcOptions<'_>,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<Definitions<'a>> {
    // COMDAT selection propagates winners to associative metadata too.
    // Debug records must never keep code or data alive through their
    // relocations. Kept DWARF stays as selected, as GNU ld keeps debug
    // sections whatever it collects.
    let mut dwarf = Vec::new();
    for (oi, (object, selected)) in objects.iter().zip(kept.iter_mut()).enumerate() {
        for (index, selected) in selected.iter_mut().enumerate() {
            if *selected && object.is_kept_dwarf(index) {
                dwarf.push(InputSectionRef::from_indices_unchecked(oi, index));
            }
            *selected &= !object.is_droppable_section(index);
        }
    }
    let scanned: Vec<Result<_>> = objects
        .par_iter()
        .enumerate()
        .map(|(oi, object)| {
            let ids = options.names.and_then(|names| object.name_ids(names.table()));
            let id = |index: usize| ids.and_then(|ids| ids.get(index)).copied().filter(|&id| id != u32::MAX);
            let mut definitions = Vec::new();
            let mut weak = Vec::new();
            let mut section_names = Vec::new();
            for (index, symbol) in object.symbols.iter().enumerate() {
                if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                    let name = object.symbol_name(symbol);
                    if symbol.section_number > 0 {
                        let si = symbol.section_number as usize - 1;
                        if *kept[oi].get(si).context("COFF definition names a missing input section")?
                            && !roles[oi][si].is_some_and(|role| role.replaces_name(name))
                        {
                            definitions.push((
                                name,
                                id(index),
                                Definition::Section(InputSectionRef::from_indices_unchecked(oi, si), symbol.value),
                            ));
                        }
                    } else if symbol.section_number < 0 || symbol.value != 0 {
                        // Absolute/common definitions stop an alternate-name chain.
                        definitions.push((
                            name,
                            id(index),
                            if symbol.section_number == -1 {
                                Definition::Absolute(
                                    if oi == 0 && bald_coff_types::SyntheticObject::Defsym.is(&object.name) {
                                        options
                                            .command_absolute_values
                                            .get(index)
                                            .copied()
                                            .unwrap_or(u64::from(symbol.value))
                                    } else {
                                        u64::from(symbol.value)
                                    },
                                )
                            } else {
                                Definition::Common
                            },
                        ));
                    }
                } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    && let Some(alias) = bald_pe_weak::Alias::at(object, oi, index)?
                {
                    weak.push(alias);
                } else if symbol.storage_class == IMAGE_SYM_CLASS_SECTION && symbol.section_number == 0 {
                    section_names.push(bald_pe_write_plan::canonical(object.symbol_name(symbol)));
                }
            }
            Ok((definitions, weak, section_names))
        })
        .collect();
    let mut definition_groups = Vec::with_capacity(objects.len());
    let mut choices = bald_pe_weak::Selection::for_link(options.gnu_ld, options.prefer_nonzero_weak, options.msvc_weak);
    let mut section_groups = FxHashMap::default();
    for scanned in scanned {
        let (definitions, aliases, section_names) = scanned?;
        for name in section_names {
            section_groups.entry(name).or_insert_with(Vec::new);
        }
        definition_groups.push(definitions);
        for alias in aliases {
            choices.insert_imported::<false>(objects, alias, options.prefer_nonzero_weak, Some(options.imports));
        }
    }
    if !options.gnu_ld {
        let resolved = std::cell::OnceCell::new();
        choices.stop_anti_chains(&mut Vec::new(), |name| {
            name == b"__ImageBase"
                || resolved
                    .get_or_init(|| {
                        let mut names: FxHashSet<Vec<u8>> =
                            definition_groups.iter().flatten().map(|(name, ..)| name.to_vec()).collect();
                        for import in options.imports {
                            names.insert([b"__imp_", import.name.as_slice()].concat());
                            if import.import_type == bald_coff_archive::IMPORT_TYPE_CODE {
                                names.insert(import.name.to_vec());
                            }
                        }
                        names
                    })
                    .contains(name)
        });
    }
    let weak = choices.names;
    let mut local_weak = Vec::new();
    for alias in choices.local {
        let fallback = &objects[alias.object].symbols[alias.target.index()];
        if fallback.section_number > 0 && fallback.storage_class != IMAGE_SYM_CLASS_EXTERNAL {
            let si = fallback.section_number as usize - 1;
            if kept[alias.object].get(si) == Some(&true) {
                local_weak.push((
                    alias.name,
                    Definition::Section(InputSectionRef::from_indices_unchecked(alias.object, si), fallback.value),
                ));
            }
        }
    }
    let mut definitions = Definitions::from_groups(&definition_groups, options.names);
    for (name, definition) in local_weak {
        definitions.insert_if_absent(name, definition, options.names);
    }
    // GNU ld's script defines the runtime lists itself: a reference never
    // reaches an archive's fallback copy (libgcc's `.bss` __CTOR_LIST__).
    for name in [b"__CTOR_LIST__".as_slice(), b"___CTOR_LIST__", b"__DTOR_LIST__", b"___DTOR_LIST__"] {
        let assigned = |s: &bald_script_sections::Sections| {
            s.effective_assignments().any(|a| !a.provide && a.name.as_bytes() == name)
        };
        if options.gnu_ld && options.script_sections.is_none_or(assigned) {
            definitions.remove(name, options.names);
        }
    }
    drop(definition_groups);
    let alternate: FxHashMap<_, _> = bald_coff::alternate_names(objects)?.into_iter().collect();
    let imports: FxHashSet<_> = options.imports.iter().map(|import| import.name.as_bytes()).collect();
    // A live section-class relocation addresses the group as a whole. Index
    // selected contributions only when an object declares such a symbol.
    if !section_groups.is_empty() {
        for (oi, object) in objects.iter().enumerate() {
            for (si, &selected) in kept[oi].iter().enumerate() {
                if selected
                    && let Some(group) =
                        section_groups.get_mut(bald_pe_write_plan::canonical(object.section_name_at(si)))
                {
                    group.push(InputSectionRef::from_indices_unchecked(oi, si));
                }
            }
        }
    }
    let table = options.names;
    let symbol_ids = objects.iter().map(|o| table.and_then(|table| o.name_ids(table.table()))).collect();
    let bindings = Bindings { definitions, weak, alternate, imports, section_groups, table, symbol_ids };

    phase("pe-gc-bindings");
    // Build direct, deduplicated edges while memoizing each external lookup.
    // Temporary per-symbol targets are dropped by each worker after its graph
    // is complete; the walk then reads only object-qualified section IDs.
    let total_symbols: usize = objects.iter().map(|object| object.symbols.len()).sum();
    let graphs: Option<Vec<RelocationGraph>> =
        (reuse.is_some() || (total_symbols >= 16384 && rayon::current_num_threads() > 1)).then(|| {
            objects
                .par_iter()
                .enumerate()
                .map(|(oi, object)| relocation_graph(object, oi, &kept[oi], &roles[oi], &bindings))
                .collect()
        });

    phase("pe-gc-targets");
    let mut live: Vec<Vec<bool>> = kept.iter().map(|sections| vec![false; sections.len()]).collect();
    // Intrusive child lists avoid one heap allocation per input section.
    let mut first: Vec<Vec<u32>> = kept.iter().map(|sections| vec![u32::MAX; sections.len()]).collect();
    let mut next = first.clone();
    let mut work = Vec::new();
    for (oi, object_roles) in roles.iter().enumerate() {
        for (si, role) in object_roles.iter().enumerate() {
            if !kept[oi][si] {
                continue;
            }
            if let Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) = role {
                next[oi][si] = first[oi][parent.index()];
                first[oi][parent.index()] = si as u32;
            }
            if options.script_sections.is_some_and(|script| {
                script.commands().iter().flat_map(bald_script_sections::Command::input_specs).any(|spec| {
                    spec.keep && spec.matches(objects[oi].name.as_str().into(), objects[oi].section_name_at(si), 0)
                })
            }) || (if options.gnu_ld {
                crate::gnu::keep(
                    objects[oi].section_name_at(si),
                    options.script_sections.is_some_and(|s| s.insert().is_none() && !s.default_precedes),
                )
            } else {
                role.is_none()
            }) {
                enqueue(InputSectionRef::from_indices_unchecked(oi, si), &mut live, &mut work);
            }
        }
    }
    // The i386 spellings carry one more underscore.
    let fixed: [&[u8]; 3] = [
        options.entry.as_bytes(),
        if options.i386 { b"__tls_used" } else { b"_tls_used" },
        if options.i386 { b"__load_config_used" } else { b"_load_config_used" },
    ];
    let personalities: &[&[u8]] = if options.retain_mingw_personalities {
        if options.i386 {
            &[b"___gxx_personality_v0", b"___gcc_personality_v0", b"_rust_eh_personality"]
        } else {
            &[b"__gxx_personality_v0", b"__gcc_personality_v0", b"rust_eh_personality"]
        }
    } else {
        &[]
    };
    for name in
        fixed.into_iter().chain(collect_forced_symbols(objects, options.gnu_ld)?).chain(personalities.iter().copied())
    {
        if let Some(target) = bindings.resolve(name) {
            enqueue(target, &mut live, &mut work);
        }
    }
    for export in options.exports {
        if !export.forwarder
            && let Some(target) = bindings.resolve(export.target.as_bytes())
        {
            enqueue(target, &mut live, &mut work);
        }
    }
    if options.export_all && !options.filter.is_empty() {
        for object in objects {
            for (index, symbol) in object.symbols.iter().enumerate() {
                let name = object.symbol_name(symbol);
                if (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0
                    || options.filter.lld && object.lto_weak_definition(index).is_some())
                    && options.filter.allows(&object.name, name)
                    && let Some(target) = bindings.resolve(name)
                {
                    enqueue(target, &mut live, &mut work);
                }
            }
        }
    } else if options.export_all {
        for target in bindings.definitions.values().filter_map(|definition| bindings.definitions.section(definition)) {
            enqueue(target, &mut live, &mut work);
        }
    }
    if options.gnu_ld {
        for target in bald_pe_gnu_reach::start_stop::roots(objects, options.script_sections, options.i386) {
            enqueue(target, &mut live, &mut work);
        }
    }
    phase("pe-gc-roots");
    if let Some(session) = reuse {
        let graphs = graphs.as_ref().expect("retained reachability has graphs");
        let (ids, starts) = bald_incremental_graph::section_identities(
            objects.iter().map(|object| (object.name.as_bytes(), object.sections.len())),
        );
        let index = |s: InputSectionRef| starts[s.object().index()] + s.section().index();
        let mut edges = vec![Vec::new(); ids.len()];
        for (o, graph) in graphs.iter().enumerate() {
            for s in 0..objects[o].sections.len() {
                edges[starts[o] + s]
                    .extend(graph.targets[graph.offsets[s]..graph.offsets[s + 1]].iter().copied().map(index));
                let mut child = first[o][s];
                while child != u32::MAX {
                    edges[starts[o] + s].push(starts[o] + child as usize);
                    child = next[o][child as usize];
                }
            }
        }
        let roots: Vec<_> = live.iter().flatten().copied().collect();
        let result = bald_incremental_graph::solve(Some(session), &ids, &edges, &roots);
        for (o, row) in live.iter_mut().enumerate() {
            for (s, marked) in row.iter_mut().enumerate() {
                *marked = result.live[starts[o] + s];
                if *marked {
                    match graphs[o].invalid[s] {
                        0 => {}
                        1 => anyhow::bail!("COFF relocation target names a missing input section"),
                        _ => anyhow::bail!("COFF relocation symbol is outside the symbol table"),
                    }
                }
            }
        }
    } else if let Some(graphs) = graphs {
        use std::sync::atomic::{AtomicBool, Ordering};
        let marked: Vec<Vec<_>> =
            live.iter().map(|row| row.iter().map(|&value| AtomicBool::new(value)).collect()).collect();
        // Marking only computes a set: placement and diagnostics still consume
        // the original ordered inputs. Workers own their next-frontier buffers.
        while !work.is_empty() {
            let visit = |batch: &[InputSectionRef]| -> Result<Vec<InputSectionRef>> {
                let mut discovered = Vec::new();
                let mut enqueue = |target: InputSectionRef| {
                    if !marked[target.object().index()][target.section().index()].swap(true, Ordering::Relaxed) {
                        discovered.push(target);
                    }
                };
                for &section in batch {
                    let oi = section.object().index();
                    let si = section.section().index();
                    let graph = &graphs[oi];
                    match graph.invalid[si] {
                        0 => {}
                        1 => anyhow::bail!("COFF relocation target names a missing input section"),
                        _ => anyhow::bail!("COFF relocation symbol is outside the symbol table"),
                    }
                    for &target in &graph.targets[graph.offsets[si]..graph.offsets[si + 1]] {
                        enqueue(target);
                    }
                    let mut child = first[oi][si];
                    while child != u32::MAX {
                        enqueue(InputSectionRef::from_indices_unchecked(oi, child as usize));
                        child = next[oi][child as usize];
                    }
                }
                Ok(discovered)
            };
            if work.len() < 256 {
                work = visit(&work)?;
            } else {
                let batches: Vec<_> = work.par_chunks(128).map(visit).collect();
                work.clear();
                for batch in batches {
                    work.extend(batch?);
                }
            }
        }
        for (row, marked) in live.iter_mut().zip(marked) {
            for (value, marked) in row.iter_mut().zip(marked) {
                *value = marked.into_inner();
            }
        }
    } else {
        // Each object's packed targets by symbol (relocations repeat a symbol
        // many times); a section-class symbol (`GROUP`) marks its group each time.
        const UNSET: u64 = u64::MAX;
        const NOWHERE: u64 = 1 << 61;
        const GROUP: u64 = 1 << 62;
        let pack = |t: Option<InputSectionRef>| {
            t.map_or(NOWHERE, |t| (t.object().index() as u64) << 32 | t.section().index() as u64)
        };
        let mut resolved: Vec<Vec<u64>> = vec![Vec::new(); objects.len()];
        while let Some(section) = work.pop() {
            let oi = section.object().index();
            let si = section.section().index();
            if resolved[oi].is_empty() {
                resolved[oi] = vec![UNSET; objects[oi].symbols.len()];
            }
            for relocation in objects[oi].relocs(si) {
                let index = relocation.symbol.index();
                let mut target =
                    *resolved[oi].get(index).context("COFF relocation symbol is outside the symbol table")?;
                if target == UNSET {
                    let symbol = &objects[oi].symbols[index];
                    let group = symbol.storage_class == IMAGE_SYM_CLASS_SECTION && symbol.section_number == 0;
                    target = if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                        pack(bindings.resolve_at(oi, index, objects[oi].symbol_name(symbol)))
                    } else {
                        let target = symbol.section_number as usize - 1;
                        if *kept[oi].get(target).context("COFF relocation target names a missing input section")? {
                            pack(Some(InputSectionRef::from_indices_unchecked(oi, target)))
                        } else {
                            pack(replacement(&roles[oi][target], &bindings))
                        }
                    } | if group { GROUP } else { 0 };
                    resolved[oi][index] = target;
                }
                if target & GROUP != 0 {
                    let name = objects[oi].symbol_name(&objects[oi].symbols[index]);
                    for &target in bindings.section_targets(name) {
                        enqueue(target, &mut live, &mut work);
                    }
                }
                if target & NOWHERE == 0 {
                    let object = (target & (NOWHERE - 1)) >> 32;
                    let target = InputSectionRef::from_indices_unchecked(object as usize, target as u32 as usize);
                    enqueue(target, &mut live, &mut work);
                }
            }
            let mut child = first[oi][si];
            while child != u32::MAX {
                enqueue(InputSectionRef::from_indices_unchecked(oi, child as usize), &mut live, &mut work);
                child = next[oi][child as usize];
            }
        }
    }
    for (oi, (kept, live)) in kept.iter_mut().zip(live).enumerate() {
        for (si, (kept, live)) in kept.iter_mut().zip(live).enumerate() {
            let exempt = options.gnu_ld && !live && {
                let name = objects[oi].section_name_at(si);
                [b".idata".as_slice(), b".pdata", b".xdata", b".rsrc"].iter().any(|prefix| name.starts_with(prefix))
            };
            *kept &= live || exempt;
        }
    }
    for section in dwarf {
        kept[section.object().index()][section.section().index()] = true;
    }
    Ok(bindings.definitions)
}

#[cold]
fn replacement(role: &Option<Comdat<'_>>, bindings: &Bindings<'_, '_>) -> Option<InputSectionRef> {
    if let Some(Comdat::Leader { key, .. }) = role { bindings.resolve(key) } else { None }
}

struct RelocationGraph {
    offsets: Vec<usize>,
    targets: Vec<InputSectionRef>,
    // Invalid local section references matter only if their source is reached.
    invalid: Vec<u8>,
}

fn relocation_graph(
    object: &CoffObject<'_>,
    oi: usize,
    selected: &[bool],
    roles: &[Option<Comdat<'_>>],
    bindings: &Bindings<'_, '_>,
) -> RelocationGraph {
    let mut graph = RelocationGraph {
        offsets: Vec::with_capacity(selected.len() + 1),
        targets: Vec::new(),
        invalid: vec![0; selected.len()],
    };
    let mut targets = vec![None; object.symbols.len()];
    let mut seen = [usize::MAX; 256];
    for (si, &eligible) in selected.iter().enumerate() {
        let start = graph.targets.len();
        graph.offsets.push(start);
        if !eligible {
            continue;
        }
        for relocation in object.relocs(si) {
            let index = relocation.symbol.index();
            let Some(symbol) = object.symbols.get(index) else {
                if graph.invalid[si] == 0 {
                    graph.invalid[si] = 2;
                }
                continue;
            };
            if symbol.storage_class == IMAGE_SYM_CLASS_SECTION && symbol.section_number == 0 {
                for &target in bindings.section_targets(object.symbol_name(symbol)) {
                    push_edge(&mut graph.targets, &mut seen, start, target);
                }
            }
            let target = if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                *targets[index].get_or_insert_with(|| bindings.resolve_at(oi, index, object.symbol_name(symbol)))
            } else {
                let target = symbol.section_number as usize - 1;
                match selected.get(target) {
                    Some(&kept) => {
                        if kept {
                            Some(InputSectionRef::from_indices_unchecked(oi, target))
                        } else {
                            replacement(&roles[target], bindings)
                        }
                    }
                    None => {
                        if graph.invalid[si] == 0 {
                            graph.invalid[si] = 1;
                        }
                        None
                    }
                }
            };
            if let Some(target) = target {
                push_edge(&mut graph.targets, &mut seen, start, target);
            }
        }
    }
    graph.offsets.push(graph.targets.len());
    graph
}

// Like ELF's small per-section filter, collisions only retain extra edges.
// Exact target comparisons prevent distinct object/section pairs being lost.
fn push_edge(edges: &mut Vec<InputSectionRef>, seen: &mut [usize; 256], start: usize, target: InputSectionRef) {
    let slot = (target.object().index().wrapping_mul(31) ^ target.section().index()) & 255;
    let previous = seen[slot];
    if previous >= start && edges.get(previous) == Some(&target) {
        return;
    }
    seen[slot] = edges.len();
    edges.push(target);
}

fn enqueue(section: InputSectionRef, live: &mut [Vec<bool>], work: &mut Vec<InputSectionRef>) {
    let bit = &mut live[section.object().index()][section.section().index()];
    if !*bit {
        *bit = true;
        work.push(section);
    }
}

struct Bindings<'a, 'imports> {
    definitions: Definitions<'a>,
    weak: FxHashMap<&'a [u8], &'a [u8]>,
    alternate: FxHashMap<&'a [u8], &'a [u8]>,
    imports: FxHashSet<&'imports [u8]>,
    section_groups: FxHashMap<&'a [u8], Vec<InputSectionRef>>,
    table: bald_coff::Names<'imports>,
    /// Each object's symbols' name IDs in `table`, where it has them.
    symbol_ids: Vec<Option<&'a [u32]>>,
}

impl Bindings<'_, '_> {
    /// `resolve` for symbol `index` of object `oi`, named `name`: by its
    /// name ID first, which finds the definition `resolve` would.
    fn resolve_at(&self, oi: usize, index: usize, name: &[u8]) -> Option<InputSectionRef> {
        let id = self.symbol_ids.get(oi).copied().flatten().and_then(|ids| ids.get(index));
        if let Some(Some((_, definition))) = id.and_then(|&id| self.definitions.by_id.get(id as usize)) {
            return self.definitions.section(definition);
        }
        self.resolve(name)
    }
    fn section_targets(&self, name: &[u8]) -> &[InputSectionRef] {
        // An ordinary definition takes precedence in the final symbol table.
        if self.definitions.get(name, self.table).is_some() {
            return &[];
        }
        self.section_groups.get(bald_pe_write_plan::canonical(name)).map_or(&[], Vec::as_slice)
    }

    fn resolve<'s>(&'s self, mut name: &'s [u8]) -> Option<InputSectionRef> {
        let mut hops = 0;
        loop {
            if hops > self.weak.len() + self.alternate.len() {
                return None;
            }
            if let Some(&target) = self.definitions.get(name, self.table) {
                return self.definitions.section(&target);
            }
            if let Some(&fallback) = self.weak.get(name) {
                name = fallback;
                hops += 1;
                continue;
            }
            if self.imports.contains(name.strip_prefix(b"__imp_").unwrap_or(name)) {
                return None;
            }
            let Some(&next) = self.alternate.get(name) else {
                // lld-link's local import: `__imp_X` that nothing imports
                // is a pointer to the link's own X.
                name = name.strip_prefix(b"__imp_")?;
                continue;
            };
            name = next;
            hops += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};

    #[test]
    fn shared_definitions_preserve_order_after_gc() {
        fn object(section: i16, value: u32) -> Vec<u8> {
            let mut bytes = vec![0u8; 60 + 18 + 4];
            Le::put_at::<u16>(&mut bytes, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
            Le::put_at(&mut bytes, 2, 1u16);
            Le::put_at(&mut bytes, 8, 60u32);
            Le::put_at(&mut bytes, 12, 1u32);
            bytes[20..25].copy_from_slice(b".data");
            bytes[60..66].copy_from_slice(b"target");
            Le::put_at::<u32>(&mut bytes, 68, value);
            Le::put_at(&mut bytes, 72, section);
            bytes[76] = IMAGE_SYM_CLASS_EXTERNAL;
            Le::put_at(&mut bytes, 78, 4u32);
            bytes
        }
        for cases in [
            vec![(1, 4)],
            vec![(-1, 7), (-1, 7)],
            vec![(0, 4), (0, 8)],
            vec![(-1, 7), (-1, 8)],
            vec![(0, 4), (1, 4)],
            vec![(1, 4), (1, 4)],
            vec![(-1, 7), (1, 4)],
            vec![(1, 4), (-1, 7)],
            vec![(-2, 5), (-1, 7)],
        ] {
            let bytes: Vec<_> = cases.iter().map(|&(section, value)| object(section, value)).collect();
            let objects: Vec<_> =
                bytes.iter().map(|bytes| CoffObject::parse("definition.obj", bytes).unwrap()).collect();
            let roles = vec![vec![None]; objects.len()];
            let mut kept = vec![vec![true]; objects.len()];
            let options = GcOptions {
                names: None,
                script_sections: None,
                command_absolute_values: &[],
                gnu_ld: false,
                prefer_nonzero_weak: false,
                msvc_weak: false,
                retain_mingw_personalities: false,
                i386: false,
                entry: "target",
                exports: &[],
                export_all: false,
                filter: Default::default(),
                imports: &[],
            };
            let definitions = retain_reachable(&objects, &roles, &mut kept, options, &mut |_| {}).unwrap();
            let expected_gc = cases
                .iter()
                .position(|&(section, _)| section == 1)
                .map(|object| InputSectionRef::from_indices_unchecked(object, 0));
            assert_eq!(definitions.section(definitions.names.get(b"target").unwrap()), expected_gc);
            assert!(kept.iter().all(|sections| sections[0]));
            for drop_first in [false, true] {
                kept[0][0] = !drop_first;
                let expected = cases
                    .iter()
                    .enumerate()
                    .find_map(|(object, &(section, value))| match section {
                        1 if kept[object][0] => {
                            Some(Definition::Section(InputSectionRef::from_indices_unchecked(object, 0), value))
                        }
                        _ => None,
                    })
                    .or_else(|| {
                        cases.iter().find_map(|&(section, value)| {
                            (section == -1).then_some(Definition::Absolute(u64::from(value)))
                        })
                    });
                assert_eq!(definitions.icf(b"target", &kept), expected, "{cases:?}");
            }
        }
    }

    #[test]
    fn edge_filter_preserves_distinct_targets_and_section_boundaries() {
        let mut edges = Vec::new();
        let mut seen = [usize::MAX; 256];
        let inputs: Vec<_> = (0..1000).map(|i| InputSectionRef::from_indices_unchecked(i % 3, i * 256)).collect();
        for _ in 0..2 {
            let start = edges.len();
            for &target in inputs.iter().chain(inputs.iter().rev()) {
                push_edge(&mut edges, &mut seen, start, target);
                let len = edges.len();
                push_edge(&mut edges, &mut seen, start, target);
                assert_eq!(edges.len(), len);
            }
            assert_eq!(
                edges[start..].iter().copied().collect::<std::collections::BTreeSet<_>>(),
                inputs.iter().copied().collect()
            );
        }
    }

    #[test]
    fn graph_records_invalid_targets_without_failing_unvisited_sections() {
        let mut bytes = vec![0; 96];
        Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
        Le::put_at(&mut bytes, 2, 1u16);
        Le::put_at(&mut bytes, 8, 74u32);
        Le::put_at(&mut bytes, 12, 1u32);
        bytes[20..25].copy_from_slice(b".text");
        for (at, value) in [(36, 4u32), (40, 60), (44, 64), (56, 0x60000020)] {
            Le::put_at::<u32>(&mut bytes, at, value);
        }
        Le::put_at(&mut bytes, 52, 1u16);
        Le::put_at(&mut bytes, 72, 3u16);
        bytes[74..79].copy_from_slice(b"local");
        Le::put_at(&mut bytes, 86, 1u16);
        bytes[90] = 3;
        Le::put_at(&mut bytes, 92, 4u32);
        let bindings = Bindings {
            definitions: Definitions::from_groups(&[], None),
            weak: FxHashMap::default(),
            alternate: FxHashMap::default(),
            imports: FxHashSet::default(),
            section_groups: FxHashMap::default(),
            table: None,
            symbol_ids: Vec::new(),
        };
        for (symbol_index, error) in [(0u32, 1), (1, 2)] {
            Le::put_at::<u32>(&mut bytes, 68, symbol_index);
            let mut object = CoffObject::parse("invalid.obj", &bytes).unwrap();
            // Parsing rejects this on disk; exercise defensive graph handling
            // on an inconsistent in-memory object instead.
            object.symbols[0].section_number = 2;
            for eligible in [false, true] {
                let graph = relocation_graph(&object, 0, &[eligible], &[None], &bindings);
                assert_eq!(graph.offsets, [0, 0]);
                assert!(graph.targets.is_empty());
                assert_eq!(graph.invalid, [if eligible { error } else { 0 }]);
            }
        }
    }

    #[test]
    fn alias_roots_follow_resolution_precedence_and_terminate_cycles() {
        let target = InputSectionRef::from_indices_unchecked(2, 3);
        let other = InputSectionRef::from_indices_unchecked(4, 5);
        let mut bindings = Bindings {
            definitions: Definitions::from_groups(
                &[vec![
                    (b"target".as_slice(), None, Definition::Section(target, 0)),
                    (b"other".as_slice(), None, Definition::Section(other, 0)),
                ]],
                None,
            ),
            weak: [(b"alias".as_slice(), b"target".as_slice())].into_iter().collect(),
            alternate: [(b"alias".as_slice(), b"other".as_slice()), (b"import".as_slice(), b"target".as_slice())]
                .into_iter()
                .collect(),
            imports: [b"import".as_slice()].into_iter().collect(),
            section_groups: FxHashMap::default(),
            table: None,
            symbol_ids: Vec::new(),
        };
        assert_eq!(bindings.resolve(b"alias"), Some(target));
        assert_eq!(bindings.resolve(b"import"), None);
        bindings.definitions = Definitions::from_groups(
            &[vec![
                (b"target".as_slice(), None, Definition::Section(target, 0)),
                (b"other".as_slice(), None, Definition::Section(other, 0)),
                (b"alias".as_slice(), None, Definition::Section(other, 0)),
            ]],
            None,
        );
        assert_eq!(bindings.resolve(b"alias"), Some(other));
        bindings.alternate.insert(b"cycle1", b"cycle2");
        bindings.alternate.insert(b"cycle2", b"cycle1");
        assert_eq!(bindings.resolve(b"cycle1"), None);
        bindings.alternate.insert(b"cycle", b"__imp_cycle");
        assert_eq!(bindings.resolve(b"cycle"), None);
        assert_eq!(bindings.resolve(b"__imp___imp_target"), Some(target));
    }
}
