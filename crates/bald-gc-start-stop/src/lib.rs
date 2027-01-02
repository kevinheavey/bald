//! `__start_SEC`/`__stop_SEC` under `--gc-sections`: which sections the
//! linker-defined markers select, and which sections refer to them.
//!
//! GNU ld keeps the sections a marker selects when a section it keeps
//! refers to the marker (`-z nostart-stop-gc`, its default): a reference is
//! an edge from the referring section, not a root, so a dead section's
//! reference keeps nothing.

pub mod exports;
mod selection;
use bald_args_elf::Unresolved;
use bald_elf_abi::Shdr;
use bald_elf_types::SHF_ALLOC;
use bald_gc_pre::GcPre;
use bald_gc_pre::markers::{Markers, marked_ranks, referring_sections};
use bald_input_types::{FileRef, GlobalId, InputSectionId, ObjectFile};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::{Definition, DynamicSource, Resolution};
use bald_section_class::names::identifier_prefix;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use selection::{Selection, Wanted, length_bit};

/// Export nomination and GC retention have different GNU marker policies.
pub struct DynamicGlobals {
    pub cache: Vec<Option<GlobalId>>,
    marker_roots: Option<Vec<Option<GlobalId>>>,
}

impl DynamicGlobals {
    pub fn roots(&self) -> &[Option<GlobalId>] {
        self.marker_roots.as_deref().unwrap_or(&self.cache)
    }
}

/// Reuse the complete name lookup list for exports, while GNU automatic
/// markers nominated only by DSO definitions do not root their sections.
pub fn dynamic_globals(
    par: &bald_par::Par,
    resolution: &mut Resolution<'_>,
    dsos: &[bald_dynamic::SharedObject<'_>],
    needed: &[bald_dynamic::SharedObject<'_>],
    (lld, enabled, keep_exported): (bool, bool, bool),
) -> DynamicGlobals {
    let mut result = DynamicGlobals { cache: std::mem::take(&mut resolution.dso_name_globals), marker_roots: None };
    if !enabled || keep_exported || dsos.is_empty() {
        result.marker_roots = (!result.cache.is_empty()).then(Vec::new);
        return result;
    }
    if result.cache.is_empty() {
        result.cache = bald_dynamic::map_export_names(par, (dsos, needed), resolution.batch_lookup());
    }
    if resolution.start_stop_defined.is_empty() {
        return result;
    }
    let mut marker_ids = None;
    let mut candidates = Vec::new();
    let mut position = 0;
    for dso in dsos.iter().chain(needed) {
        let references = dso.refs.iter().filter(|reference| reference.kind != bald_dynamic::DsoRefKind::Needed).count();
        // GNU definitions may nominate markers without retaining storage;
        // actual references use the old root list directly. LLD does neither.
        let count = dso.defs.len() + if lld { references } else { 0 };
        for (index, &cached) in result.cache[position..position + count].iter().enumerate() {
            let offset = position + index;
            let Some(id) = cached else {
                continue;
            };
            let global = &resolution.globals[id.index()];
            if !matches!(global.def, Definition::LinkerDefined) {
                continue;
            }
            let markers: &FxHashSet<GlobalId> = marker_ids.get_or_insert_with(|| {
                resolution.start_stop_defined.iter().copied().filter(|&id| !resolution.is_defsym_alias(id)).collect()
            });
            if markers.contains(&id) {
                candidates.push((offset, global.name()));
            }
        }
        position += dso.defs.len() + references;
    }
    if candidates.is_empty() {
        return result;
    }
    let referenced: FxHashSet<_> = dsos
        .iter()
        .chain(needed)
        .flat_map(|dso| &dso.refs)
        .filter(|reference| !lld && reference.kind != bald_dynamic::DsoRefKind::Needed)
        .map(|reference| reference.name)
        .collect();
    for (position, name) in candidates {
        if lld || !referenced.contains(name) {
            result.marker_roots.get_or_insert_with(|| result.cache.clone())[position] = None;
        }
    }
    result
}

/// Distinct section names, numbered as first met.
#[derive(Default)]
struct Names<'a> {
    list: Vec<&'a [u8]>,
    index: FxHashMap<&'a [u8], u32>,
}

impl<'a> Names<'a> {
    fn add(&mut self, name: &'a [u8]) -> u32 {
        let next = self.list.len() as u32;
        let number = *self.index.entry(name).or_insert(next);
        if number == next {
            self.list.push(name);
        }
        number
    }
}

impl Wanted for Names<'_> {
    #[inline]
    fn number(&self, name: &[u8]) -> Option<u32> {
        self.index.get(name).copied()
    }

    #[inline]
    fn prefetch(&self, header: &Shdr) {
        prefetch_read(header);
    }
}

/// The linker-defined markers and what they select.
pub struct StartStop<'a> {
    /// Marker globals, sorted, with the index of the section name each
    /// selects in `names`.
    markers: Vec<(GlobalId, u32)>,
    /// One bit per marker's global index modulo 64, to rule symbols out
    /// before the search.
    filter: u64,
    names: Names<'a>,
    /// Per name, the input sections it selects.
    pub targets: Vec<Vec<InputSectionId>>,
}

/// The markers the link defined itself, each with the index of the section
/// name it selects in the names that come with them.
fn defined_markers<'a, const INCLUDE_RENAMED: bool>(resolution: &Resolution<'a>) -> (Vec<(GlobalId, u32)>, Names<'a>) {
    // Resolve records the (rare) start/stop encapsulation globals as it
    // defines them, so this reads a short list instead of scanning every
    // global in the link.
    let mut names = Names::default();
    let mut markers: Vec<(GlobalId, u32)> = Vec::new();
    for &gi in &resolution.start_stop_defined {
        if let Some(name) = marker_section::<INCLUDE_RENAMED>(resolution, gi) {
            markers.push((gi, names.add(name)));
        }
    }
    (markers, names)
}

/// The section name that this global selects, if it still is a marker that
/// the link defined.
fn marker_section<'a, const INCLUDE_RENAMED: bool>(resolution: &Resolution<'a>, gi: GlobalId) -> Option<&'a [u8]> {
    let global = &resolution.globals[gi.index()];
    if !matches!(global.def, Definition::LinkerDefined) || resolution.is_defsym_alias(gi) {
        return None;
    }
    let suffix = bald_resolve_types::start_stop_suffix(global.name())?;
    let name = resolution.start_stop_section(suffix);
    // --start-stop synthesizes non-identifier markers without making
    // their sections GC roots. They still become undefined if collected.
    if !INCLUDE_RENAMED && name != suffix {
        return None;
    }
    Some(name)
}

/// Leave the markers whose sections were all collected undefined (weak),
/// in GNU mode. LLD shared links preserve eligible dynamic references.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn unbracket_collected(
    par: &bald_par::Par,
    files: &[FileRef],
    discarded: &[Option<Vec<bool>>],
    resolution: &mut Resolution,
    lld_shared: bool,
    no_undefined: bool,
    unresolved: Unresolved,
    script: Option<&bald_script_sections::Sections>,
) {
    let (markers, names) = defined_markers::<true>(resolution);
    if markers.is_empty() {
        return;
    }
    let mut live = surviving_names(par, files, discarded, &names);
    keep_explicit(script, &names, &mut live);
    restore_markers(files, resolution, markers, &live, lld_shared, no_undefined, unresolved);
}

fn restore_markers(
    files: &[FileRef],
    resolution: &mut Resolution,
    markers: Vec<(GlobalId, u32)>,
    live: &[bool],
    lld_shared: bool,
    no_undefined: bool,
    unresolved: Unresolved,
) {
    let allow_dynamic = (!no_undefined
        || matches!(unresolved, Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles))
        && !matches!(unresolved, Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs);
    // Restore input visibility once, only for collected markers in LLD DSOs.
    let mut visibility: FxHashMap<GlobalId, u8> = if lld_shared {
        markers.iter().filter(|(_, name)| !live[*name as usize]).map(|&(gi, _)| (gi, 0)).collect()
    } else {
        FxHashMap::default()
    };
    if !visibility.is_empty() {
        let filter = visibility.keys().fold(0u64, |bits, gi| bits | 1u64 << (gi.index() % 64));
        for (fi, object) in files.iter().enumerate() {
            for (slot, id) in resolution.file_globals[fi].iter().enumerate() {
                if filter & (1u64 << (id.index() % 64)) == 0 {
                    continue;
                }
                if let Some(old) = visibility.get_mut(id) {
                    let input = object.symbols[object.first_global + slot].st_other & 3;
                    if input != 0 {
                        *old = if *old == 0 { input } else { (*old).min(input) };
                    }
                }
            }
        }
    }
    let mut undefined = None;
    for (gi, name) in markers {
        if !live[name as usize] {
            let global = &mut resolution.globals[gi.index()];
            global.def = Definition::WeakUndef;
            global.rank = bald_resolve_types::RANK_UNDEF;
            let undefined: &mut FxHashSet<_> =
                undefined.get_or_insert_with(|| resolution.undefined.iter().copied().collect());
            if undefined.insert(gi) {
                resolution.undefined.push(gi);
            }
            if lld_shared {
                // Undo the synthesized marker visibility; explicit input
                // declarations still constrain an undefined dynamic reference.
                global.visibility = visibility[&gi];
                let weak = global.strong_ref().is_none();
                if global.visibility == 0 && (allow_dynamic || weak) {
                    global.def = Definition::Dynamic {
                        source: DynamicSource::UNRESOLVED,
                        sym_type: global.unresolved_type(),
                        size: 0,
                        weak,
                    };
                    if !weak {
                        resolution.strong_dynamic_references.push(gi);
                    }
                }
            }
        }
    }
}

/// Weak markers name output sections, even when a script renames their inputs.
pub fn unbracket_script(
    files: &[FileRef],
    discarded: &[Option<Vec<bool>>],
    resolution: &mut Resolution,
    script: &bald_script_sections::Sections,
    lld_shared: bool,
    no_undefined: bool,
    unresolved: Unresolved,
) {
    let (mut markers, names) = defined_markers::<true>(resolution);
    markers.retain(|(id, _)| resolution.globals[id.index()].strong_ref().is_none());
    if markers.is_empty() {
        return;
    }
    let mut live = vec![false; names.list.len()];
    keep_explicit(Some(script), &names, &mut live);
    markers.retain(|&(_, i)| !live[i as usize]);
    if markers.is_empty() {
        return;
    }
    // With just a few names, compare directly instead of hashing every
    // output name. Start and stop can share a single pending name.
    let mut pending = (names.list.len() > 3)
        .then(|| markers.iter().map(|&(_, i)| (names.list[i as usize], i as usize)).collect::<FxHashMap<_, _>>());
    let lengths = name_lengths(&names);
    for (fi, file) in files.iter().enumerate() {
        for (si, header) in file.sections.iter().enumerate().skip(1) {
            if header.sh_flags & SHF_ALLOC == 0 || discarded[fi].as_ref().is_some_and(|mask| mask[si]) {
                continue;
            }
            let input = file.section_name(header);
            // GNU requires an unchanged name. LLD also accepts renamed inputs.
            if !script.lld
                && (lengths & length_bit(input.len()) == 0
                    || !pending.as_ref().map_or_else(|| names.list.contains(&input), |map| map.contains_key(input)))
            {
                continue;
            }
            let output = match bald_layout_bin_names::script_place::<true>(script, file, input, header.sh_flags) {
                Some(bald_script_sections::Place::Discard) => continue,
                Some(bald_script_sections::Place::Into { name, .. }) => name,
                None => input,
            };
            if !script.lld && input != output {
                continue;
            }
            if let Some(map) = &mut pending {
                if let Some(index) = map.remove(output) {
                    live[index] = true;
                    if map.is_empty() {
                        return;
                    }
                }
            } else if let Some(index) = names.index.get(output).map(|&index| index as usize)
                && !live[index]
            {
                live[index] = true;
                if markers.iter().all(|&(_, i)| live[i as usize]) {
                    return;
                }
            }
        }
    }
    restore_markers(files, resolution, markers, &live, lld_shared, no_undefined, unresolved);
}

/// LLD defines encapsulation bounds for an explicit identifier description,
/// including when it contributes no input payload.
fn keep_explicit(script: Option<&bald_script_sections::Sections>, names: &Names<'_>, live: &mut [bool]) {
    let Some(script) = script.filter(|script| script.lld) else {
        return;
    };
    for (index, command) in script.commands().iter().enumerate() {
        if !script.dropped(index)
            && let bald_script_sections::Command::Output(output) = command
            && let Some(&index) = names.index.get(output.name.as_bytes())
        {
            live[index as usize] = true;
        }
    }
}

impl<'a> StartStop<'a> {
    pub fn with_policy(
        par: &bald_par::Par,
        files: &[FileRef],
        resolution: &Resolution<'a>,
        script: Option<&'a bald_script_sections::Sections>,
        include_link_order: bool,
    ) -> Self {
        let (mut markers, mut names) = defined_markers::<false>(resolution);
        let mut known: FxHashSet<_> = markers.iter().map(|&(global, _)| global).collect();
        if let Some(script) = script {
            for (name, provide, _) in script.symbols() {
                if !script.lld && !provide {
                    continue;
                }
                let Some(global) = resolution.lookup_idx(name) else {
                    continue;
                };
                if !matches!(
                    resolution.globals[global.index()].def,
                    Definition::LinkerDefined | Definition::Absolute { .. } | Definition::Section(_)
                ) || known.contains(&global)
                {
                    continue;
                }
                let Some(suffix) = bald_resolve_types::start_stop_target(resolution.globals[global.index()].name())
                else {
                    continue;
                };
                known.insert(global);
                markers.push((global, names.add(suffix)));
            }
        }
        // GNU follows a script alias of a marker (`st2 = __start_foo;`) to
        // the sections the marker selects, as references to the marker itself.
        for a in script.filter(|script| !script.lld).into_iter().flat_map(|script| script.effective_assignments()) {
            let mut refs = Vec::new();
            a.expr.symbol_refs(&mut refs);
            let Some(global) = resolution.lookup_idx(a.name.as_bytes()) else { continue };
            let Some(suffix) = refs.iter().find_map(|name| bald_resolve_types::start_stop_target(name)) else {
                continue;
            };
            if matches!(resolution.globals[global.index()].def, Definition::LinkerDefined) && known.insert(global) {
                markers.push((global, names.add(suffix)));
            }
        }
        markers.sort_unstable_by_key(|&(gi, _)| gi.index());
        let filter = (markers.iter()).fold(0, |bits, (gi, _)| bits | 1u64 << (gi.index() % 64));
        let targets = selected_by_name(par, files, &names, include_link_order);
        Self { markers, filter, names, targets }
    }

    /// LLD always applies marker retention to glibc identifier sets.
    pub fn libc_only(&mut self) {
        self.markers.retain(|&(_, name)| self.names.list[name as usize].starts_with(b"__libc_"));
        self.filter = self.markers.iter().fold(0, |bits, (id, _)| bits | 1u64 << (id.index() % 64));
        for (name, targets) in self.names.list.iter().zip(&mut self.targets) {
            if !name.starts_with(b"__libc_") {
                targets.clear();
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.markers.is_empty()
    }

    /// Only loader-visible markers root their sections merely by export.
    /// Hidden or version-local markers still need a live referring section.
    /// Returns whether all targets were rooted, making edges redundant.
    pub fn root_exports(
        &self,
        resolution: &Resolution<'_>,
        script: Option<&bald_version_script::VersionScript>,
        roots: &mut Vec<InputSectionId>,
    ) -> bool {
        let mut rooted = vec![false; self.targets.len()];
        for &(id, name) in &self.markers {
            let global = &resolution.globals[id.index()];
            if matches!(global.visibility(), 0 | 3)
                && script.is_none_or(|script| script.classify_global::<true>(&resolution.globals, id.index()).is_some())
            {
                rooted[name as usize] = true;
            }
        }
        self.root(&rooted, roots)
    }

    /// An executable exports the markers its shared libraries name (in
    /// `dynamic_globals`), and GNU ld keeps an export's sections.
    pub fn root_dynamic(&self, dynamic_globals: &[Option<GlobalId>], roots: &mut Vec<InputSectionId>) -> bool {
        let mut rooted = vec![false; self.targets.len()];
        for &global in dynamic_globals.iter().flatten() {
            if let Some(name) = self.marker(global) {
                rooted[name as usize] = true;
            }
        }
        self.root(&rooted, roots)
    }

    /// Root the targets of each `rooted` name; whether that was all of them.
    fn root(&self, rooted: &[bool], roots: &mut Vec<InputSectionId>) -> bool {
        for (targets, &exported) in self.targets.iter().zip(rooted) {
            if exported {
                roots.extend(targets);
            }
        }
        rooted.iter().all(|&exported| exported)
    }

    /// The index in `targets` of what a marker global selects.
    pub fn marker(&self, gi: GlobalId) -> Option<u32> {
        Markers { rows: &self.markers, filter: self.filter }.name(gi)
    }

    /// Each allocated section that refers to a marker, with the name its
    /// marker selects.
    pub fn referrers(
        &self,
        par: &bald_par::Par,
        files: &[FileRef],
        resolution: &Resolution,
        pre: &GcPre,
    ) -> Vec<(InputSectionId, u32)> {
        if self.is_empty() {
            return Vec::new();
        }
        // One object can hold a large share of the link, so split by symbols
        // and sections rather than by file.
        const WORDS: usize = 256;
        const SECTIONS: usize = 1024;
        let split = |count: usize, size: usize| (0..count.div_ceil(size)).map(move |part| part * size);
        let words: Vec<(usize, usize)> = (pre.referenced.iter().enumerate())
            .flat_map(|(fi, words)| split(words.len(), WORDS).map(move |first| (fi, first)))
            .collect();
        let markers = Markers { rows: &self.markers, filter: self.filter };
        let dense: Vec<(usize, u32, u32)> = (par.iter(&words))
            .flat_map_iter(|&(fi, first)| {
                let globals = resolution.file_globals.get(fi).map_or(&[][..], |g| &g[..]);
                let last = pre.referenced[fi].len().min(first + WORDS);
                let words = pre.referenced[fi];
                marked_ranks(markers, words, pre.rank[fi], files[fi].first_global, globals, first, last)
                    .into_iter()
                    .map(move |(rank, name)| (fi, rank, name))
            })
            .collect();
        let parts: Vec<_> = (dense.chunk_by(|a, b| a.0 == b.0))
            .flat_map(|dense| {
                split(pre.per_file[dense[0].0].section_count(), SECTIONS).map(move |first| (dense, first))
            })
            .collect();
        (par.iter(&parts))
            .flat_map_iter(|&(dense, first)| {
                let fi = dense[0].0;
                let graph = pre.per_file[fi];
                let last = graph.section_count().min(first + SECTIONS);
                let mut refs = referring_sections(graph.edges(), graph.offsets(), dense, first, last);
                if !graph.fully_stored() {
                    for section in first..last {
                        if !graph.borrows(section) {
                            continue;
                        }
                        bald_gc_section_scan::visit_globals(files[fi], section, |slot| {
                            if let Some(name) = bald_gc_pre::markers::dense_name(dense, slot) {
                                refs.push((section, name));
                            }
                        });
                    }
                    // Ordinary and unwind sources are disjoint. Preserve
                    // section order and within-section relocation order.
                    refs.sort_by_key(|e| e.0);
                }
                refs.into_iter().map(move |(section, name)| (InputSectionId::from_usize_unchecked(fi, section), name))
            })
            .collect()
    }
}

fn name_lengths(names: &Names<'_>) -> u64 {
    names.list.iter().fold(0, |bits, name| bits | length_bit(name.len()))
}

fn may_select(object: &ObjectFile<'_>, name: &[u8], link_order: bool) -> bool {
    !name.first().is_some_and(identifier_prefix)
        || if link_order {
            object.section_features.may_have_identifier(name)
        } else {
            object.section_features.may_have_root_identifier(name)
        }
}

fn surviving_names(
    par: &bald_par::Par,
    files: &[FileRef],
    discarded: &[Option<Vec<bool>>],
    names: &Names<'_>,
) -> Vec<bool> {
    if names.list.is_empty() {
        return Vec::new();
    }
    if names.list.len() > 64 {
        let mut live = vec![false; names.list.len()];
        for (name, section) in selected(par, files, names, true) {
            let (file, index) = (section.file().index(), section.section().index());
            live[name] |= !discarded[file].as_ref().is_some_and(|mask| mask[index]);
        }
        return live;
    }
    let lengths = name_lengths(names);
    let live =
        par.iter(files)
            .enumerate()
            .map(|(fi, obj)| {
                let possible =
                    names.list.iter().enumerate().fold(0, |bits, (index, name)| {
                        bits | if may_select(obj, name, true) { 1u64 << index } else { 0 }
                    });
                if possible == 0 {
                    return 0;
                }
                let mut live = 0u64;
                for (name, section) in selected_file(fi, obj, names, true, lengths) {
                    if !discarded[fi].as_ref().is_some_and(|mask| mask[section.section().index()]) {
                        live |= 1u64 << name;
                        if live == possible {
                            break;
                        }
                    }
                }
                live
            })
            .reduce(|| 0, |left, right| left | right);
    (0..names.list.len()).map(|name| live & (1u64 << name) != 0).collect()
}

/// The sections each name selects. XRay instrumentation gives every function
/// a section of one name, so the lists are joined on the pool.
fn selected_by_name(
    par: &bald_par::Par,
    files: &[FileRef],
    names: &Names<'_>,
    link_order: bool,
) -> Vec<Vec<InputSectionId>> {
    if names.list.is_empty() {
        return Vec::new();
    }
    let lengths = name_lengths(names);
    let run = files.len().div_ceil(rayon::current_num_threads() * 4).max(1);
    let mut runs: Vec<Vec<Vec<InputSectionId>>> = (par.chunks(files, run).enumerate())
        .map(|(at, files)| {
            let mut found = vec![Vec::new(); names.list.len()];
            for (index, obj) in files.iter().enumerate() {
                if names.list.iter().any(|name| may_select(obj, name, link_order)) {
                    for (name, section) in selected_file(at * run + index, obj, names, link_order, lengths) {
                        found[name].push(section);
                    }
                }
            }
            found
        })
        .collect();
    (0..names.list.len())
        .map(|name| {
            let parts = runs.iter_mut().map(|found| std::mem::take(&mut found[name])).collect();
            bald_parallel_write::par_flatten(par, parts)
        })
        .collect()
}

fn selected(
    par: &bald_par::Par,
    files: &[FileRef],
    names: &Names<'_>,
    link_order: bool,
) -> Vec<(usize, InputSectionId)> {
    if names.list.is_empty() {
        return Vec::new();
    }
    let lengths = name_lengths(names);
    par.iter(files)
        .enumerate()
        .filter(|(_, obj)| names.list.iter().any(|name| may_select(obj, name, link_order)))
        .flat_map_iter(|(fi, obj)| selected_file(fi, obj, names, link_order, lengths))
        .collect()
}

fn selected_file<'a>(
    fi: usize,
    obj: &'a ObjectFile<'_>,
    names: &'a Names<'a>,
    link_order: bool,
    lengths: u64,
) -> impl Iterator<Item = (usize, InputSectionId)> + 'a {
    let mut selection = Selection::start(obj, names, link_order, lengths);
    std::iter::from_fn(move || {
        let (section, name) = selection.advance(obj, names)?;
        Some((name as usize, InputSectionId::from_usize_unchecked(fi, section)))
    })
}

/// Collected executable markers import real DSO providers; missing providers
/// remain ordinary undefined references and must reach undefined diagnostics.
pub fn unbind_unprovided_markers(resolution: &mut Resolution<'_>, dsos: &[bald_dynamic::SharedObject<'_>]) {
    let mut changed = false;
    let mut undefined = None;
    for &id in &resolution.start_stop_defined {
        let global = &mut resolution.globals[id.index()];
        if matches!(global.def, Definition::Dynamic { source, .. } if source == DynamicSource::UNRESOLVED)
            && !dsos.iter().any(|dso| dso.defs.contains_key(global.name()))
        {
            global.def = Definition::WeakUndef;
            global.rank = bald_resolve_types::RANK_UNDEF;
            let undefined: &mut FxHashSet<_> =
                undefined.get_or_insert_with(|| resolution.undefined.iter().copied().collect());
            if undefined.insert(id) {
                resolution.undefined.push(id);
            }
            changed = true;
        }
    }
    if changed {
        resolution
            .strong_dynamic_references
            .retain(|id| matches!(resolution.globals[id.index()].def, Definition::Dynamic { .. }));
    }
}
