use anyhow::{Context, Result, bail};
use bald_args_common::{Input, InputKind};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_input_expansion_group::RawGroup;
use bald_input_expansion_group::opening::{GroupEnds, InputModes};
use bald_input_expansion_group::path::{FilePath, retain_file_path, searched_library};
use bald_input_expansion_group::registry::Registry;
use bald_input_expansion_units::kind::{Kind, detect_kind};
use bald_input_expansion_units::{binary_input_at, expand_object, lazy_object, lto_unit};
use bald_input_libsearch::{LibrarySearch, probe};
use bald_input_load::{InputContext, mmap_input, mmap_input_meta_mode};
use bald_input_scan::scan_member_retained;
use bald_input_script::ImplicitScript;
use bald_input_shared::expand_shared_object;
use bald_input_types::{ExpandedInputs, RawInput};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use std::borrow::Cow;
use std::path::{Path, PathBuf};
pub fn expand_inputs<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
    preceding: &mut [RawInput<'link>],
) -> bald_error_core::Result<Vec<RawInput<'link>>> {
    let base = bald_input_rank::rank_after(preceding);
    expand_inputs_mode(par, input_context, inputs, lib_dirs, static_mode, Lengths::unpriced(), Some(base), &[])
        .map(|expanded| bald_input_dedup::without_preceding_dsos(expanded.units, preceding, input_context.lld()))
        .with_kind(ErrorKind::InvalidInput)
}
pub fn expand_inputs_with_stats<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
) -> bald_error_core::Result<ExpandedInputs<'link>> {
    expand_inputs_mode(par, input_context, inputs, lib_dirs, static_mode, Lengths::unpriced(), None, &[])
        .with_kind(ErrorKind::InvalidInput)
}
pub fn expand_inputs_with_format_events<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
    known_lengths: bool,
    events: &[bald_script_types::OutputFormatEvent],
) -> bald_error_core::Result<ExpandedInputs<'link>> {
    expand_inputs_priced(par, input_context, inputs, lib_dirs, static_mode, known_lengths, events, &|_| None)
}
/// The sizes a link priced for its command inputs at startup, by index.
pub type PricedSizes<'a> = dyn Fn(usize) -> Option<u64> + Sync + 'a;
/// Whether to prefer reads of known length, and the sizes startup priced.
#[derive(Clone, Copy)]
struct Lengths<'s> {
    prefer_known: bool,
    priced: &'s PricedSizes<'s>,
}
impl Lengths<'_> {
    fn unpriced() -> Self {
        Self { prefer_known: false, priced: &|_| None }
    }
}
/// [`expand_inputs_with_format_events`], scheduling by the sizes `sizes`
/// knows instead of stat'ing those inputs again.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn expand_inputs_priced<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
    known_lengths: bool,
    events: &[bald_script_types::OutputFormatEvent],
    sizes: &PricedSizes,
) -> bald_error_core::Result<ExpandedInputs<'link>> {
    let lengths = Lengths { prefer_known: known_lengths, priced: sizes };
    expand_inputs_mode(par, input_context, inputs, lib_dirs, static_mode, lengths, None, events)
        .with_kind(ErrorKind::InvalidInput)
}
#[derive(Clone, Copy)]
struct ExpansionPath<'link> {
    path: FilePath<'link>,
    dso_name: Option<&'link str>,
    as_needed: bool,
    copy_needed: bool,
    whole_archive: bool,
    binary: bool,
    lazy: bool,
    link_static: bool,
    rank: u32,
    grouped: bool,
    checks_entries: bool,
    script_applied: bool,
    remapped: bool,
}
/// The cell `bald_input_libsearch::check_input_format` takes; its
/// initializer reads one file head.
type FormatFallback = bald_par::Once<String>;
struct ExpansionContext<'work, 'link> {
    active: Option<&'work bald_input_script_depth::Active>,
    deep_stack: bool,
    source_inputs: &'work [Input<'link>],
    format_fallback: &'work FormatFallback,
    trailing: Option<(&'work Input<'link>, u32)>,
    deferred_floor: &'work bald_par::Once<Option<u32>>,
    input: &'work InputContext<'link>,
    libraries: &'work LibrarySearch<'work>,
    static_mode: bool,
    prefer_known_len: bool,
    stat_len: Option<(&'work str, usize)>,
    dependency_group: (usize, usize),
    remap_position: usize,
    after_default: bool,
    memory: Option<&'work bald_script_types::memory::Memory>,
}
struct OpenedGroups<'link> {
    ranks: Vec<u32>,
    groups: Vec<Result<RawGroup<'link>>>,
    literal_bindings: Option<bald_input_script::registration::Bindings>,
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn open_groups<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
    lengths: Lengths<'_>,
    after: Option<u32>,
    serial: bool,
) -> Result<OpenedGroups<'link>> {
    let Lengths { prefer_known: prefer_known_len, priced: sizes } = lengths;
    let ranks = bald_input_rank::scan_ranks(inputs, after.unwrap_or(0));
    let libraries = LibrarySearch::for_inputs(lib_dirs, input_context, inputs);
    let deferred_floor = bald_par::Once::new();
    let format_fallback = FormatFallback::new();
    let context = ExpansionContext {
        active: None,
        deep_stack: false,
        source_inputs: inputs,
        format_fallback: &format_fallback,
        trailing: inputs.last().zip(ranks.last()).map(|(input, &rank)| (input, rank)),
        deferred_floor: &deferred_floor,
        input: input_context,
        libraries: &libraries,
        static_mode,
        prefer_known_len,
        stat_len: None,
        dependency_group: (input_context.begin_dependency_batch(), 0),
        remap_position: 0,
        after_default: false,
        memory: input_context.script_memory().and_then(|order| order.initial.as_ref()),
    };
    let resolve = |par: &bald_par::Par, index: usize, libraries: &LibrarySearch<'_>, binary| {
        let input = (&inputs[index], &ranks[index], index, binary);
        resolve_input(par, input_context, static_mode, input, libraries)
    };
    let _prefetch = (!serial && inputs.len() >= bald_input_prefetch::MIN_INPUTS).then(|| {
        bald_input_prefetch::start(
            inputs
                .iter()
                .filter_map(|input| match &input.kind {
                    InputKind::File(path) => Some(PathBuf::from(&**path)),
                    InputKind::NativeFile(_)
                    | InputKind::ScriptFile(_)
                    | InputKind::Lib(_)
                    | InputKind::Framework(_) => None,
                })
                .collect(),
        )
    });
    let expand_one = |par: &bald_par::Par, index: usize, stat_len| -> Result<RawGroup<'link>> {
        let input = (&inputs[index], &ranks[index]);
        if let InputKind::ScriptFile(file) = &input.0.kind
            && file.producer
        {
            return Ok(RawGroup::producer(file, input.0, *input.1));
        }
        let input = resolve(par, index, &libraries, input.0.binary)?;
        let context = ExpansionContext {
            dependency_group: (context.dependency_group.0, index),
            remap_position: index,
            stat_len,
            ..context
        };
        if input.binary && !input.script_applied {
            input_context.note_dependency_order(input.path.as_path(), context.dependency_group);
            return binary_input_at(par, input_context, input.path, input.rank, index, input.remapped);
        }
        expand_path(par, input, &context, 0, &mut { input.rank })
    };
    // With one lane there is no work to overlap with a large input. Keep
    // command order and avoid querying every file just to schedule the lane.
    let mut groups: Vec<Result<RawGroup<'link>>> =
        if serial || (rayon::current_thread_index().is_some() && rayon::current_num_threads() == 1) {
            (0..inputs.len()).map(|index| expand_one(par, index, None)).collect()
        } else {
            if inputs.len() >= bald_input_largest_first::LARGEST_FIRST_INPUTS {
                bald_input_largest_first::largest_first(par, input_context, inputs, &expand_one, sizes)
            } else {
                par.into_iter(0..inputs.len()).map_par(|par, index| expand_one(par, index, None)).collect()
            }
        };
    let mut script_dirs = input_context.script_search_dirs();
    let mut memory = context.memory.cloned();
    let mut memory_cursor = 0;
    let mut modes = InputModes::new(input_context.script_format.modes());
    let corrected = after.is_none().then(|| modes.target_inputs(inputs, &groups)).flatten();
    let search = corrected.as_deref().map(|inputs| LibrarySearch::for_inputs(lib_dirs, input_context, inputs));
    let libraries = search.as_ref().unwrap_or(&libraries);
    let fallback = FormatFallback::new();
    let context = match corrected.as_deref() {
        Some(source_inputs) => ExpansionContext { libraries, source_inputs, format_fallback: &fallback, ..context },
        None => context,
    };
    for (index, group) in groups.iter_mut().enumerate() {
        let input = &inputs[index];
        let mut binary = input.binary;
        if after.is_none() {
            binary = modes.binary(index, input);
            let retry = corrected.is_some()
                && (matches!(input.kind, InputKind::Lib(_))
                    || matches!(group, Ok(RawGroup::Script(..)) | Err(_))
                        && !matches!(&input.kind, InputKind::ScriptFile(file) if file.producer));
            if binary != input.binary || retry {
                input_context.forget_search_dirs(index);
                let current = ExpansionContext {
                    remap_position: index,
                    dependency_group: (context.dependency_group.0, index),
                    ..context
                };
                *group = resolve(par, index, libraries, binary)
                    .and_then(|input| expand_path(par, input, &current, 0, &mut { input.rank }));
                script_dirs = input_context.script_search_dirs();
            }
            modes.observe(group);
        }
        if let Some(order) = input_context.script_memory() {
            order.advance(&mut memory_cursor, index, &mut memory).map_err(anyhow::Error::msg)?;
        }
        if (group.is_ok() && !matches!(group, Ok(RawGroup::Script(..))))
            || matches!(&inputs[index].kind, InputKind::ScriptFile(file) if file.producer)
        {
            continue;
        }
        let limit = script_dirs.partition_point(|&(position, _)| position < index);
        if memory.is_none()
            && (limit == 0
                || group.as_ref().is_ok_and(|g| g.search_dirs_redundant(libraries.dirs(), &script_dirs[..limit])))
        {
            if let Ok(group) = group {
                group.observe_memory(&mut memory);
            }
            continue;
        }
        let search = libraries.extended(script_dirs[..limit].iter().map(|(_, dir)| dir.clone()));
        let searched = ExpansionContext {
            libraries: &search,
            memory: memory.as_ref(),
            dependency_group: (context.dependency_group.0, index),
            remap_position: index,
            ..context
        };
        input_context.forget_search_dirs(index);
        *group = resolve(par, index, &search, binary)
            .and_then(|input| expand_path(par, input, &searched, 0, &mut { input.rank }));
        if let Ok(group) = group {
            group.observe_memory(&mut memory);
        }
        script_dirs = input_context.script_search_dirs();
    }
    if let Some(order) = input_context.script_memory() {
        order.advance(&mut memory_cursor, inputs.len(), &mut memory).map_err(anyhow::Error::msg)?;
    }
    let mut literal_bindings = None;
    if let Some(registry) = Registry::new(&mut groups, inputs)? {
        let (positions, script_dirs): (Vec<_>, Vec<_>) = input_context.script_search_dirs().into_iter().unzip();
        let base_dirs = libraries.dirs().len();
        let all_dirs: Vec<_> = libraries.dirs().iter().cloned().chain(script_dirs).collect();
        literal_bindings = Some(registry.complete(|index, pending, rank, cursor| {
            let limit = if pending.explicit {
                positions.partition_point(|&position| position <= index)
            } else {
                positions.len()
            };
            let dirs = &all_dirs[..base_dirs + limit];
            let libraries = context.libraries.extended(dirs[base_dirs..].iter().cloned());
            let searched = ExpansionContext {
                libraries: &libraries,
                dependency_group: (context.dependency_group.0, index),
                remap_position: index,
                ..context
            };
            let resolved = std::iter::once(pending.path.clone())
                .chain(dirs.iter().map(|dir| dir.join(&pending.path)))
                .find_map(|candidate| probe(input_context, candidate).ok())
                .unwrap_or(pending.path);
            let mode = pending.mode;
            input_context.check_not_output(&pending.registration.to_string_lossy(), &resolved)?;
            expand_path(
                par,
                ExpansionPath {
                    path: retain_file_path(input_context.storage(), resolved),
                    dso_name: None,
                    as_needed: mode.as_needed,
                    copy_needed: mode.copy_needed,
                    whole_archive: mode.whole_archive,
                    binary: mode.binary,
                    lazy: mode.lazy,
                    link_static: mode.link_static,
                    rank,
                    grouped: mode.grouped,
                    checks_entries: false,
                    script_applied: false,
                    remapped: false,
                },
                &searched,
                mode.depth + 1,
                cursor,
            )
        })?);
    }
    Ok(OpenedGroups { ranks, groups, literal_bindings })
}
/// Read inputs up to LLD's output-option checks. Keep a result per input
/// so the driver can report symbol donors at their original positions.
#[cold]
pub fn rejected_elf_inputs<'arg: 'link, 'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    directories: &[PathBuf],
) -> Result<Vec<Result<()>>> {
    let opened = open_groups(par, context, inputs, directories, false, Lengths::unpriced(), None, true)?;
    Ok(opened.groups.into_iter().map(|group| group.map(drop)).collect())
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn expand_inputs_mode<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    inputs: &[Input<'arg>],
    lib_dirs: &[PathBuf],
    static_mode: bool,
    lengths: Lengths<'_>,
    after: Option<u32>,
    format_events: &[bald_script_types::OutputFormatEvent],
) -> Result<ExpandedInputs<'link>> {
    let collect_stats = after.is_none();
    let OpenedGroups { mut ranks, mut groups, literal_bindings } =
        open_groups(par, input_context, inputs, lib_dirs, static_mode, lengths, after, false)?;
    let cap = groups.iter().map(|g| g.as_ref().map_or(0, RawGroup::len)).sum();
    let object_bytes = if collect_stats {
        groups.iter().fold(0u64, |bytes, group| bytes.saturating_add(group.as_ref().map_or(0, RawGroup::object_bytes)))
    } else {
        0
    };
    let mut out = Vec::with_capacity(cap);
    let mut group_ends = GroupEnds::new(inputs, &groups);
    let mut scripts = Vec::new();
    let storage = input_context.storage();
    let mut renumber = bald_input_rank::Renumber::default();
    let mut deferred = Vec::new();
    let mut formats = format_events.iter().cloned().peekable();
    if storage.overlap_debug() && RawGroup::finish_debug_early(&groups) {
        par.iter_mut(&mut groups).for_each(RawGroup::finish_debug);
    }
    if collect_stats && groups.iter().filter(|group| group.is_err()).nth(1).is_some() {
        let mut remaining = groups.into_iter();
        let first = remaining.find_map(Result::err).context("missing input failure")?;
        return Err(bald_input_errors::report(input_context, first, remaining));
    }
    for (index, g) in groups.into_iter().enumerate() {
        if !format_events.is_empty() {
            bald_input_script::push_format_events(&mut formats, index, true, &mut scripts);
        }
        let mut g = g?;
        let before = out.len();
        group_ends.before(inputs[index].group, before);
        if !input_context.lld()
            && !inputs[index].script_applied
            && matches!(&g, RawGroup::Script(_, _, scripts, _) if scripts.iter().any(ImplicitScript::places_sections))
        {
            g.defer_externs(before, &mut scripts);
            deferred.push((index, before, g));
            continue;
        }
        g.place(storage, &mut ranks[index], &mut renumber, &mut out, &mut scripts)?;
        group_ends.after(inputs[index].group, before, out.len());
    }
    let deferred_start = scripts.len();
    for (index, opening, g) in deferred {
        let before = out.len();
        g.place(storage, &mut ranks[index], &mut renumber, &mut out, &mut scripts)?;
        // The script's layout replay stays deferred, but earlier explicit
        // commands at this argument boundary still precede the next archive.
        ranks[index] = u32::try_from(opening).context("too many expanded inputs")?;
        group_ends.after(inputs[index].group, before, out.len());
    }
    if !format_events.is_empty() {
        bald_input_script::push_format_events(&mut formats, inputs.len(), true, &mut scripts);
        anyhow::ensure!(formats.peek().is_none(), "script format event exceeds input list");
    }
    group_ends.assign(inputs, &mut scripts);
    input_context.record_trace_inputs(&out, || bald_input_script::trace_names(&scripts, deferred_start, &ranks));
    let dedup_bytes = if literal_bindings.is_some() { 0 } else { object_bytes };
    let removed =
        bald_input_expansion_group::deduplicate(input_context.lld(), &mut out, dedup_bytes, &mut ranks, &mut scripts);
    if let Some(bindings) = literal_bindings {
        scripts.push(ImplicitScript { bindings: Some(bindings), ..Default::default() });
    }
    Ok(ExpandedInputs {
        input_positions: ranks,
        units: out,
        object_bytes: object_bytes.saturating_sub(removed),
        scripts,
    })
}
#[inline(always)]
fn resolve_input<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    static_mode: bool,
    (input, &rank, position, binary): (&Input<'arg>, &u32, usize, bool),
    libraries: &LibrarySearch<'_>,
) -> Result<ExpansionPath<'link>> {
    let (p, dso_name): (FilePath<'link>, Option<&'link str>) = match &input.kind {
        InputKind::File(Cow::Borrowed(p)) => (FilePath::Text(p), None),
        InputKind::NativeFile(path) => (FilePath::Native(input_context.storage().retain(path.clone())), None),
        InputKind::File(Cow::Owned(p)) => (FilePath::Text(input_context.storage().retain(p.clone()).as_str()), None),
        InputKind::Lib(name) => {
            let mapped = if input_context.lld() {
                Cow::Borrowed(Path::new(name.as_str()))
            } else {
                input_context.remap_path_at(Path::new(name.as_str()), position)
            };
            let name = mapped.to_string_lossy();
            if name == "NUL" && matches!(mapped, Cow::Owned(_)) {
                return Ok(ExpansionPath {
                    path: FilePath::Text(""),
                    dso_name: None,
                    as_needed: false,
                    copy_needed: false,
                    whole_archive: false,
                    binary: false,
                    lazy: false,
                    link_static: false,
                    rank,
                    grouped: false,
                    checks_entries: false,
                    script_applied: false,
                    remapped: true,
                });
            }
            let search = libraries.for_input(input_context, binary);
            let resolved =
                search.find(par, input_context, &name, input.link_static || (static_mode && input_context.lld()))?;
            if let Some(paths) = &input_context.raw_libraries {
                paths.with(|found| {
                    if binary {
                        found.insert(position, resolved.clone());
                    } else {
                        found.remove(&position);
                    }
                });
            }
            searched_library(input_context.storage(), &name, resolved, input_context.lld())
        }
        InputKind::ScriptFile(file) => {
            // GNU looked for a script's INPUT name here, then along the
            // library path: a file appearing earlier there changes the link.
            if !input_context.lld() && !file.producer && !file.literal && file.registration.is_relative() {
                let dirs = libraries.dirs().iter().map(|dir| dir.join(&file.registration));
                for candidate in std::iter::once(file.registration.clone()).chain(dirs) {
                    if candidate == file.path || probe(input_context, candidate).is_ok() {
                        break;
                    }
                }
            }
            (retain_file_path(input_context.storage(), file.path.clone()), None)
        }
        InputKind::Framework(name) => {
            bail!("-framework {name} is a Mach-O option, but this is an ELF link")
        }
    };
    Ok(ExpansionPath {
        path: p,
        dso_name,
        as_needed: input.as_needed,
        copy_needed: input.copy_needed,
        whole_archive: input.whole_archive,
        binary,
        lazy: input.lazy,
        link_static: input.link_static,
        rank,
        grouped: input.group != 0,
        checks_entries: !input.direct,
        script_applied: input.script_applied,
        remapped: !input_context.lld() && matches!(input.kind, InputKind::Lib(_)),
    })
}
/// Whether a file's name says it is an object, archive or shared library
/// (`.o`, `.obj`, `.a`, `.so`, `.so.N...`), so that reading it as an empty
/// script more likely hides a truncated file than a deliberate one.
fn looks_like_object_name(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else { return false };
    if [".o", ".obj", ".a", ".so"].iter().any(|suffix| name.len() > suffix.len() && name.ends_with(suffix)) {
        return true;
    }
    name.rsplit_once(".so.").is_some_and(|(stem, version)| {
        !stem.is_empty() && version.split('.').all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
    })
}
/// Sysroot membership is lazy and specific to the spelling of one script.
struct ScriptResolver<'a, 'link, P> {
    input: &'a InputContext<'link>,
    path: P,
    inside: std::cell::OnceCell<bool>,
}
impl<'a, 'link, P: AsRef<Path>> ScriptResolver<'a, 'link, P> {
    fn new(input: &'a InputContext<'link>, path: P) -> Self {
        Self { input, path, inside: std::cell::OnceCell::new() }
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.input.script_input_path(self.path.as_ref(), path, &self.inside)
    }
}

fn expand_input_script<'link>(
    par: &bald_par::Par,
    input: ExpansionPath<'link>,
    data: &'link [u8],
    context: &ExpansionContext<'_, 'link>,
    depth: u32,
    cursor: &mut u32,
) -> Result<RawGroup<'link>> {
    let ExpansionPath { path, as_needed, whole_archive, link_static, mut rank, grouped, lazy, checks_entries, .. } =
        input;
    let input_parent = match (context.input.lld(), input.script_applied) {
        (true, _) => bald_script_text::script_parent(path.as_path()),
        (false, true) => Path::new("").into(),
        (false, false) => bald_script_text::gnu_script_parent(path.as_path()),
    };
    let parsed_dirs = std::rc::Rc::new(std::cell::RefCell::new(Vec::<PathBuf>::new()));
    let included = std::cell::RefCell::new(std::collections::BTreeMap::new());
    let load = |name: &Path| -> bald_error_core::Result<Vec<u8>> {
        let found = context.libraries.find_included(context.input, name, &parsed_dirs.borrow());
        let found = found.unwrap_or_else(|| PathBuf::from(name));
        let text = mmap_input(par, context.input, &found)
            .map(|data| data.to_vec())
            .with_context(|| format!("cannot read INCLUDEd script {}", found.display()))
            .with_kind(ErrorKind::Environment)?;
        included.borrow_mut().insert(name.as_os_str().to_owned(), ScriptResolver::new(context.input, found));
        Ok(text)
    };
    if data.is_empty() && !input.script_applied && looks_like_object_name(path.as_path()) {
        context.input.warn(format_args!(
            "{}: empty file treated as an empty linker script; was it truncated?",
            path.as_path().display()
        ));
    }
    let Some(mut script) = bald_input_script::parse_with_memory_and_dirs(
        data,
        Some(&load),
        context.input.lld(),
        context.input.script_pages(),
        if input.script_applied { None } else { context.memory },
        context.input.script_search_dirs_enabled().then(|| parsed_dirs.clone()),
        input.script_applied && input.binary,
    )
    .with_context(|| format!("{}: invalid linker script", path.as_path().display()))?
    else {
        bail!("{}: unrecognized file type", path.as_path().display());
    };
    // GNU ld's warning for an implicit script with output sections; lld gives none.
    if !input.script_applied
        && !context.input.lld()
        && script.sections.as_ref().is_some_and(|sections| bald_script_overwrite::warns_positional(sections.commands()))
    {
        context.input.warn(format_args!("{} contains output sections; did you forget -T?", path.as_path().display()));
    }
    if !context.input.script_search_dirs_enabled() {
        // -nostdlib: GNU ld and lld ignore SEARCH_DIR, also for the script's own INPUT and GROUP.
        script.search_dirs.clear();
        script.inputs.iter_mut().for_each(|entry| entry.search_dirs = 0);
    }
    if !input.script_applied
        && (depth != 0 || checks_entries || input.dso_name.is_some())
        && !context.input.lld()
        && script
            .sections
            .as_ref()
            .is_some_and(|sections| sections.commands().iter().any(|command| command.output().is_some()))
    {
        bail!("{}: file format not recognized", path.as_path().display());
    }
    if !input.script_applied && (depth != 0 || checks_entries || input.dso_name.is_some()) {
        bald_input_libsearch::check_input_format(
            &script,
            context.input,
            context.source_inputs,
            context.format_fallback,
        )
        .with_context(|| format!("{}: incompatible input script", path.as_path().display()))?;
    }
    let literals = if !input.script_applied && !context.input.lld() {
        bald_input_script::registration::literals(&script)?
    } else {
        Vec::new()
    };
    let mut output = context.input.lld().then(|| script.output.take()).flatten();
    let output_after = script.output_after_inputs;
    let input_count = script.inputs.len();
    let formats = if context.input.lld() { std::mem::take(&mut script.output_formats) } else { Vec::new() };
    let mut formats = formats.into_iter().peekable();
    let mut next_directive = bald_input_script::next_directive(&mut formats, output.is_some(), output_after);
    let mut memory =
        bald_script_types::memory::Memory::capture(script.sections.as_ref()).or_else(|| context.memory.cloned());
    let (mut scripts, command_order) = bald_input_script::ordered_directives(
        path.name(context.input.storage()),
        &mut script,
        input.script_applied,
        context.input.lld(),
        context.dependency_group.1,
    );
    let after_default = bald_input_script::opening::inherit(&mut scripts, context.after_default, context.input.lld());
    let context = &ExpansionContext {
        after_default,
        remap_position: if !input.script_applied && !context.input.lld() { usize::MAX } else { context.remap_position },
        ..*context
    };
    let mut rank_bias = 0;
    if depth == 0
        && !input.script_applied
        && !context.input.lld()
        && command_order.is_none()
        && literals.is_empty()
        && !script.inputs.is_empty()
        && scripts.iter().any(ImplicitScript::places_sections)
        && let Some(floor) = *context.deferred_floor.get_or_init({
            let (input, trailing) = (context.input, context.trailing);
            let position = context.source_inputs.len().saturating_sub(1);
            move || bald_input_expansion_group::path::trailing_object_floor(input, trailing, position)
        })
        && rank.checked_add(2).is_some_and(|rank| rank < floor)
    {
        rank_bias = floor - rank;
        rank = floor;
        *cursor = floor;
    }
    let mut groups = bald_input_script::opening::Groups::default();
    let mut units = Vec::new();
    let mut object_bytes = 0u64;
    let mut nested_scripts = false;
    let (libraries, searched);
    if !context.input.lld() {
        context.input.note_search_dirs(rank, context.dependency_group.1, &script.search_dirs);
    }
    let context = match script.search_dirs.is_empty() || context.input.lld() {
        true => context,
        false => {
            let dirs = script.search_dirs.iter().map(|dir| context.input.expand_search_dir(dir));
            libraries = context.libraries.extended(dirs);
            searched = ExpansionContext { libraries: &libraries, ..*context };
            &searched
        }
    };
    let mut registrations = (!context.input.lld()).then(|| bald_input_script::registration::Plan {
        rank_bias,
        explicit: input.script_applied,
        inputs: Vec::with_capacity(script.inputs.len()),
        literals,
        opened: None,
        at: 0,
        mode: bald_input_script::registration::Mode::final_flags(
            context.input.literal_input_mode().unwrap_or(bald_args_common::NamedFilePosition {
                index: 0,
                as_needed: false,
                whole_archive: false,
                lazy: false,
                binary: false,
                link_static: false,
            }),
            rank,
            depth,
        ),
    });
    if registrations.is_some() && scripts.is_empty() {
        scripts.push(ImplicitScript::default());
    }
    let base_context = context;
    let mut local_search = None;
    let mut search_effects = Vec::new();
    let mut search_count = 0;
    let append_dirs = |search: &mut Option<LibrarySearch<'static>>, effects: &mut Vec<PathBuf>, dirs: &[PathBuf]| {
        if dirs.is_empty() {
            return;
        }
        let search = search.get_or_insert_with(|| base_context.libraries.extended([]));
        for dir in dirs {
            search.push_dir(base_context.input.expand_search_dir(dir));
            effects.push(dir.clone());
        }
    };
    let position = context.dependency_group.1;
    let mut known_dirs = 0;
    if !context.input.lld() {
        context.libraries.with_noted(context.input, position, &mut known_dirs);
    }
    let included = included.into_inner();
    let main_script = ScriptResolver::new(context.input, path.as_path());
    let mut ranks = bald_input_rank::EntryRanks::new(grouped.then_some(rank));
    for (index, mut entry) in script.inputs.into_iter().enumerate() {
        if base_context.input.lld() {
            let count = entry.search_dirs;
            append_dirs(&mut local_search, &mut search_effects, &script.search_dirs[search_count..count]);
            search_count = count;
        }
        let searched;
        let context = if let Some(search) = local_search.as_ref() {
            searched = ExpansionContext { libraries: search, ..*base_context };
            &searched
        } else {
            base_context
        };
        if !context.input.lld()
            && (entry.quoted || !entry.path.as_os_str().as_encoded_bytes().starts_with(b"-l"))
            && let Cow::Owned(mapped) = context.input.remap_path_at(&entry.path, context.remap_position)
        {
            if mapped == Path::new("NUL") {
                continue;
            }
            entry.path = mapped;
        }
        groups.enter(entry.group, units.len(), &mut scripts);
        if index == next_directive {
            if index == output_after {
                bald_input_script::push_output_directive(&mut scripts, &mut output);
            }
            bald_input_script::push_format_events(&mut formats, index, input.script_applied, &mut scripts);
            next_directive = bald_input_script::next_directive(&mut formats, output.is_some(), output_after);
        }
        let at = ranks.next(entry.group, cursor).context("too many inputs to order")?;
        let storage = context.input.storage();
        let libraries = context.libraries.for_input(context.input, entry.binary);
        let (resolved, dso_name) = if let Some(lib) = (context.input.lld() || !entry.quoted)
            .then(|| entry.path.as_os_str().as_encoded_bytes().strip_prefix(b"-l"))
            .flatten()
        {
            #[cfg(unix)]
            let lib = <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(lib);
            #[cfg(not(unix))]
            let lib = std::ffi::OsStr::new(std::str::from_utf8(lib).ok().context("a library's name is not Unicode")?);
            // GNU ld takes `=` for the sysroot in these names too.
            let rooted = (!context.input.lld() && matches!(lib.as_encoded_bytes().first(), Some(b'=' | b'$')))
                .then(|| context.input.expand_search_dir(Path::new(lib)));
            let lib = rooted.as_ref().map_or(lib, |path| path.as_os_str());
            let mapped = if context.input.lld() {
                Cow::Borrowed(Path::new(lib))
            } else {
                context.input.remap_path_at(Path::new(lib), context.remap_position)
            };
            if matches!(mapped, Cow::Owned(_)) && mapped == Path::new("NUL") {
                continue;
            }
            let lib = mapped.as_os_str();
            let found = libraries.find_native(
                par,
                context.input,
                lib,
                link_static || (context.static_mode && context.input.lld()),
            )?;
            let (path, identity) = searched_library(storage, &lib.to_string_lossy(), found, context.input.lld());
            (path, identity)
        } else {
            let included =
                entry.include.as_ref().filter(|_| context.input.lld()).and_then(|name| included.get(name.as_os_str()));
            let direct = match included {
                Some(script) => script.resolve(&entry.path),
                None => main_script.resolve(&entry.path),
            };
            // A rooted name is not searched for either, also if `--sysroot` is relative.
            let (resolved, searched) = if direct.is_absolute() || entry.path.is_absolute() {
                (probe(context.input, direct).unwrap_or_else(|path| path), false)
            } else {
                let parent = if let Some(script) = included {
                    bald_script_text::script_parent(&script.path)
                } else {
                    Cow::Borrowed(&*input_parent)
                };
                let local = if parent.as_os_str() == "." {
                    let mut local = PathBuf::with_capacity(entry.path.as_os_str().len() + 2);
                    local.push(parent);
                    local.push(&entry.path);
                    local
                } else {
                    parent.join(&entry.path)
                };
                libraries.search_script_input(par, context.input, &entry.path, local, direct)
            };
            if checks_entries {
                context.input.check_not_output(&entry.path.to_string_lossy(), &resolved)?;
            }
            if searched && context.input.lld() {
                searched_library(storage, "", resolved, true)
            } else {
                (retain_file_path(storage, resolved), None)
            }
        };
        let nested = ExpansionContext { memory: memory.as_ref(), ..*context };
        let group = expand_path(
            par,
            ExpansionPath {
                path: resolved,
                dso_name,
                as_needed: as_needed || entry.as_needed,
                copy_needed: input.copy_needed,
                whole_archive,
                binary: entry.binary,
                lazy,
                link_static,
                rank: at,
                grouped: grouped || entry.group != 0,
                checks_entries: false,
                script_applied: false,
                remapped: !context.input.lld(),
            },
            &nested,
            depth + 1,
            cursor,
        )
        .map_err(|e| bald_input_script::missing(e, context.input.lld(), path.as_path(), entry.include.as_deref()))?;
        nested_scripts |= matches!(group, RawGroup::Script(..));
        if base_context.input.lld()
            && let RawGroup::Script(_, _, child_scripts, _) = &group
            && let Some(dirs) = child_scripts.first().and_then(|script| script.replay_search_dirs.as_deref())
        {
            append_dirs(&mut local_search, &mut search_effects, dirs);
        }
        if !base_context.input.lld() && matches!(group, RawGroup::Script(..)) {
            // GNU ld also searches the directories of a nested script for every later name.
            let search = local_search.as_ref().unwrap_or(base_context.libraries);
            local_search = search.with_noted(base_context.input, position, &mut known_dirs).or(local_search);
        }
        group.observe_memory(&mut memory);
        if let Some(plan) = &mut registrations {
            plan.inputs.push(bald_input_script::registration::Entry {
                path: entry.path,
                units: units.len()..units.len() + if matches!(group, RawGroup::Script(..)) { 0 } else { group.len() },
            });
        }
        object_bytes = object_bytes.saturating_add(group.object_bytes());
        group.push_into(&mut units, &mut scripts);
        if command_order.is_some() {
            bald_input_script::CommandOrder::push_after(&command_order, index, &mut scripts);
            bald_input_script::CommandOrder::load_after(&command_order, index, units.len(), &mut scripts);
        }
    }
    if let Some(mut plan) = registrations {
        plan.at = units.len();
        scripts[0].registration = Some(Box::new(plan));
    }
    groups.finish(units.len(), &mut scripts);
    bald_input_script::push_output_directive(&mut scripts, &mut output);
    bald_input_script::push_format_events(&mut formats, input_count, input.script_applied, &mut scripts);
    if context.input.lld() {
        search_effects.extend(script.search_dirs[search_count..].iter().cloned());
        if depth == 0 {
            context.input.note_search_dirs(rank, context.dependency_group.1, &search_effects);
        }
    }
    if context.input.lld() && depth != 0 && !search_effects.is_empty() && scripts.is_empty() {
        scripts.push(ImplicitScript::default());
    }
    if (context.input.lld() && depth != 0
        || depth == 0 && !input.script_applied && !nested_scripts && included.is_empty())
        && let Some(first) = scripts.first_mut()
    {
        first.replay_search_dirs = Some(if context.input.lld() { search_effects } else { script.search_dirs });
    }
    Ok(RawGroup::Script(units, object_bytes, scripts, *cursor))
}
fn expand_path<'link>(
    par: &bald_par::Par,
    input: ExpansionPath<'link>,
    context: &ExpansionContext<'_, 'link>,
    depth: u32,
    cursor: &mut u32,
) -> Result<RawGroup<'link>> {
    if depth == 8 && !context.deep_stack {
        let context = ExpansionContext { deep_stack: true, ..*context };
        #[expect(
            clippy::disallowed_methods,
            reason = "a root: deep expansion continues on a fresh thread with a larger stack"
        )]
        return bald_stack_work::run::<_, { 64 * 1024 * 1024 }>(|| {
            bald_par::Par::enter(|par| expand_path(par, input, &context, depth, cursor))
        })
        .context("cannot allocate implicit-script expansion stack")?;
    }
    context.input.note_dependency_order(input.path.as_path(), context.dependency_group);
    let ExpansionPath {
        path, dso_name, as_needed, copy_needed, whole_archive, grouped, link_static, lazy, rank, ..
    } = input;
    if depth > 8192 {
        bail!("{}: linker scripts nested too deeply", path.as_path().display());
    }
    // A -T script's binary flag governs its entries.
    if input.binary && !input.script_applied {
        return binary_input_at(par, context.input, path, rank, context.remap_position, input.remapped);
    }
    let gnu_remap = !context.input.lld() && !input.remapped;
    let Some(mapped) = bald_input_expansion_group::path::opening_path(
        context.input,
        path.as_path(),
        input.remapped,
        context.remap_position,
    ) else {
        return Ok(RawGroup::Many(Vec::new(), 0));
    };
    let named = depth == 0 && dso_name.is_none();
    if gnu_remap {
        bald_input_expansion_group::path::note_remap(context.input, path.as_path(), &mapped);
    }
    let load = if input.remapped || gnu_remap { bald_input_load::mmap_resolved_input } else { mmap_input_meta_mode };
    let len = context.stat_len.filter(|&(stat, _)| depth == 0 && mapped.as_os_str() == stat).map(|(_, len)| len);
    let (data, time) =
        load(par, context.input, &mapped, (context.prefer_known_len, len), named, context.remap_position)?;
    let file_path = path;
    let path = path.name(context.input.storage());
    if file_path.native() {
        context.input.storage().note_native_name(path, file_path.as_path().as_os_str().as_encoded_bytes().to_vec(), 0);
    }
    let kind = detect_kind(data);
    match kind {
        Kind::Object | Kind::Bitcode if lazy => lazy_object(par, context.input, path, data, rank),
        Kind::Object => expand_object(par, context.input, path, data, time, rank, !file_path.native()),
        Kind::Archive | Kind::ThinArchive => bald_input_expansion_units::archive::expand(
            par,
            context.input,
            path,
            data,
            matches!(kind, Kind::ThinArchive),
            (whole_archive, as_needed, copy_needed, context.static_mode),
            (rank, grouped),
            (file_path.as_path(), context.remap_position),
        ),
        Kind::SharedObject => expand_shared_object(
            par,
            context.input,
            (path, file_path.native().then_some(file_path.as_path())),
            dso_name.map(str::as_bytes).unwrap_or_else(|| file_path.as_path().as_os_str().as_encoded_bytes()),
            (as_needed, copy_needed),
            data,
            context.static_mode || link_static,
            (rank, input.grouped),
        ),
        Kind::Bitcode => {
            let storage = context.input.storage();
            let scan = scan_member_retained(par, storage, path, data)?;
            Ok(RawGroup::One(lto_unit::<false>(storage, path, data, scan, (0, rank)), data.len() as u64))
        }
        Kind::Unknown => {
            let active = bald_input_script_depth::Active::default();
            let active = context.active.unwrap_or(&active);
            let mapped = context.input.remap_path_at(file_path.as_path(), context.remap_position);
            let _guard = active.enter(&context.input.resolve(&mapped))?;
            let context = ExpansionContext { active: Some(active), ..*context };
            expand_input_script(par, input, data, &context, depth, cursor)
        }
    }
}

#[cfg(unix)]
#[test]
fn script_memos_follow_their_own_path_and_linker_policy() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("root");
    std::fs::create_dir(&root).unwrap();
    let outside = temp.path().join("main.ld");
    std::fs::write(&outside, "").unwrap();
    let linked = root.join("include.ld");
    std::os::unix::fs::symlink(&outside, &linked).unwrap();
    let storage = bald_input_storage::LinkStorage::new();
    for lld in [false, true] {
        let context =
            InputContext::new(&storage, Default::default(), false, false, None).with_sysroot(Some(&root)).with_lld(lld);
        let main = ScriptResolver::new(&context, outside.as_path());
        let include = ScriptResolver::new(&context, linked.clone());
        let input = Path::new("/file.o");
        assert_eq!(main.resolve(input), input);
        assert_eq!(include.resolve(input), if lld { root.join("file.o") } else { input.to_owned() });
        assert_eq!(main.resolve(input), input);
        assert_eq!(main.resolve(Path::new("=/explicit.o")), root.join("explicit.o"));
    }
}
