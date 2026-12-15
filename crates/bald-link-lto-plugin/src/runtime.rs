//! Pre-codegen runtime extraction, using exact target membership rather than prefixes.
use anyhow::Result;
use bald_dynamic_library::library::DynamicLibrary;
use bald_input_load::{InputContext, mmap_input};
use bald_input_types::{GsymMeta, LazyKind, LazySym, RawInput};
use bald_resolve_extract::select_raw_with_options;
use bald_resolve_extract_demand::DemandCatalog;
use bald_resolve_extract_types::Roots;
use bald_resolve_extract_types::Selection;
use bald_script_name::Name;
use rustc_hash::FxHashSet;
use std::{
    ffi::{CStr, c_char},
    path::Path,
};
fn query(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    plugin: Option<&str>,
) -> Option<(FxHashSet<Vec<u8>>, DynamicLibrary)> {
    let parent = Path::new(plugin?).parent()?;
    let path = parent.join(if cfg!(windows) { "LTO.dll" } else { "libLTO.so" });
    let library = DynamicLibrary::loaded(&path)?;
    mmap_input(par, context, &path).ok()?;
    type Version = unsafe extern "C" fn() -> *const c_char;
    // LLVM 19 returns runtime symbols from a destroyed temporary vector.
    // Decline its optional hints and keep the existing target-aware fallback.
    let version = unsafe { library.symbol(c"lto_get_version".as_ptr()) };
    if !version.is_null() {
        let version: Version = unsafe { std::mem::transmute(version) };
        let version = unsafe { version() };
        if !version.is_null()
            && unsafe { CStr::from_ptr(version) }
                .to_bytes()
                .strip_prefix(b"LLVM version ")
                .is_some_and(|value| value.split(|&c| c == b'.').next() == Some(b"19"))
        {
            return None;
        }
    }
    type Query = unsafe extern "C" fn(*mut usize) -> *const *const c_char;
    // SAFETY: the stable libLTO C API returns a borrowed array while loaded.
    let pointer = unsafe { library.symbol(c"lto_runtime_lib_symbols_list".as_ptr()) };
    if pointer.is_null() {
        return None;
    }
    let function: Query = unsafe { std::mem::transmute(pointer) };
    let mut count = 0;
    let names = unsafe { function(&mut count) };
    if names.is_null() || count > 1_000_000 {
        return None;
    }
    let symbols = unsafe { std::slice::from_raw_parts(names, count) }
        .iter()
        .filter(|&&name| !name.is_null())
        .map(|&name| unsafe { CStr::from_ptr(name) }.to_bytes().to_vec())
        .collect();
    Some((symbols, library))
}
fn triple(raw: &[RawInput<'_>], live: impl IntoIterator<Item = bool>) -> Option<Vec<u8>> {
    raw.iter().zip(live).find_map(|(unit, live)| match unit {
        RawInput::Lto(input) if live => bald_llvm_irsymtab::target_triple(input.data)
            .map(<[u8]>::to_vec)
            .or_else(|| bald_llvm_irsymtab::bitstream::module_triple(input.data).ok().flatten()),
        RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
    })
}
// LLVMgold exports each __wrap_ function named by get_wrap_symbols,
// even when no input needs it. Native and __real_ references already
// reach the plugin through GNU resolution. Preserve barriers for IR
// originals and for libcalls the backend can introduce after resolution.
pub(super) fn gnu_barriers(raw: &[RawInput<'_>], wrap: &[String]) -> Option<Vec<String>> {
    let mut absent: FxHashSet<_> = wrap.iter().map(|s| s.as_bytes()).collect();
    // With just one name left, compare it directly instead of hashing
    // every IR name. Switch at most once across all modules.
    let mut last = (absent.len() == 1).then(|| wrap[0].as_bytes());
    for input in raw {
        let RawInput::Lto(ir) = input else { continue };
        if !bald_input_scan::is_bitcode(ir.data) {
            return None;
        }
        let mut symbols = ir.syms?.iter();
        if last.is_none() {
            for sym in symbols.by_ref() {
                if absent.remove(sym.name()) && absent.len() == 1 {
                    last = absent.iter().copied().next();
                    break;
                }
            }
        }
        if let Some(name) = last
            && symbols.any(|sym| sym.name() == name)
        {
            return None;
        }
    }
    let target = triple(raw, std::iter::repeat(true))?;
    bald_lto_runtime_symbols::remove_runtime_names(&target, &mut absent);
    (!absent.is_empty()).then(|| wrap.iter().filter(|s| !absent.contains(s.as_bytes())).cloned().collect())
}

/// GNU ld extracts a member for a libcall codegen adds too. Only members
/// with a weak definition the IR also has need care, so find those first by
/// the scan's name hashes, and read the target's libcalls only for them.
fn gnu_call_members(raw: &[RawInput<'_>], live: &[bool]) -> Vec<bool> {
    let hash = |meta: Option<&GsymMeta>, name| meta.map_or_else(|| bald_input_name::name_bytes_hash(name), |m| m.h);
    let mut ir_weak = FxHashSet::default();
    for (unit, live) in raw.iter().zip(live) {
        let RawInput::Lto(input) = unit else { continue };
        for (index, symbol) in input.syms.unwrap_or_default().iter().enumerate() {
            if *live && let LazySym::Def(name) = symbol {
                ir_weak.insert(hash(input.meta.get(index), name));
            }
        }
    }
    let (mut members, mut calls) = (Vec::new(), None);
    for (index, unit) in raw.iter().enumerate() {
        let RawInput::Member(member) = unit else { continue };
        let shares = |(row, meta): (usize, &GsymMeta)| match meta.lazy_kind() {
            Some(kind) => kind == LazyKind::Def && ir_weak.contains(&meta.h),
            None => {
                matches!(member.symbols.rows().get(row), Some(LazySym::Def(name)) if ir_weak.contains(&hash(None, name)))
            }
        };
        if ir_weak.is_empty() || !member.symbols.metadata().iter().enumerate().any(shares) {
            continue;
        }
        let calls = calls.get_or_insert_with(|| {
            bald_lto_runtime_symbols::runtime_names(&triple(raw, live.iter().copied()).unwrap_or_default(), None)
        });
        if member.symbols.rows().iter().filter_map(defined).any(|name| calls.contains(name)) {
            members.resize(raw.len(), false);
            members[index] = true;
        }
    }
    members
}
fn membership(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    raw: &[RawInput<'_>],
    live: &[bool],
    plugin: Option<&str>,
) -> (FxHashSet<Vec<u8>>, Option<DynamicLibrary>) {
    let triple = triple(raw, live.iter().copied());
    let (symbols, library) = query(par, context, plugin)
        .map_or_else(|| (None, None), |(symbols, library)| (Some(symbols.into_iter().collect()), Some(library)));
    let symbols = bald_lto_runtime_symbols::runtime_names(triple.as_deref().unwrap_or_default(), symbols);
    (symbols, library)
}
fn defined<'a>(symbol: &LazySym<'a>) -> Option<&'a [u8]> {
    match symbol {
        LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) => Some(name),
        LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => None,
    }
}
#[derive(Default)]
pub struct Runtime {
    pub names: Vec<Name>,
    pub _library: Option<DynamicLibrary>,
    pub calls: FxHashSet<Vec<u8>>,
    /// Raw inputs that are archive members defining a call LTO may extract.
    pub call_members: Vec<bool>,
}
pub struct Selected<'link> {
    pub why: Vec<bald_resolve_extract_types::WhyExtract<'link>>,
    pub selection: Selection,
    pub catalog: Option<DemandCatalog>,
    pub runtime: Runtime,
    pub after_plugin: FxHashSet<usize>,
    pub initial_kept: FxHashSet<usize>,
}
pub fn select<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    raw: &[RawInput<'link>],
    roots: Roots<'_>,
    plugin: Option<&str>,
    record: bool,
    globs: Option<(&[String], usize)>,
) -> Result<Option<Selected<'link>>> {
    // GNU's lenient backward extraction applies after optimization: an
    // unused IR reference may disappear before it needs any native member.
    let roots = Roots { skip_backward: roots.skip_backward || !roots.ld_lld, ..roots };
    let mut why = Vec::new();
    let mut catalog = None;
    let Some(mut selection) = select_raw_with_options(
        par,
        context.storage(),
        raw,
        roots,
        record.then_some(&mut why),
        Some(&mut catalog),
        globs,
    )?
    else {
        return Ok(None);
    };
    let common_rescan = !roots.ld_lld && bald_lto_rescan::common::needs_rescan(raw, &selection.live);
    let mut after_plugin = FxHashSet::default();
    let mut weak =
        if roots.ld_lld { Vec::new() } else { bald_lto_rescan::groups::weak_ir_references(raw, &selection.live) };
    if common_rescan || !weak.is_empty() {
        catalog = catalog
            .map(|catalog| catalog.initial_retention(par, context.storage().name_hash().keys(), raw, &selection.live));
    }
    let initial_kept: FxHashSet<_> =
        catalog.as_ref().into_iter().flat_map(|catalog| catalog.kept().iter().copied()).collect();
    if (common_rescan || !weak.is_empty())
        && let Some((first, member)) =
            raw.iter().zip(&selection.live).enumerate().find_map(|(i, (unit, live))| match unit {
                RawInput::Lto(unit) if *live => Some((i, unit.archive_name_len != 0)),
                RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
            })
    {
        // COMMON upgrades and shared-defined weak hooks in explicit groups
        // must choose their IR providers before codegen runs.
        if common_rescan {
            bald_input_rank::rescan_after_plugin(raw, first, member);
        }
        loop {
            let undefined: Vec<_> =
                roots.undefined.iter().cloned().chain(weak.iter().copied().map(Name::from)).collect();
            let forced: Vec<_> = roots.forced.iter().cloned().chain(weak.iter().copied().map(Name::from)).collect();
            let roots = Roots { undefined: &undefined, forced: &forced, ..roots };
            // Already claimed IR is eager during GNU's rescan. In particular,
            // its COMMON must not choose its own lazy archive row as an
            // upgrade and stop before an earlier archive's strong definition.
            let inputs: Vec<_> = raw
                .iter()
                .zip(&selection.live)
                .enumerate()
                .map(|(index, (unit, live))| {
                    match unit {
                        RawInput::Lto(input) if *live && input.lazy => {
                            let copy = bald_input_types::LtoUnit {
                                grouped: input.grouped.load(std::sync::atomic::Ordering::Relaxed).into(),
                                lazy: false,
                                ..**input
                            };
                            // SAFETY: metadata teardown never reads borrowed inputs.
                            RawInput::Lto(context.storage().with_arena(|arena| unsafe { arena.boxed_borrowed(copy) }))
                        }
                        RawInput::Member(input) if *live => {
                            // A previously extracted native member is irrevocable too.
                            // This eager summary is used only by the extractor, never
                            // submitted to an LTO plugin or reparsed as bitcode.
                            let copy = bald_input_types::LtoUnit {
                                read_until: input.read_until.load(std::sync::atomic::Ordering::Relaxed),
                                has_object_only: false,
                                grouped: input.grouped.load(std::sync::atomic::Ordering::Relaxed).into(),
                                archive_offset: None,
                                name: input.name,
                                archive_name_len: input.archive_name_len,
                                rank: input.rank,
                                data: input.data,
                                syms: Some(input.symbols.rows()),
                                meta: input.symbols.metadata(),
                                lazy: false,
                            };
                            // SAFETY: metadata teardown never reads borrowed inputs.
                            RawInput::Lto(context.storage().with_arena(|arena| unsafe { arena.boxed_borrowed(copy) }))
                        }
                        RawInput::Dso(input) if initial_kept.contains(&index) => {
                            let mut copy = input.clone();
                            copy.as_needed = false;
                            RawInput::Dso(copy)
                        }
                        RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => unit.clone(),
                    }
                })
                .collect();
            let mut previous_why = std::mem::take(&mut why);
            let next = select_raw_with_options(
                par,
                context.storage(),
                &inputs,
                roots,
                record.then_some(&mut why),
                Some(&mut catalog),
                globs,
            )?
            .unwrap();
            let round = Rescan::new(selection, next, raw.len())?;
            previous_why.extend(why.drain(..).filter(|reason| round.new_member(reason.member.index())));
            why = previous_why;
            let (merged, same) = round.finish(|index| {
                if common_rescan && matches!(raw[index], RawInput::Member(_)) {
                    after_plugin.insert(index);
                }
            });
            selection = merged;
            if same {
                break;
            }
            weak.extend(bald_lto_rescan::groups::weak_ir_references(raw, &selection.live));
            weak.sort_unstable();
            weak.dedup();
        }
    }
    let has_ir = raw.iter().zip(&selection.live).any(|(unit, live)| *live && matches!(unit, RawInput::Lto(_)));
    if !roots.ld_lld || !has_ir {
        let call_members = if has_ir { gnu_call_members(raw, &selection.live) } else { Vec::new() };
        let runtime = Runtime { call_members, ..Runtime::default() };
        return Ok(Some(Selected { why, selection, catalog, runtime, after_plugin, initial_kept }));
    }
    let (calls, library) = membership(par, context, raw, &selection.live, plugin);
    let mut defined_names = FxHashSet::default();
    for (unit, live) in raw.iter().zip(&selection.live) {
        match unit {
            RawInput::Object(object) => defined_names.extend(
                object.symbols[object.first_global..]
                    .iter()
                    .filter(|symbol| !symbol.is_undef())
                    .map(|symbol| object.sym_name(symbol))
                    .filter(|name| calls.contains(*name)),
            ),
            RawInput::Dso(dso) => defined_names.extend(dso.defs.keys().copied().filter(|name| calls.contains(*name))),
            RawInput::Lto(input) if *live => defined_names.extend(
                input
                    .syms
                    .iter()
                    .flat_map(|symbols| symbols.iter())
                    .filter_map(defined)
                    .filter(|name| calls.contains(*name)),
            ),
            RawInput::Lto(_) | RawInput::Member(_) => {}
        }
    }
    let mut libcalls = Vec::new();
    let mut call_members = vec![false; raw.len()];
    for (index, unit) in raw.iter().enumerate() {
        let (symbols, ir) = match unit {
            RawInput::Lto(input) if input.lazy => (input.syms.unwrap_or_default(), true),
            RawInput::Member(input) => (input.symbols.rows(), false),
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Dso(_) => continue,
        };
        for name in symbols.iter().filter_map(defined).filter(|name| calls.contains(*name)) {
            call_members[index] |= !ir;
            if defined_names.insert(name) && ir {
                libcalls.push(Name::from(name));
            }
        }
    }
    libcalls.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    if !libcalls.is_empty() {
        why.clear();
        selection = select_raw_with_options(
            par,
            context.storage(),
            raw,
            Roots { lto: bald_resolve_extract_types::LtoObjects { libcalls: &libcalls, ..roots.lto }, ..roots },
            record.then_some(&mut why),
            Some(&mut catalog),
            globs,
        )?
        .unwrap();
    }
    let mut retained = FxHashSet::default();
    let runtime = raw
        .iter()
        .zip(&selection.live)
        .filter_map(|(unit, live)| match unit {
            RawInput::Lto(input) if *live => Some(input.syms.unwrap_or_default()),
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
        })
        .flat_map(|symbols| symbols.iter())
        .filter_map(defined)
        .filter(|name| calls.contains(*name) && retained.insert(*name))
        .map(Name::from)
        .collect();
    let runtime = Runtime { names: runtime, _library: library, calls, call_members };
    Ok(Some(Selected { why, selection, catalog, runtime, after_plugin, initial_kept }))
}
/// The archive members selected before the plugin runs, by retained input.
pub struct ArchiveSelection {
    /// Optional public-index ordering; ordinary code generation retains physical positions.
    pub index_order: Option<Vec<usize>>,
    pub runtime: Runtime,
    pub catalog: Option<DemandCatalog>,
    pub live: Vec<bool>,
    /// When each member is extracted (from 1), as `Place::extracted`.
    pub extracted: Vec<u32>,
    /// Original raw positions, retained only for GNU conditional script facts.
    pub script_positions: Option<Vec<usize>>,
    /// Opening-time GNU script definitions preempt later claimed IR.
    pub script_provided: Option<Vec<(Vec<u8>, usize)>>,
    pub script_definitions: Vec<Vec<u8>>,
    pub after_plugin: Vec<usize>,
    /// Sparse original read frontiers, retained through GNU plugin selection.
    pub load_at: Vec<(usize, usize)>,
}
/// Preserve first-read DSO demand before reconsidering dropped libraries on the plugin rescan.
pub fn retain_shared(
    par: &bald_par::Par,
    storage: &bald_input_storage::LinkStorage,
    raw: &mut [RawInput<'_>],
    mut selection: Option<&mut ArchiveSelection>,
    roots: Roots<'_>,
) -> Vec<usize> {
    let mut unconditional = 0;
    let libraries: Vec<_> = raw
        .iter()
        .enumerate()
        .filter_map(|(index, unit)| match unit {
            RawInput::Dso(dso) if dso.as_needed => Some(index),
            RawInput::Dso(_) => {
                unconditional += 1;
                None
            }
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) => None,
        })
        .collect();
    if libraries.is_empty() {
        return Vec::new();
    }
    let live = selection.as_ref().map(|s| s.live.clone()).unwrap_or_else(|| vec![true; raw.len()]);
    let mut scan = selection.as_mut().and_then(|s| s.catalog.take()).and_then(|c| c.fresh_scan(raw));
    let keys = storage.name_hash().keys();
    if let Some(selection) = &selection {
        bald_lto_rescan::groups::restore_reads(par, keys, raw, &libraries, &live, &selection.load_at, &mut scan);
    }
    if !roots.wrap.is_empty() {
        let renames = bald_wrap_rename::build_wrap_rename(storage, roots.wrap);
        bald_resolve_extract_demand::DemandScan::with_renames(par, &mut scan, keys, &renames);
    }
    bald_lto_rescan::omit_root_ir_references(par, keys, raw, roots, &libraries, &live, &mut scan);
    bald_resolve_extract_held::rooted_ir_libraries(par, (keys, raw, None), roots, &libraries, &live, &mut scan);
    let versioned = libraries.iter().any(|&i| matches!(&raw[i], RawInput::Dso(dso) if dso.has_version_definitions));
    let first_read = (versioned && bald_resolve_extract_types::demand::distinct_group_reads(raw, &live))
        .then(|| bald_resolve_extract_demand::first_read_libraries(par, keys, raw, &libraries, &live, &mut scan));
    let query = |scan: &mut Option<bald_resolve_extract_demand::DemandScan>| {
        bald_resolve_extract_demand::as_needed_libraries_demanded(
            par,
            storage.name_hash().keys(),
            raw,
            &libraries,
            &live,
            scan,
        )
    };
    let mut demanded = query(&mut scan);
    let deferred = if versioned {
        libraries
            .iter()
            .zip(first_read.as_deref().unwrap_or(&demanded))
            .filter_map(|(&i, &keep)| (!keep).then_some(i))
            .collect()
    } else {
        Vec::new()
    };
    let duplicate: Option<Vec<bool>> = if libraries.len() + unconditional > 1 && demanded.contains(&false) {
        let identity = |index: usize| match &raw[index] {
            RawInput::Dso(dso) => {
                if dso.soname.is_empty() {
                    dso.name.as_bytes()
                } else {
                    dso.soname.as_slice()
                }
            }
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) => unreachable!(),
        };
        let mut kept: FxHashSet<_> =
            libraries.iter().zip(&demanded).filter(|(_, keep)| **keep).map(|(&index, _)| identity(index)).collect();
        if unconditional != 0 {
            kept.extend(
                raw.iter()
                    .enumerate()
                    .filter(|(_, unit)| matches!(unit, RawInput::Dso(dso) if !dso.as_needed))
                    .map(|(index, _)| identity(index)),
            );
        }
        Some(libraries.iter().zip(&demanded).map(|(&index, &keep)| !keep && kept.contains(identity(index))).collect())
    } else {
        None
    };
    if demanded.contains(&false) {
        let first = raw
            .iter()
            .zip(&live)
            .position(|(input, live)| *live && matches!(input, RawInput::Lto(_)))
            .unwrap_or(raw.len());
        scan.as_mut().unwrap().plugin_rescan(storage.name_hash().keys(), first..first, &[], raw.len());
        demanded = query(&mut scan);
    }
    if demanded.contains(&false)
        && scan.as_mut().is_some_and(bald_resolve_extract_demand::DemandScan::retain_ir_dependencies)
    {
        demanded = query(&mut scan);
    }
    for (slot, (index, keep)) in libraries.into_iter().zip(demanded).enumerate() {
        if let RawInput::Dso(dso) = &mut raw[index] {
            dso.common_checked = true;
            if duplicate.as_ref().is_some_and(|rows| rows[slot]) {
                dso.defs.map_mut().clear();
            } else if keep {
                dso.as_needed = false;
            }
        }
    }
    deferred
}

/// The previous liveness mask remains immutable until both the order and
/// extraction diagnostics have been filtered against it.
struct Rescan {
    previous: Selection,
    next: Selection,
}
impl Rescan {
    fn new(previous: Selection, next: Selection, count: usize) -> Result<Self> {
        anyhow::ensure!(previous.live.len() == count && next.live.len() == count, "mismatched LTO rescan inputs");
        Ok(Self { previous, next })
    }
    fn new_member(&self, index: usize) -> bool {
        !self.previous.live[index]
    }
    fn finish(self, mut added: impl FnMut(usize)) -> (Selection, bool) {
        let Self { mut previous, mut next } = self;
        bald_lto_rescan::groups::preserve_read_order(&mut previous, &mut next);
        let mut order = previous.order;
        order.extend(next.order.iter().copied().filter(|member| !previous.live[*member]));
        next.order = order;
        let mut same = true;
        for (index, (live, &was_live)) in next.live.iter_mut().zip(&previous.live).enumerate() {
            if *live && !was_live {
                added(index);
                same = false;
            }
            *live |= was_live;
        }
        for position in previous.load_at {
            if !next.load_at.contains(&position) {
                next.load_at.push(position);
            }
        }
        (next, same)
    }
}

#[test]
fn rescan_checks_both_masks_and_appends_only_new_members() {
    assert!(Rescan::new(Selection::eager(vec![true]), Selection::eager(vec![]), 1).is_err());
    let mut previous = Selection::eager(vec![true, false, true]);
    previous.order = vec![2, 0];
    let mut next = Selection::eager(vec![false, true, true]);
    next.order = vec![2, 1];
    let mut added = Vec::new();
    let (merged, same) = Rescan::new(previous, next, 3).unwrap().finish(|index| added.push(index));
    assert!(!same);
    assert_eq!(added, [1]);
    assert_eq!(merged.live, [true; 3]);
    assert_eq!(merged.order, [2, 0, 1]);
    let (_, same) = Rescan::new(merged, Selection::eager(vec![true; 3]), 3).unwrap().finish(|_| panic!());
    assert!(same);
}
