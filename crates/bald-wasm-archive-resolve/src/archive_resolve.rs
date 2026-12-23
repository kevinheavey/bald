use anyhow::Result;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_archive::archive::pending::{Pending, scoped};
use bald_wasm_archive_lto::order::{extract_as_wasm_ld, replay_definitions};
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_got_module::GotModule;
use bald_wasm_inputs::inputs::{ArchivePool, PARSE_MIN_BYTES};
use bald_wasm_load_order::load_order;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use bald_wasm_parse::parse;
use bald_wasm_reports::reports;
use bald_wasm_select::select::{definitions, keep_first_definitions, record_definition, select_comdats};
use bald_wasm_wrap::wrap;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
pub struct ResolvedInputs<'ctx, 'a> {
    pub archive_pool: Option<ArchivePool>,
    pub diagnostics: &'ctx bald_args_diagnostics::Diagnostics,
    pub environment: bald_env::WorkerConfig,
    pub input_names: Vec<std::borrow::Cow<'ctx, str>>,
    pub lazy: Vec<Lazy<'a>>,
    pub lazy_positions: Vec<usize>,
    pub bitcode_positions: Vec<(usize, usize)>,
    pub library_inputs: Vec<LibraryInput>,
    pub lto: bald_wasm_lto::lto::Lto<'a>,
    pub objects: Vec<Object<'a>>,
    pub opts: &'ctx Options,
    pub shared_definitions: HashMap<String, usize>,
    pub storage: &'a bald_input_storage::LinkStorage,
    pub stubs: HashMap<String, Vec<String>>,
    pub timer: &'ctx mut bald_timing::Timer,
}
pub struct Resolved<'a> {
    /// Weak data and hidden functions that remain lazy after archive closure, not undefined.
    pub lazy_data: HashSet<&'a str>,
    pub stubs: HashMap<String, Vec<String>>,
    pub active: Vec<bool>,
    pub archive_pool: Option<ArchivePool>,
    pub defs: Definitions<'a>,
    pub duplicate_warnings: Vec<String>,
    pub extraction_rows: Vec<(String, String, String)>,
    pub lazy: Vec<Lazy<'a>>,
    /// What chose the compiler, when LTO ran.
    pub lto_toolchain: Option<bald_wasm_lto::lto::Toolchain>,
    pub objects: Vec<Object<'a>>,
    pub roots: Vec<String>,
    pub shared_definitions: HashMap<String, usize>,
    pub variants: BTreeMap<String, bald_wasm_variants::variants::Resolution>,
    /// Where wasm-ld first meets each name IR refers to without defining
    /// it: how many objects precede its first bitcode file (usize::MAX if
    /// the replay did not place it).
    pub ir_references: HashMap<String, usize>,
    /// The --wrap names wasm-ld wraps, in command-line order.
    pub wrapped: bald_wasm_names::wrapping::ResolvedWraps,
}
pub fn run<'ctx, 'a>(par: &bald_par::Par, input: ResolvedInputs<'ctx, 'a>) -> Result<Option<Resolved<'a>>> {
    let ResolvedInputs {
        archive_pool,
        diagnostics,
        environment,
        input_names: _,
        mut lazy,
        lazy_positions,
        bitcode_positions,
        library_inputs,
        mut lto,
        mut objects,
        opts,
        shared_definitions,
        storage,
        mut stubs,
        timer,
    } = input;
    let mut extraction_rows = Vec::new();
    let mut report_order = Vec::new();
    let mut referrers = reports::Referrers::default();
    let mut active = vec![true; objects.len()];
    let eager = objects.len();
    let mut symbol_ids = bald_wasm_load_symbols::Symbols::default();
    let mut member_objects = vec![None; lazy.len()];
    let mut member_bitcode = bald_wasm_archive_lto::SelectedBitcode::new(lazy.len());
    let mut member_ids = Vec::new();
    let bald_wasm_archive_index::Providers { mut names, members: member_definitions, order: mut extraction } =
        bald_wasm_archive_index::intern(par, &lazy, archive_pool.as_ref(), &mut member_ids)?;
    // Include interned bitcode metadata, unlike the native fast-path estimate.
    let lazy_names = names.symbol_count();
    timer.phase("wasm-inputs");
    let mut roots = opts.exports.clone();
    if let Some(entry) = opts.module.entry.as_deref() {
        roots.push(entry.to_owned());
    }
    let optional_roots: Vec<_> = opts
        .export_if_defined
        .iter()
        .map(|name| names.intern(name))
        .filter(|id| extraction.first_unselected_provider(id).is_some())
        .collect();
    let mut processed = 0;
    let mut comdats = HashSet::new();
    let mut native = bald_archive_extract::IdState::new(0)?;
    // Bind preinterned IDs to the single parsed object that proved them.
    struct Providers<'a> {
        object: usize,
        ids: &'a [usize],
    }
    let mut preinterned: Option<Providers<'_>> = None;
    let mut retained_definitions = (!opts.relocatable()
        && opts.wrap.is_empty()
        && lto.input_count() == 0
        && lazy.iter().all(|member| member.is_native()))
    .then(|| Vec::with_capacity(names.symbol_count()));
    let mut duplicate_definitions = false;
    let mut ordered_exports = opts.export_all
        || opts.export_dynamic
        || opts.shared()
        || !opts.exports.is_empty()
        || !opts.export_if_defined.is_empty();
    let mut lazy_symbol_order = false;
    let mut referenced = Vec::new();
    let mut waiting_stubs = bald_wasm_archive_lto::stubs::Waiting::new(&stubs);
    let (mut weak_stubs, mut stub_requests) = (HashSet::new(), Vec::new());
    let record_lazy_data = !lazy.is_empty() && opts.import_dynamic() && !opts.pic();
    let mut weak_data = Vec::new();
    let mut ctors_used = false;
    let mut dtors_checked = false;
    // Before code generation, definitions only accumulate: keep the unresolved
    // frontier instead of rebuilding it from every reference after each member,
    // adding each wrap's names when it is decided. Later rounds recompute it.
    let mut incremental_needed = true;
    // Whether the frontier has none of the names bitcode defines.
    let mut bitcode_settled = false;
    let mut wrappers = wrap::Wrappers::default();
    let mut needed: HashSet<_> = opts.undefined.iter().map(|n| names.intern(n)).collect();
    needed.extend(optional_roots.iter().copied());
    let mut queue = bald_archive_providers::IdProviderQueue::default();
    let mut referenced_cursor = 0;
    let mut roots_cursor = 0;
    let mut runtime = bald_wasm_archive_lto::Runtime::default();
    let parse_pool = archive_pool.as_ref().filter(|pool| {
        pool.current_num_threads() > 1
            && opts.wrap.is_empty()
            && lto.input_count() == 0
            && lazy.iter().all(|m| !bald_llvm_lto::is_bitcode(m.bytes))
            // If even a batch of the largest member cannot meet the byte
            // threshold, do not repeatedly collect and sort a tiny frontier.
            && lazy
                .iter()
                .map(|m| m.bytes.len())
                .max()
                .unwrap_or(0)
                .saturating_mul(pool.current_num_threads().saturating_mul(2))
                >= PARSE_MIN_BYTES
    });
    let mut parsed_members = Pending::new(parse_pool.map_or(0, |pool| pool.current_num_threads().saturating_mul(2)));
    let mut unselected: Vec<(usize, usize)> = Vec::new();
    let mut selected_for = vec![None; lazy.len()];
    let mut wraps = opts.wrap.resolve();
    let mut globals = wrap::Globals::new(&opts.wrap);
    // Where the last replay met each bitcode file (Order::bitcode_met).
    let mut met_bitcode = Vec::new();
    let resolved = scoped(par, parse_pool.map(|pool| &**pool), |parallel| {
        // Keep resolution on the caller while scoped jobs fill ordered slots.
        // Scope completion joins unused speculative work on every return path.
        let resolved = loop {
            if !lto.winning_comdats.is_empty() {
                for (index, object) in objects.iter_mut().enumerate().skip(processed) {
                    if lto.generated.contains(&index) {
                        continue;
                    }
                    object.rejected_comdats.extend(
                        object
                            .comdats
                            .iter()
                            .filter(|group| lto.winning_comdats.contains(group.name))
                            .map(|group| group.name.to_owned()),
                    );
                }
            }
            select_comdats(&mut objects[processed..], &active[processed..], &mut comdats);
            // Eager-only native links have no extraction fixpoint to compute.
            // Resolve their definitions directly instead of interning every symbol
            // into a second table used solely to discover additional inputs. Stubs, LTO
            // and the names a library before an object inserts need the closure below.
            let library_first = library_inputs.iter().any(|&((before, _, _), _)| before < eager);
            if lazy.is_empty() && lto.input_count() == 0 && !lto.dirty() && stubs.is_empty() && !library_first {
                let global = if opts.wrap.is_empty() { HashSet::new() } else { wrap::globals(&objects, &active) };
                while wraps.next(|name| global.contains(name) || shared_definitions.contains_key(name)) {}
                let mut duplicate_warnings = Vec::new();
                let (defs, variants) = definitions(
                    par,
                    &objects,
                    &active,
                    opts,
                    &mut duplicate_warnings,
                    &lto,
                    archive_pool.as_deref(),
                    &[],
                    &bitcode_positions,
                    (&[], &[]),
                )?;
                break (defs, variants, duplicate_warnings, HashSet::new());
            }
            for (i, o) in objects.iter().enumerate().skip(processed).filter(|(i, _)| active[*i]) {
                bald_wasm_archive_lto::stubs::inherit(&mut stubs, &mut waiting_stubs, o);
                let mut provider_ids = preinterned.as_ref().filter(|p| p.object == i).map(|p| p.ids.iter().copied());
                let mut file_ids = symbol_ids.start(i);
                for (si, s) in o.symbols.iter().enumerate() {
                    ctors_used |= !s.local() && s.name == "__wasm_call_ctors";
                    if s.undefined() && s.weak() && stubs.contains_key(s.name) {
                        weak_stubs.insert(names.intern(s.name));
                    }
                    if s.undefined() && s.weak() {
                        let id = names.intern(s.name);
                        let hidden_function = s.kind == 0 && s.flags & 4 != 0 && !lazy.is_empty();
                        if record_lazy_data && s.kind == 1 || hidden_function {
                            weak_data.push((id, s.name));
                        }
                        file_ids.push(bald_wasm_load_symbols::Symbol::new(id, si, false).with_weak(true));
                    }
                    if s.undefined() && !s.weak() {
                        let id = names.intern(s.name);
                        file_ids.push(bald_wasm_load_symbols::Symbol::new(id, si, false));
                        if native.reference(id)? {
                            referenced.push(id);
                        }
                    } else if !s.undefined() && !s.local() && s.kind != 3 {
                        // Parse-order replay can make a currently discarded
                        // COMDAT prevail. Retain its definition in the replay
                        // catalog without letting it satisfy today's demands.
                        if o.discarded(s) {
                            let id = names.intern_input(s.name);
                            file_ids.push(bald_wasm_load_symbols::Symbol::new(id, si, true).with_weak(s.weak()));
                            continue;
                        }
                        let id = if let Some(provider_ids) = &mut provider_ids {
                            let id = provider_ids
                                .next()
                                .ok_or_else(|| anyhow::anyhow!("archive provider list is incomplete"))?;
                            file_ids.push(bald_wasm_load_symbols::Symbol::new(id, si, true).with_weak(s.weak()));
                            if retained_definitions.is_none() {
                                continue;
                            }
                            id
                        } else {
                            let id = names.intern_input(s.name);
                            ordered_exports |= s.flags & 0x20 != 0;
                            // An unextracted lazy name keeps its insertion
                            // position when this later native file defines it.
                            if !lazy_symbol_order && i < eager && id < lazy_names {
                                lazy_symbol_order = extraction
                                    .first_unselected_provider(&id)
                                    .is_some_and(|member| lazy_positions[member] <= i);
                            }
                            file_ids.push(bald_wasm_load_symbols::Symbol::new(id, si, true).with_weak(s.weak()));
                            native.add_definitions([id])?;
                            needed.remove(&id);
                            id
                        };
                        if let Some(slots) = &mut retained_definitions {
                            duplicate_definitions |= slots.get(id).is_some_and(Option::is_some);
                            if record_definition(slots, id, &objects, opts, &lto, (i, si)).is_none() {
                                retained_definitions = None;
                            }
                        }
                    }
                }
            }
            processed = objects.len();
            preinterned = None;
            let unresolved = |n: usize, names: &bald_wasm_names::names::Names<'_>| {
                !native.is_defined(n)
                    && (shared_definitions.is_empty() || !shared_definitions.contains_key(names.get(n)))
            };
            let ready = incremental_needed && queue.exact() && runtime.needed.is_empty();
            if ready && (bitcode_settled || !lto.dirty()) {
                // Definitions leave the frontier as they are added. Admit only
                // new references, and select without rescanning the frontier.
                let bitcode = lto.new_references(&mut names, &mut needed)?;
                let fresh: Vec<_> = roots[roots_cursor..].iter().map(|n| names.intern(n)).collect();
                roots_cursor = roots.len();
                for &id in bitcode.iter().chain(&referenced[referenced_cursor..]).chain(&fresh) {
                    let defined = lto.dirty() && lto.has_extraction_definition(id);
                    if !defined && unresolved(id, &names) && needed.insert(id) {
                        queue.push(&extraction, id);
                    }
                }
                referenced_cursor = referenced.len();
            } else {
                if incremental_needed {
                    needed.extend(referenced[referenced_cursor..].iter().copied());
                    referenced_cursor = referenced.len();
                    needed.extend(roots[roots_cursor..].iter().map(|n| names.intern(n)));
                    roots_cursor = roots.len();
                } else {
                    needed.clear();
                    needed.extend(referenced.iter().copied());
                    needed.extend(roots.iter().chain(&opts.undefined).map(|n| names.intern(n)));
                    needed.extend(optional_roots.iter().copied());
                }
                needed.extend(runtime.needed.iter().copied());
                lto.extend_needed(&mut names, &mut needed)?;
                if !incremental_needed {
                    wrap::needed(wraps.names(), &mut names, &mut needed);
                }
                // Selected bitcode can define what wrapping references, as it
                // can any other name above; no member is selected for it.
                let wrapping = !wraps.names().is_empty();
                needed.retain(|&n| unresolved(n, &names) && !(wrapping && lto.has_extraction_definition(n)));
                queue.rebuild(&extraction, &needed);
            }
            bitcode_settled = lto.dirty();
            bald_wasm_archive_lto::stubs::activate(
                (&mut stubs, &mut waiting_stubs),
                wraps.names(),
                (&weak_stubs, &lto, &shared_definitions),
                (&mut roots, &mut stub_requests),
                &mut names,
                &native,
                &mut needed,
                &extraction,
                &mut queue,
            );
            let forced = std::iter::from_fn(|| unselected.pop()).find(|&(member, _)| extraction.select_member(member));
            let selected_member = match forced {
                Some((member, id)) => {
                    // wasm-ld has this member before it decides what to wrap.
                    (wraps, wrappers) = (opts.wrap.resolve(), Default::default());
                    selected_for[member] = Some(id);
                    Some(member)
                }
                None => (queue.select(&mut extraction, |id| needed.contains(&id))).inspect(|&member| {
                    selected_for[member] = (member_definitions[member].iter().copied()).find(|id| needed.contains(id));
                }),
            };
            bald_wasm_archive_prefetch::prefetch(bald_wasm_archive_prefetch::Prefetch {
                parallel,
                opts,
                lazy: &lazy,
                needed: &needed,
                extraction: &extraction,
                selected_member,
                parsed_members: &mut parsed_members,
                queue: &mut queue,
            });
            if let Some(index) = selected_member {
                let member = &mut lazy[index];
                if opts.why_extract.is_some() {
                    let symbol = match forced {
                        Some((_, id)) => names.get(id),
                        None => member.definitions().find(|n| needed.contains(&names.intern(n))).unwrap(),
                    }
                    .to_owned();
                    let (inputs, positions) = (lto.named_inputs(), &bitcode_positions);
                    let reference = referrers.first(&objects, &active, &inputs, positions, opts, &symbol);
                    extraction_rows.push((index, (reference, member.name.to_owned(), symbol)));
                }
                if !member.is_native() {
                    member_bitcode.admit(index, &mut lazy, &mut lto, opts)?;
                } else {
                    // A selected member can introduce an earlier dependency than
                    // another cached member. Consume errors only when selected.
                    // The parse error already names the member.
                    let mut object = parsed_members
                        .remove(par, &index)
                        .unwrap_or_else(|| parse::parse_for_link(opts, member.name.to_owned(), member.bytes))?;
                    object.lazy = true;

                    if object.comdats.is_empty() && opts.wrap.is_empty() {
                        // The parsed member has exactly the scanned definitions.
                        native.add_definitions(member_definitions[index].iter().copied())?;
                        member_definitions[index].iter().for_each(|id| _ = needed.remove(id));
                        preinterned = Some(Providers { object: objects.len(), ids: member_definitions[index] });
                    }
                    member_objects[index] = Some(objects.len());
                    objects.push(object);
                    active.push(true);
                    if !lto.generated.is_empty()
                        && objects
                            .last()
                            .unwrap()
                            .symbols
                            .iter()
                            // A new native reference/definition can change the
                            // visibility or winner of an IR definition. Merely
                            // satisfying an IR declaration does not invalidate
                            // the generated code.
                            .any(|s| !s.local() && lto.has_definition(s.name))
                    {
                        lto.invalidate();
                    }
                }
                reports::record(opts, &mut report_order, index, selected_for[index]);
            } else if !dtors_checked {
                dtors_checked = true;
                if opts.command_dtors(ctors_used || lto.has_symbol("__wasm_call_ctors"))
                    && names.find("__wasm_call_dtors").is_some()
                {
                    roots.push("__wasm_call_dtors".into());
                }
            } else if wraps.next(|name| {
                // As in wasm-ld, a name only -u or --export asks for has no
                // symbol to wrap: an input must reference, define or offer it.
                names.find(name).is_some_and(|id| extraction.first_unselected_provider(&id).is_some())
                    || lto.has_symbol(name)
                    || shared_definitions.contains_key(name)
                    || globals.contains(&objects, &active, name)
            }) {
                let defined = |id| lto.dirty() && lto.has_extraction_definition(id);
                for id in wrappers
                    .decide(wraps.names(), &mut names, &mut needed, |id, names| !defined(id) && unresolved(id, names))
                {
                    queue.push(&extraction, id);
                }
            } else {
                let variants =
                    bald_wasm_replay_variants::signature_variants(&objects, &symbol_ids, lto.input_count() > 0)?;
                let (met, met_names) = if lto.dirty() {
                    bald_wasm_replay_variants::met_variants(&objects, &symbol_ids, &lto, &names)?
                } else {
                    Default::default()
                };
                let sources = Sources {
                    opts,
                    names: &names,
                    eager,
                    positions: &lazy_positions,
                    definitions: &member_definitions,
                    providers: &extraction,
                    members: &member_objects,
                    symbols: &symbol_ids,
                    bitcode_positions: &bitcode_positions,
                    bitcode_members: member_bitcode.positions(),
                    selected_for: &selected_for,
                    shared: (&shared_definitions, &library_inputs),
                    runtime_roots: &runtime.selected_roots,
                    wrapped: wraps.names(),
                    variants: &variants,
                    met: &met,
                    met_names: &met_names,
                };
                if lto.dirty() {
                    if bald_wasm_archive_lto::stubs::preserve_runtime(&lto, &mut stubs, &mut roots)? {
                        continue;
                    }
                    use bald_wasm_archive_lto::{Action, Round};
                    let (first_met, order) = first_met(&sources, &active, &lto);
                    let shared_weak =
                        bald_wasm_archive_lto::shared::bitcode_names(&lto, &objects, &active, &order.shared_weak);
                    let met = bald_wasm_replay_variants::met_verdicts(&order, &objects, &lto, &names);
                    if !order.unselected.is_empty() {
                        unselected.extend(order.unselected.into_iter().rev());
                        continue;
                    }
                    // Include runtime IR and post-codegen native providers that
                    // replay could not reach from pre-LTO references.
                    let parsed_order = bald_wasm_archive_lto::order::parse_ranks(&objects, &lto, &order.file_parse);
                    let unreached = order.unreached;
                    extract_as_wasm_ld(&mut active, &member_objects, &unreached);
                    extraction_rows.retain(|(member, _)| !unreached.contains(member));
                    if member_bitcode.return_unreached(&unreached, &mut lazy, &mut lto, |member| {
                        extraction.deselect(member);
                        queue.invalidate();
                    })? {
                        if lto.input_count() == 0 {
                            // Nothing is left to compile.
                            for object in lto.retire_generated() {
                                active[object] = false;
                            }
                        }
                        continue;
                    }
                    match bald_wasm_archive_lto::compile(
                        par,
                        Round {
                            opts,
                            environment,
                            diagnostics,
                            storage,
                            timer,
                            archive_pool: &archive_pool,
                            objects: &mut objects,
                            active: &mut active,
                            lazy: &lazy,
                            lto: &mut lto,
                            names: &mut names,
                            native: &mut native,
                            referenced: &mut referenced,
                            processed: &mut processed,
                            comdats: &mut comdats,
                            extraction: &extraction,
                            shared_definitions: &shared_definitions,
                            input_order: &parsed_order,
                            first_met: &first_met,
                            met: &met,
                            shared_weak: &shared_weak,
                            file_parse: &order.file_parse,
                            bitcode_parse: &order.bitcode_parse,
                            roots: &roots,
                            runtime: &mut runtime,
                        },
                    )? {
                        Action::SelectMore => continue,
                        Action::IndexOnly => return Ok(None),
                        Action::Generated => incremental_needed = false,
                    }
                    continue;
                }
                let mut first_definitions = Vec::new();
                let mut suspensions = Vec::new();
                let mut bitcode_met = (Vec::new(), Vec::new());
                let mut unreached = Vec::new();
                // wasm-ld extracts a member for a reference it meets before
                // another file defines the name, which selection skips: replay
                // when a referenced name defined here is also lazy.
                let contested = || {
                    lto.input_count() > 0
                        || (referenced.iter()).any(|&id| {
                            (native.is_defined(id) || shared_definitions.contains_key(names.get(id)))
                                && extraction.first_unselected_provider(&id).is_some()
                        })
                };
                // A name an explicit import spelling constrains may be offered
                // lazily before references that then record no spelling.
                let lazy_constraints = || {
                    (objects.iter().zip(&active)).any(|(o, &a)| {
                        a && o.import_constraints.iter().any(|&si| {
                            (names.find(o.symbols[si].name))
                                .is_some_and(|id| extraction.first_unselected_provider(&id).is_some())
                        })
                    })
                };
                if (!shared_definitions.is_empty()
                    || member_objects.iter().any(Option::is_some)
                    || (ordered_exports && lazy_symbol_order)
                    || contested()
                    || !opts.trace_symbols.is_empty()
                    || lazy_constraints())
                    && let Some((order, rebound)) = wasm_ld_order(Reorder {
                        sources,
                        report_order: &mut report_order,
                        extraction_rows: &mut extraction_rows,
                        lazy: &lazy,
                        objects: &mut objects,
                        active: &mut active,
                        lto: &mut lto,
                        first_definitions: &mut first_definitions,
                        suspensions: &mut suspensions,
                        bitcode_met: &mut bitcode_met,
                        unselected: &mut unselected,
                        unreached: &mut unreached,
                    })
                    && let Some(slots) = &mut retained_definitions
                    && replay_definitions(
                        slots,
                        &order,
                        duplicate_definitions || rebound,
                        &symbol_ids,
                        &objects,
                        &active,
                        opts,
                        &lto,
                    )
                    .is_none()
                {
                    retained_definitions = None;
                }
                if !unselected.is_empty() {
                    unselected.reverse();
                    continue;
                }
                if !unreached.is_empty() {
                    unreached.iter().for_each(|&member| extraction.deselect(member));
                    extraction_rows.retain(|(member, _)| !unreached.contains(member));
                    retained_definitions = None;
                }
                let mut lazy_data: HashSet<_> = weak_data
                    .iter()
                    .filter(|(id, _)| extraction.first_unselected_provider(id).is_some())
                    .map(|&(_, name)| name)
                    .collect();
                // PIC inputs still require their existing loader-supplied GOT
                // globals, even when the final output is not itself PIC.
                if !lazy_data.is_empty() {
                    for (object, _) in objects.iter().zip(&active).filter(|(_, active)| **active) {
                        for global in &object.globals {
                            if GotModule::of(global.module) == Some(GotModule::Mem) {
                                lazy_data.remove(global.name);
                            }
                        }
                        if lazy_data.is_empty() {
                            break;
                        }
                    }
                }
                let mut duplicate_warnings = Vec::new();
                met_bitcode.clone_from(&bitcode_met.0);
                if let Some(slots) = retained_definitions {
                    let mut defs = Definitions::Interned { names, slots };
                    keep_first_definitions(&objects, &lto, &mut defs, &first_definitions);
                    break (defs, BTreeMap::new(), duplicate_warnings, lazy_data);
                }
                // An archive member's bitcode has no command-line position:
                // wasm-ld meets it once the objects listed before it finished.
                let met_positions: Vec<_> = (0..lto.input_count())
                    .map(|i| {
                        (bitcode_met.0.get(i).copied().flatten().map(|(at, _)| (at, 0)))
                            .or_else(|| bitcode_positions.get(i).copied())
                            .unwrap_or((objects.len(), 0))
                    })
                    .collect();
                let (mut defs, variants) = definitions(
                    par,
                    &objects,
                    &active,
                    opts,
                    &mut duplicate_warnings,
                    &lto,
                    archive_pool.as_deref(),
                    &suspensions,
                    &met_positions,
                    (&bitcode_met.0, &bitcode_met.1),
                )?;
                keep_first_definitions(&objects, &lto, &mut defs, &first_definitions);
                break (defs, variants, duplicate_warnings, lazy_data);
            }
        };
        Ok::<_, anyhow::Error>(Some(resolved))
    })
    .inspect_err(|_| {
        reports::archives(opts, &report_order, &lazy, &objects, &lto.named_inputs(), &mut extraction_rows)
    })?;
    let Some((mut defs, variants, duplicate_warnings, lazy_data)) = resolved else {
        return Ok(None);
    };
    bald_wasm_archive_lto::save_generated(par, opts, &lto, &objects)?;
    bald_wasm_archive_lto::shared::resolve(opts, &lto, &mut objects, &mut active, &mut defs)?;
    bald_wasm_archive_lto::stubs::retire(opts, &lto, stub_requests, (&objects, &active), &mut roots);
    reports::archives(opts, &report_order, &lazy, &objects, &lto.named_inputs(), &mut extraction_rows);
    let mut ir_references = HashMap::new();
    // Where the replay met it, counting the members listed by then, which a
    // command-line position does not.
    let met = |i: usize| {
        (met_bitcode.get(i).copied().flatten().map(|(at, _)| at)).or_else(|| bitcode_positions.get(i).map(|p| p.0))
    };
    for (i, (_, symbols)) in lto.named_inputs().iter().enumerate() {
        // Unknown without a replay: after the objects, as LTO's own are.
        let position = met(i).unwrap_or(usize::MAX);
        // libLTO's undefined symbols, weak or not.
        for (name, _) in symbols.iter().filter(|(_, flags)| flags & 0x600 == 0x400) {
            let met = ir_references.entry(String::from_utf8_lossy(name).into_owned()).or_insert(position);
            *met = position.min(*met);
        }
    }
    Ok(Some(Resolved {
        ir_references,
        lazy_data,
        lto_toolchain: lto.toolchain(),
        stubs,
        active,
        archive_pool,
        defs,
        duplicate_warnings,
        extraction_rows: extraction_rows.into_iter().map(|(_, row)| row).collect(),
        lazy,
        objects,
        roots,
        shared_definitions,
        variants,
        wrapped: wraps.finish(),
    }))
}
struct Reorder<'x, 'a> {
    sources: Sources<'x, 'a>,
    extraction_rows: &'x mut Vec<bald_wasm_why_replay::Row>,
    report_order: &'x mut Vec<(usize, Option<usize>)>,
    lazy: &'x [Lazy<'a>],
    objects: &'x mut Vec<Object<'a>>,
    active: &'x mut Vec<bool>,
    lto: &'x mut bald_wasm_lto::lto::Lto<'a>,
    /// Set to the definitions wasm-ld met first although another definition
    /// of their name is listed before them, at the new object indices.
    first_definitions: &'x mut Vec<(usize, usize)>,
    suspensions: &'x mut Vec<(usize, usize, usize)>,
    /// Set to Order::bitcode_met (at the new object indices) and Order::bitcode_suspensions.
    bitcode_met: &'x mut bald_wasm_load_order_types::BitcodeReplay,
    /// Set to Order::unselected, leaving the objects unchanged, when wasm-ld
    /// extracts members the link has not selected.
    unselected: &'x mut Vec<(usize, usize)>,
    /// Set to Order::unreached, whose objects are deactivated.
    unreached: &'x mut Vec<usize>,
}
/// Where a library is among the inputs, and the names it defines first, in
/// export order: the order wasm-ld adds them to its symbol table.
pub type LibraryInput = ((usize, usize, usize), Vec<String>);
type Shared<'x> = (&'x HashMap<String, usize>, &'x [LibraryInput]);
/// What wasm-ld's load order replays, as archive resolution has it.
struct Sources<'x, 'a> {
    opts: &'x Options,
    names: &'x bald_wasm_names::names::Names<'a>,
    eager: usize,
    positions: &'x [usize],
    definitions: &'x [&'x [usize]],
    providers: &'x bald_archive_providers::IdMemberOrder,
    members: &'x [Option<usize>],
    symbols: &'x bald_wasm_load_symbols::Symbols,
    bitcode_positions: &'x [(usize, usize)],
    bitcode_members: &'x [Option<usize>],
    selected_for: &'x [Option<usize>],
    shared: Shared<'x>,
    runtime_roots: &'x [usize],
    wrapped: &'x [String],
    variants: &'x [bald_wasm_signature_variants::Variant],
    /// See bald_wasm_load_order_types::Input::met; empty unless LTO is about to run.
    met: &'x [bald_wasm_signature_variants::Variant],
    met_names: &'x std::collections::HashSet<usize>,
}
/// Replay wasm-ld's load order, with `generated` LTO objects last.
fn replay(
    sources: &Sources<'_, '_>,
    active: &[bool],
    lto: &bald_wasm_lto::lto::Lto<'_>,
    generated: &[usize],
    mut spelled: Option<&mut Vec<String>>,
) -> bald_wasm_load_order_types::Order {
    let &Sources {
        opts,
        names,
        eager,
        positions,
        definitions,
        providers,
        members,
        symbols,
        bitcode_positions,
        bitcode_members,
        selected_for,
        shared,
        runtime_roots,
        wrapped,
        variants,
        met,
        met_names,
    } = sources;
    // Replay post-input roots before wrapping, in wasm-ld order.
    let ctors = "__wasm_call_ctors";
    let exports =
        bald_llvm_string_set::string_set_order(opts.export_if_defined.iter().chain(&opts.exports).map(String::as_str));
    let mut roots: Vec<&str> = opts.undefined.iter().map(String::as_str).collect();
    roots.extend(&exports);
    if !opts.relocatable() {
        roots.extend(opts.module.entry.as_deref());
        let ctors_used = opts.undefined.iter().any(|name| name == ctors)
            || names.find(ctors).is_some_and(|id| symbols.all().iter().any(|symbol| symbol.id as usize == id));
        if !opts.shared() && !ctors_used && opts.module.entry.as_deref() != Some(ctors) && !exports.contains(&ctors) {
            roots.push("__wasm_call_dtors");
        }
    }
    let wrapped: Vec<_> =
        wrapped.iter().flat_map(|name| [format!("__real_{name}"), format!("__wrap_{name}")]).collect();
    roots.extend(wrapped.iter().map(String::as_str));
    let mut roots: Vec<_> = roots.into_iter().filter_map(|name| names.find(name)).collect();
    // Speculative runtime IR is loaded before codegen discovers references.
    // Replay those roots here so all definitions in their selected members
    // precede generated references to sibling libcalls.
    roots.extend_from_slice(runtime_roots);
    // Bitcode symbols in libLTO's order; names nothing else spells cannot
    // extract a member. `spelled` collects bitcode definitions of such names,
    // given IDs after the interned ones, when asked.
    let mut bitcode = bald_wasm_load_symbols::Symbols::default();
    let mut spelled_ids = HashMap::new();
    for (file, symbols) in lto.input_symbols().enumerate() {
        let mut file_symbols = bitcode.start(file);
        for (index, (name, flags)) in symbols.iter().enumerate() {
            let weak = matches!(flags & 0x700, 0x300 | 0x500);
            let definition = !matches!(flags & 0x700, 0x400 | 0x500);
            let id = match std::str::from_utf8(name).ok().and_then(|name| names.find(name)) {
                Some(id) => id,
                None if definition && let Some(spelled) = spelled.as_deref_mut() => {
                    let next = names.symbol_count() + spelled.len();
                    *spelled_ids.entry(name.as_ref()).or_insert_with(|| {
                        spelled.push(String::from_utf8_lossy(name).into_owned());
                        next
                    })
                }
                None => continue,
            };
            file_symbols.push(bald_wasm_load_symbols::Symbol::new(id, index, definition).with_weak(weak));
        }
    }
    let libraries: Vec<_> = (shared.1.iter())
        .map(|(at, defined)| (*at, defined.iter().filter_map(|name| names.find(name)).collect()))
        .collect();
    load_order::order(&bald_wasm_load_order_types::Input {
        trace: opts.input_trace.is_some() || opts.why_extract.is_some(),
        eager,
        positions,
        definitions,
        provider: &|id| providers.first_provider(id),
        members,
        symbols,
        bitcode: &bitcode,
        bitcode_positions,
        bitcode_members,
        selected_for,
        roots: &roots,
        generated,
        active,
        names: names.symbol_count() + spelled.map_or(0, |spelled| spelled.len()),
        libraries: &libraries,
        variants,
        met,
        met_names,
    })
}
/// For each name that wasm-ld meets defined more than once, a bitcode file
/// taking part, the file defining it first: an LTO input, or None for an
/// object. Between equally weak definitions LTO keeps that one, as wasm-ld
/// does. Also the replayed order, for its unselected and unreached members.
fn first_met(
    sources: &Sources<'_, '_>,
    active: &[bool],
    lto: &bald_wasm_lto::lto::Lto<'_>,
) -> (HashMap<String, Option<usize>>, bald_wasm_load_order_types::Order) {
    let mut spelled = Vec::new();
    let mut order = replay(sources, active, lto, &[], Some(&mut spelled));
    let objects = active.len();
    let interned = sources.names.symbol_count();
    let mut first = (std::mem::take(&mut order.contested).into_iter())
        .filter(|&(_, first)| first < objects + lto.input_count())
        .map(|(id, first)| {
            let name = match id.checked_sub(interned) {
                Some(index) => spelled[index].clone(),
                None => sources.names.get(id).to_owned(),
            };
            (name, first.checked_sub(objects))
        })
        .collect();
    bald_wasm_archive_lto::stubs::comdat_order(lto, &order.bitcode_parse, &mut first);
    (first, order)
}
/// Put the objects in the order wasm-ld lists them, with COMDATs selected in
/// its parse order. When either changes, return the old object indices
/// and whether COMDAT selection changed.
fn wasm_ld_order(input: Reorder<'_, '_>) -> Option<(Vec<usize>, bool)> {
    let Reorder {
        sources,
        extraction_rows,
        report_order,
        lazy,
        objects,
        active,
        lto,
        first_definitions,
        suspensions,
        bitcode_met,
        unselected,
        unreached,
    } = input;
    let order = replay(&sources, active, lto, &lto.generated, None);
    bitcode_met.0.clone_from(&order.bitcode_met);
    bitcode_met.1.clone_from(&order.bitcode_suspensions);
    let Sources { opts, names, symbols, definitions, members, bitcode_members, providers, .. } = sources;
    if !order.unselected.is_empty() {
        *unselected = order.unselected;
        return None;
    }
    let offers = bald_wasm_load_order_types::Offers::new(&order, definitions);
    // Symbol insertion order differs from object layout order: lazy offers
    // and bitcode metadata have already inserted names before their bodies.
    // Scanning recorded most symbols' name IDs; reuse them rather than hashing
    // every name again, and look up only the rest (generated objects). No
    // ordering reads a defined local's rank: emit and exports skip locals, and
    // import ordering ranks only symbols whose index is an import's.
    let mut recorded = Vec::new();
    for (oi, object) in objects.iter_mut().enumerate() {
        object.symbol_end_rank = order.object_end_rank(oi);
        recorded.clear();
        recorded.resize(object.symbols.len(), usize::MAX);
        for symbol in symbols.get(oi) {
            if let Some(slot) = recorded.get_mut(symbol.index as usize) {
                *slot = symbol.id as usize;
            }
        }
        object.symbol_ranks = (object.symbols.iter().zip(&recorded))
            .map(|(symbol, &id)| {
                let same = |name: &str| std::ptr::eq(name, symbol.name) || name == symbol.name;
                let id = if id != usize::MAX && same(names.get(id)) {
                    Some(id)
                } else if symbol.local() && !symbol.undefined() {
                    None
                } else {
                    names.find(symbol.name)
                };
                id.and_then(|id| order.symbol_ranks.get(id).copied()).unwrap_or(usize::MAX)
            })
            .collect();
        object.lazy_offers.clear();
        for &si in &object.import_constraints {
            let id = (recorded.get(si).copied().filter(|&id| id != usize::MAX))
                .or_else(|| names.find(object.symbols[si].name));
            if let Some(member) = id.and_then(|id| providers.first_provider(id))
                && let Some(&listed) = order.offered.get(member).filter(|&&listed| listed != usize::MAX)
            {
                object.lazy_offers.push((si, listed));
            }
        }
        object.weak_offers.clear();
        for (si, symbol) in object.symbols.iter().enumerate() {
            if symbol.kind != 0 || !symbol.undefined() || !symbol.weak() || symbol.local() {
                continue;
            }
            let id = (recorded.get(si).copied().filter(|&id| id != usize::MAX)).or_else(|| names.find(symbol.name));
            if let Some(listed) = id.and_then(|id| offers.listed(providers.first_provider(id)?, id)) {
                object.weak_offers.push((si, listed));
            }
        }
    }
    for object in objects.iter_mut() {
        object.shared_weak.clear();
    }
    for &(oi, si) in &order.shared_weak {
        if oi < objects.len() {
            objects[oi].shared_weak.push(si);
        }
    }
    bald_wasm_reports::trace::replay(opts, &order.trace, objects, &lto.named_inputs(), lazy);
    if opts.why_extract.is_some() {
        bald_wasm_why_replay::rewrite(
            bald_wasm_why_replay::Input {
                opts,
                events: &order.trace,
                selected: &order.extractions,
                symbol: &|id| names.get(id),
                objects,
                bitcode: &lto.named_inputs(),
                lazy,
                members,
                bitcode_members,
            },
            extraction_rows,
        );
    }
    *report_order = order.extractions;
    // Bitcode is compiled by now, its generated objects defining its names.
    *unreached = (order.unreached.into_iter()).filter(|&member| members[member].is_some()).collect();
    extract_as_wasm_ld(active, members, unreached);
    *suspensions = order.suspensions;
    *bitcode_met = (order.bitcode_met, order.bitcode_suspensions);
    *first_definitions = symbols.first_definitions(&order.first_definitions);
    // Parse starts can differ even when all objects finish in input order.
    let rebound = (!unreached.is_empty() || !order.parse.comdats().is_sorted())
        && bald_wasm_select::select::reselect_comdats(objects, active, &order.parse);
    if order.list.layout().is_sorted() {
        record_suspensions(objects, suspensions);
        return rebound.then(|| (order.list.into_layout(), true));
    }
    let mut position = vec![0; objects.len()];
    for (index, &object) in order.list.layout().iter().enumerate() {
        position[object] = index;
    }
    for (object, _) in first_definitions.iter_mut() {
        *object = position[*object];
    }
    for (object, _, _) in suspensions.iter_mut() {
        *object = position[*object];
    }
    for (object, _) in bitcode_met.0.iter_mut().flatten().filter_map(|(_, outer)| outer.as_mut()) {
        *object = position[*object];
    }
    // Follow each cycle of the permutation with swaps, in place.
    let mut done = vec![false; objects.len()];
    for start in 0..objects.len() {
        let mut index = start;
        while !done[index] {
            done[index] = true;
            let source = order.list.layout()[index];
            if source == start {
                break;
            }
            objects.swap(index, source);
            active.swap(index, source);
            index = source;
        }
    }
    for object in &mut lto.generated {
        *object = position[*object];
    }
    record_suspensions(objects, suspensions);
    Some((order.list.into_layout(), rebound))
}
fn record_suspensions(objects: &mut [Object<'_>], suspensions: &[(usize, usize, usize)]) {
    objects.iter_mut().for_each(|object| object.suspensions.clear());
    for &(object, trigger, done) in suspensions {
        objects[object].suspensions.push((trigger, done));
    }
}
