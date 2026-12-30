mod steps;
use anyhow::Result;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_archive::archive::pending::{Pending, scoped};
use bald_wasm_archive_rounds::meet::{Known, Learned};
use bald_wasm_archive_rounds::rounds;
use bald_wasm_archive_rounds::state::State;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_load_order::load_order;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use bald_wasm_reports::reports;
use bald_wasm_resolution::comdat::reselect_comdats;
use bald_wasm_resolution::reorder::{self, activate, permute, positions, record_suspensions, replay_definitions};
use bald_wasm_select::select::rules;
use bald_wasm_wrap::wrap;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
use steps::{Round, Run};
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
        lazy,
        lazy_positions,
        bitcode_positions,
        library_inputs,
        lto,
        objects,
        opts,
        shared_definitions,
        storage,
        stubs,
        timer,
    } = input;
    let mut member_ids = Vec::new();
    let bald_wasm_archive_rounds::offers::Providers { mut names, members: member_definitions, order: extraction } =
        bald_wasm_archive_rounds::offers::intern(par, &lazy, archive_pool.as_ref(), &mut member_ids)?;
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
    let slots = (!opts.relocatable()
        && opts.wrap.is_empty()
        && lto.input_count() == 0
        && lazy.iter().all(|member| member.is_native()))
    .then(|| Vec::with_capacity(names.symbol_count()));
    let exports = !opts.exports.is_empty() || !opts.export_if_defined.is_empty();
    let ordered_exports = opts.export_all || opts.export_dynamic || opts.shared() || exports;
    let mut needed: HashSet<_> = opts.undefined.iter().map(|n| names.intern(n)).collect();
    needed.extend(optional_roots.iter().copied());
    let known = Known {
        names,
        native: bald_archive_extract::IdState::new(0)?,
        needed,
        waiting_stubs: bald_wasm_archive_lto::stubs::Waiting::new(&stubs),
        slots,
        learned: Learned { ordered_exports, ..Learned::default() },
        provided: 0,
    };
    let parse_pool = bald_wasm_archive_prefetch::pool(archive_pool.as_ref(), opts, lto.input_count(), &lazy);
    let eager = objects.len();
    let mut state = State::new(objects, lazy.len(), known, stubs);
    let mut run = Run {
        eager,
        par,
        opts,
        environment,
        diagnostics,
        storage,
        timer,
        archive_pool: &archive_pool,
        lazy_positions: &lazy_positions,
        bitcode_positions: &bitcode_positions,
        library_inputs: &library_inputs,
        lto,
        shared_definitions: &shared_definitions,
        extraction_rows: Vec::new(),
        report_order: Vec::new(),
        referrers: Default::default(),
        member_bitcode: bald_wasm_archive_lto::SelectedBitcode::new(lazy.len()),
        member_definitions: &member_definitions,
        extraction,
        lazy_names,
        roots,
        optional_roots,
        stub_requests: Vec::new(),
        record_lazy_data: !lazy.is_empty() && opts.import_dynamic() && !opts.pic(),
        dtors_checked: false,
        incremental_needed: true,
        bitcode_settled: false,
        wrappers: Default::default(),
        queue: Default::default(),
        referenced_cursor: 0,
        roots_cursor: 0,
        runtime: Default::default(),
        parsed_members: Pending::new(parse_pool.map_or(0, |pool| pool.current_num_threads().saturating_mul(2))),
        unselected: Vec::new(),
        selected_for: vec![None; lazy.len()],
        wraps: opts.wrap.resolve(),
        globals: wrap::Globals::new(&opts.wrap),
        met_bitcode: Vec::new(),
        lazy,
    };
    let done = scoped(par, parse_pool.map(|pool| &**pool), |parallel| {
        // Keep resolution on the caller while scoped jobs fill ordered slots.
        // Scope completion joins unused speculative work on every return path.
        rounds(&mut Round { run: &mut run, parallel }, &mut state)
    });
    let State { mut objects, mut active, stubs, .. } = state;
    let Run { lazy, lto, mut extraction_rows, report_order, mut roots, stub_requests, wraps, met_bitcode, .. } = run;
    let wrapped = wraps.finish();
    let done = done.inspect_err(|_| {
        reports::archives(opts, &report_order, &lazy, &objects, &lto.named_inputs(), &mut extraction_rows)
    })?;
    let Some((mut defs, variants, duplicate_warnings, lazy_data)) = done else {
        return Ok(None);
    };
    bald_wasm_archive_lto::save_generated(par, opts, &lto, &objects)?;
    bald_wasm_archive_lto::shared::resolve(opts, &lto, &mut objects, &mut active, &mut defs)?;
    bald_wasm_archive_lto::stubs::retire(opts, &lto, stub_requests, (&objects, &active), &mut roots);
    reports::archives(opts, &report_order, &lazy, &objects, &lto.named_inputs(), &mut extraction_rows);
    // Where the replay met it, counting the members listed by then, which a
    // command-line position does not. Unknown without a replay: after the
    // objects, as LTO's own are.
    let ir_references = bald_wasm_replay_variants::references::references(&lto, |i| {
        (met_bitcode.get(i).copied().flatten().map(|(at, _)| at))
            .or_else(|| bitcode_positions.get(i).map(|p| p.0))
            .unwrap_or(usize::MAX)
    });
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
        wrapped,
    }))
}
/// What the replayed order says of the objects, at their new indices.
#[derive(Default)]
struct Replayed {
    /// The definitions wasm-ld met first although another definition of their
    /// name is listed before them.
    first_definitions: Vec<(usize, usize)>,
    suspensions: Vec<(usize, usize, usize)>,
    /// Order::bitcode_met and Order::bitcode_suspensions.
    bitcode_met: bald_wasm_load_order_types::BitcodeReplay,
    /// The native members among Order::unreached, whose objects are deactivated.
    unreached: Vec<usize>,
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
    /// See bald_wasm_load_order_types::Input::complete.
    complete: bool,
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
    let &Sources { opts, names, symbols, shared, .. } = sources;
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
        sources.wrapped.iter().flat_map(|name| [format!("__real_{name}"), format!("__wrap_{name}")]).collect();
    roots.extend(wrapped.iter().map(String::as_str));
    let mut roots: Vec<_> = roots.into_iter().filter_map(|name| names.find(name)).collect();
    // Speculative runtime IR is loaded before codegen discovers references.
    // Replay those roots here so all definitions in their selected members
    // precede generated references to sibling libcalls.
    roots.extend_from_slice(sources.runtime_roots);
    let bitcode = bald_wasm_archive_lto::order::symbols(lto, names, spelled.as_deref_mut());
    let libraries: Vec<_> = (shared.1.iter())
        .map(|(at, defined)| (*at, defined.iter().filter_map(|name| names.find(name)).collect()))
        .collect();
    load_order::order(&bald_wasm_load_order_types::Input {
        trace: opts.input_trace.is_some() || opts.why_extract.is_some(),
        eager: sources.eager,
        positions: sources.positions,
        definitions: sources.definitions,
        provider: &|id| sources.providers.first_provider(id),
        members: sources.members,
        symbols,
        bitcode: &bitcode,
        bitcode_positions: sources.bitcode_positions,
        bitcode_members: sources.bitcode_members,
        selected_for: sources.selected_for,
        roots: &roots,
        complete: sources.complete,
        generated,
        active,
        names: names.symbol_count() + spelled.map_or(0, |spelled| spelled.len()),
        libraries: &libraries,
        variants: sources.variants,
        met: sources.met,
        met_names: sources.met_names,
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
/// its parse order.
fn reorder<'a>(run: &mut Run<'_, 'a>, state: &mut State<'a>, order: bald_wasm_load_order_types::Order) -> Replayed {
    let Run { opts, lto, .. } = run;
    let State { objects, active, members, symbols, known, .. } = state;
    let names = &known.names;
    let ranked = bald_wasm_symbol_ranks::Names {
        names,
        symbols,
        definitions: run.member_definitions,
        providers: &run.extraction,
    };
    bald_wasm_symbol_ranks::assign(run.par, run.archive_pool.as_deref(), objects, &order, &ranked);
    for object in objects.iter_mut() {
        object.shared_weak.clear();
    }
    for &(oi, si) in &order.shared_weak {
        if oi < objects.len() {
            objects[oi].shared_weak.push(si);
        }
    }
    bald_wasm_reports::trace::replay(opts, &order.trace, objects, &lto.named_inputs(), &run.lazy);
    if opts.why_extract.is_some() {
        bald_wasm_why_replay::rewrite(
            bald_wasm_why_replay::Input {
                opts,
                events: &order.trace,
                selected: &order.extractions,
                symbol: &|id| names.get(id),
                objects,
                bitcode: &lto.named_inputs(),
                lazy: &run.lazy,
                members,
                bitcode_members: run.member_bitcode.positions(),
            },
            &mut run.extraction_rows,
        );
    }
    run.report_order = order.extractions;
    // Bitcode is compiled by now, its generated objects defining its names.
    let unreached: Vec<_> = (order.unreached.into_iter()).filter(|&member| members[member].is_some()).collect();
    activate(active, members, &unreached);
    let mut suspensions = order.suspensions;
    let mut bitcode_met = (order.bitcode_met, order.bitcode_suspensions);
    let mut first_definitions = reorder::first_definitions(symbols, &order.first_definitions);
    // Parse starts can differ even when all objects finish in input order.
    let rebound = (!unreached.is_empty() || !order.parse.comdats().is_sorted())
        && reselect_comdats(objects, active, order.parse.comdats(), &mut HashSet::new());
    let sorted = order.list.layout().is_sorted();
    if !sorted {
        let position = positions(order.list.layout());
        for (object, _) in &mut first_definitions {
            *object = position[*object];
        }
        for (object, _, _) in &mut suspensions {
            *object = position[*object];
        }
        for (object, _) in bitcode_met.0.iter_mut().flatten().filter_map(|(_, outer)| outer.as_mut()) {
            *object = position[*object];
        }
        permute(objects, active, order.list.layout());
        for object in &mut lto.generated {
            *object = position[*object];
        }
    }
    record_suspensions(objects, &suspensions);
    // The table of definitions has the objects in their old order.
    if (!sorted || rebound)
        && let Some(slots) = &mut known.slots
        && replay_definitions(
            slots,
            order.list.layout(),
            known.learned.duplicate_definitions || rebound,
            symbols,
            objects,
            active,
            rules(opts, lto),
        )
        .is_none()
    {
        known.slots = None;
    }
    Replayed { first_definitions, suspensions, bitcode_met, unreached }
}
