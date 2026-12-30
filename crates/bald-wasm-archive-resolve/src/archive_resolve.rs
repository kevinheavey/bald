mod steps;
use anyhow::Result;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_archive::archive::pending::{Pending, scoped};
use bald_wasm_archive_replay::LibraryInput;
use bald_wasm_archive_rounds::arrange::{Arrangement, follow};
use bald_wasm_archive_rounds::meet::{Known, Learned};
use bald_wasm_archive_rounds::state::State;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use bald_wasm_reports::reports;
use bald_wasm_select::select::rules;
use bald_wasm_wrap::wrap;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
use steps::Run;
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
    /// Reports a phase of the link.
    pub phase: &'ctx dyn Fn(&str),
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
        phase,
    } = input;
    let mut member_ids = Vec::new();
    let bald_wasm_archive_rounds::offers::Providers { mut names, members: member_definitions, order: extraction } =
        bald_wasm_archive_rounds::offers::intern(par, &lazy, archive_pool.as_ref(), &mut member_ids)?;
    // Include interned bitcode metadata, unlike the native fast-path estimate.
    let lazy_names = names.symbol_count();
    phase("wasm-inputs");
    let mut roots = opts.exports.clone();
    if let Some(entry) = opts.module.entry.as_deref() {
        roots.push(entry.to_owned());
    }
    let mut optional_roots = Vec::new();
    for name in &opts.export_if_defined {
        let id = names.intern(name);
        if extraction.first_unselected_provider(&id).is_some() {
            optional_roots.push(id);
        }
    }
    let slots = (!opts.relocatable()
        && opts.wrap.is_empty()
        && lto.input_count() == 0
        && lazy.iter().all(|member| member.is_native()))
    .then(|| Vec::with_capacity(names.symbol_count()));
    let exports = !opts.exports.is_empty() || !opts.export_if_defined.is_empty();
    let ordered_exports = opts.export_all || opts.export_dynamic || opts.shared() || exports;
    let mut needed = HashSet::new();
    for name in &opts.undefined {
        needed.insert(names.intern(name));
    }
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
    let (done, lazy, lto, mut extraction_rows, report_order, mut roots, stub_requests, wraps, met_bitcode) =
        scoped(par, parse_pool.map(|pool| &**pool), |parallel| {
            // Keep resolution on the caller while scoped jobs fill ordered slots.
            // Scope completion joins unused speculative work on every return path.
            let mut run = Run {
                parallel,
                eager,
                par,
                opts,
                environment,
                diagnostics,
                storage,
                phase,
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
            let done = steps::load(&mut run, &mut state);
            let Run { lazy, lto, extraction_rows, report_order, roots, stub_requests, wraps, met_bitcode, .. } = run;
            (done, lazy, lto, extraction_rows, report_order, roots, stub_requests, wraps, met_bitcode)
        });
    let State { mut objects, mut active, stubs, .. } = state;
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
/// Put the objects in the order wasm-ld lists them, with COMDATs selected in
/// its parse order.
fn reorder<'a>(
    run: &mut Run<'_, '_, '_, 'a>,
    state: &mut State<'a>,
    order: bald_wasm_load_order_types::Order,
) -> Replayed {
    let Run { opts, lto, .. } = run;
    let State { objects, members, symbols, known, .. } = state;
    let names = &known.names;
    let ranked = bald_wasm_symbol_ranks::Names {
        names,
        symbols,
        definitions: run.member_definitions,
        providers: &run.extraction,
    };
    let mut insertions =
        bald_wasm_symbol_ranks::insertions(run.par, run.archive_pool.as_deref(), objects, &order, &ranked);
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
    let mut suspensions = order.suspensions;
    let mut bitcode_met = (order.bitcode_met, order.bitcode_suspensions);
    let arrangement = Arrangement { parse: order.parse.comdats(), layout: order.list.layout(), unreached: &unreached };
    let (first_definitions, position) =
        follow(state, &arrangement, &order.first_definitions, &mut insertions, rules(opts, lto));
    if let Some(position) = position {
        for (object, _, _) in &mut suspensions {
            *object = position[*object];
        }
        for met in &mut bitcode_met.0 {
            if let Some((_, Some((object, _)))) = met {
                *object = position[*object];
            }
        }
        for object in &mut lto.generated {
            *object = position[*object];
        }
    }
    Replayed { first_definitions, suspensions, bitcode_met, unreached }
}
