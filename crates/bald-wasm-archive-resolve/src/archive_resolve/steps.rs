//! What each step of archive resolution does.
use super::{Sources, first_met, reorder, replay};
use anyhow::Result;
use bald_archive_extract::IdState;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_archive::archive::pending::Pending;
use bald_wasm_archive_rounds::meet::Known;
use bald_wasm_archive_rounds::state::{Context, State};
use bald_wasm_archive_rounds::{Generated, Steps};
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_got_module::GotModule;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_load_order_types::Order;
use bald_wasm_names::names::Names;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use bald_wasm_parse::parse;
use bald_wasm_reports::reports;
use bald_wasm_resolution::reorder::activate;
use bald_wasm_resolution::winner::keep_first_definitions;
use bald_wasm_select::select::{definitions, rules};
use bald_wasm_wrap::wrap;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;

/// What decides which member comes next, and what is reported.
pub(super) struct Run<'r, 'a> {
    pub par: &'r bald_par::Par,
    pub opts: &'r Options,
    pub environment: bald_env::WorkerConfig,
    pub diagnostics: &'r bald_args_diagnostics::Diagnostics,
    pub storage: &'a bald_input_storage::LinkStorage,
    pub timer: &'r mut bald_timing::Timer,
    pub archive_pool: &'r Option<ArchivePool>,
    pub lazy: Vec<Lazy<'a>>,
    pub lazy_positions: &'r [usize],
    pub bitcode_positions: &'r [(usize, usize)],
    pub library_inputs: &'r [super::LibraryInput],
    pub lto: bald_wasm_lto::lto::Lto<'a>,
    pub shared_definitions: &'r HashMap<String, usize>,
    pub extraction_rows: Vec<bald_wasm_why_replay::Row>,
    pub report_order: Vec<(usize, Option<usize>)>,
    pub referrers: reports::Referrers<'a>,
    pub eager: usize,
    pub member_bitcode: bald_wasm_archive_lto::SelectedBitcode,
    pub member_definitions: &'r [&'r [usize]],
    pub extraction: bald_archive_providers::IdMemberOrder,
    pub lazy_names: usize,
    pub roots: Vec<String>,
    pub optional_roots: Vec<usize>,
    pub stub_requests: Vec<bald_wasm_archive_lto::stubs::Request>,
    pub record_lazy_data: bool,
    pub dtors_checked: bool,
    /// Before code generation, definitions only accumulate: keep the unresolved
    /// frontier instead of rebuilding it from every reference after each member,
    /// adding each wrap's names when it is decided. Later rounds recompute it.
    pub incremental_needed: bool,
    /// Whether the frontier has none of the names bitcode defines.
    pub bitcode_settled: bool,
    pub wrappers: wrap::Wrappers,
    pub queue: bald_archive_providers::IdProviderQueue,
    pub referenced_cursor: usize,
    pub roots_cursor: usize,
    pub runtime: bald_wasm_archive_lto::Runtime,
    pub parsed_members: Pending<Result<Object<'a>>>,
    pub unselected: Vec<(usize, usize)>,
    pub selected_for: Vec<Option<usize>>,
    pub wraps: bald_wasm_names::wrapping::WrapResolution<'r>,
    pub globals: wrap::Globals<'a>,
    /// Where the last replay met each bitcode file (Order::bitcode_met).
    pub met_bitcode: Vec<Option<bald_wasm_load_order_types::BitcodeMet>>,
}

/// Whether no object or shared library that is loaded defines a name.
fn unresolved(known: (&IdState, &Names<'_>), shared: &HashMap<String, usize>, id: usize) -> bool {
    !known.0.is_defined(id) && (shared.is_empty() || !shared.contains_key(known.1.get(id)))
}

/// The definitions, variants, warnings of duplicates and lazy data, unless
/// the link ends with an index.
pub(super) type Done<'a> = Option<(
    Definitions<'a>,
    BTreeMap<String, bald_wasm_variants::variants::Resolution>,
    Vec<String>,
    HashSet<&'a str>,
)>;

pub(super) struct Round<'x, 'scope, 'r, 'a> {
    pub run: &'x mut Run<'r, 'a>,
    /// The parse pool and the scope its jobs run in, when parsing is parallel.
    pub parallel: Option<(&'x rayon::ThreadPool, bald_par::ScopeFifo<'x, 'scope>)>,
}

impl<'scope, 'r: 'scope, 'a: 'scope> Steps<'a> for Round<'_, 'scope, 'r, 'a> {
    type Done = Done<'a>;
    type Order = Option<Order>;

    fn reject(&mut self, objects: &mut [Object<'a>], processed: usize) {
        let run = &mut *self.run;
        if !run.lto.winning_comdats.is_empty() {
            for (index, object) in objects.iter_mut().enumerate().skip(processed) {
                if run.lto.generated.contains(&index) {
                    continue;
                }
                object.rejected_comdats.extend(
                    object
                        .comdats
                        .iter()
                        .filter(|group| run.lto.winning_comdats.contains(group.name))
                        .map(|group| group.name.to_owned()),
                );
            }
        }
    }

    fn direct(&mut self, state: &State<'a>) -> Result<Option<Done<'a>>> {
        let run = &mut *self.run;
        // Eager-only native links have no extraction fixpoint to compute.
        // Resolve their definitions directly instead of interning every symbol
        // into a second table used solely to discover additional inputs. Stubs, LTO
        // and the names a library before an object inserts need the closure below.
        let library_first = run.library_inputs.iter().any(|&((before, _, _), _)| before < run.eager);
        if run.lazy.is_empty()
            && run.lto.input_count() == 0
            && !run.lto.dirty()
            && state.stubs.is_empty()
            && !library_first
        {
            let global =
                if run.opts.wrap.is_empty() { HashSet::new() } else { wrap::globals(&state.objects, &state.active) };
            while run.wraps.next(|name| global.contains(name) || run.shared_definitions.contains_key(name)) {}
            let mut duplicate_warnings = Vec::new();
            let (defs, variants) = definitions(
                run.par,
                &state.objects,
                &state.active,
                run.opts,
                &mut duplicate_warnings,
                &run.lto,
                run.archive_pool.as_deref(),
                &[],
                run.bitcode_positions,
                (&[], &[]),
            )?;
            return Ok(Some(Some((defs, variants, duplicate_warnings, HashSet::new()))));
        }
        Ok(None)
    }

    fn context(&self) -> Context<'_> {
        let run = &*self.run;
        Context {
            record_lazy_data: run.record_lazy_data,
            lazy_names: run.lazy_names,
            eager: run.eager,
            extraction: &run.extraction,
            lazy_positions: run.lazy_positions,
            offers: run.member_definitions,
            same_names: run.opts.wrap.is_empty(),
            rules: rules(run.opts, &run.lto),
        }
    }

    fn choose(&mut self, known: &mut Known<'a>, stubs: &mut HashMap<String, Vec<String>>) -> Result<Option<usize>> {
        let run = &mut *self.run;
        let ready = run.incremental_needed && run.queue.exact() && run.runtime.needed.is_empty();
        if ready && (run.bitcode_settled || !run.lto.dirty()) {
            // Definitions leave the frontier as they are added. Admit only
            // new references, and select without rescanning the frontier.
            let bitcode = run.lto.new_references(&mut known.names, &mut known.needed)?;
            let fresh: Vec<_> = run.roots[run.roots_cursor..].iter().map(|n| known.names.intern(n)).collect();
            run.roots_cursor = run.roots.len();
            for &id in bitcode.iter().chain(&known.learned.referenced[run.referenced_cursor..]).chain(&fresh) {
                let defined = run.lto.dirty() && run.lto.has_extraction_definition(id);
                if !defined
                    && unresolved((&known.native, &known.names), run.shared_definitions, id)
                    && known.needed.insert(id)
                {
                    run.queue.push(&run.extraction, id);
                }
            }
            known.waiting_stubs.note(
                bitcode
                    .into_iter()
                    .chain(known.learned.referenced[run.referenced_cursor..].iter().copied())
                    .chain(fresh),
            );
            run.referenced_cursor = known.learned.referenced.len();
        } else {
            known.waiting_stubs.rescan();
            if run.incremental_needed {
                known.needed.extend(known.learned.referenced[run.referenced_cursor..].iter().copied());
                run.referenced_cursor = known.learned.referenced.len();
                known.needed.extend(run.roots[run.roots_cursor..].iter().map(|n| known.names.intern(n)));
                run.roots_cursor = run.roots.len();
            } else {
                known.needed.clear();
                known.needed.extend(known.learned.referenced.iter().copied());
                known.needed.extend(run.roots.iter().chain(&run.opts.undefined).map(|n| known.names.intern(n)));
                known.needed.extend(run.optional_roots.iter().copied());
            }
            known.needed.extend(run.runtime.needed.iter().copied());
            run.lto.extend_needed(&mut known.names, &mut known.needed)?;
            if !run.incremental_needed {
                wrap::needed(run.wraps.names(), &mut known.names, &mut known.needed);
            }
            // Selected bitcode can define what wrapping references, as it
            // can any other name above; no member is selected for it.
            let wrapping = !run.wraps.names().is_empty();
            known.needed.retain(|&n| {
                unresolved((&known.native, &known.names), run.shared_definitions, n)
                    && !(wrapping && run.lto.has_extraction_definition(n))
            });
            run.queue.rebuild(&run.extraction, &known.needed);
        }
        run.bitcode_settled = run.lto.dirty();
        bald_wasm_archive_lto::stubs::activate(
            (stubs, &mut known.waiting_stubs),
            run.wraps.names(),
            (&known.learned.weak_stubs, &run.lto, run.shared_definitions),
            (&mut run.roots, &mut run.stub_requests),
            &mut known.names,
            &known.native,
            &mut known.needed,
            &run.extraction,
            &mut run.queue,
        );
        let forced =
            std::iter::from_fn(|| run.unselected.pop()).find(|&(member, _)| run.extraction.select_member(member));
        let selected_member = match forced {
            Some((member, id)) => {
                // wasm-ld has this member before it decides what to wrap.
                (run.wraps, run.wrappers) = (run.opts.wrap.resolve(), Default::default());
                run.selected_for[member] = Some(id);
                Some(member)
            }
            None => (run.queue.select(&mut run.extraction, |id| known.needed.contains(&id))).inspect(|&member| {
                run.selected_for[member] =
                    (run.member_definitions[member].iter().copied()).find(|id| known.needed.contains(id));
            }),
        };
        bald_wasm_archive_prefetch::prefetch(bald_wasm_archive_prefetch::Prefetch {
            parallel: self.parallel,
            opts: run.opts,
            lazy: &run.lazy,
            needed: &known.needed,
            extraction: &run.extraction,
            selected_member,
            parsed_members: &mut run.parsed_members,
            queue: &mut run.queue,
        });
        Ok(selected_member)
    }

    fn load(
        &mut self,
        index: usize,
        objects: &[Object<'a>],
        active: &[bool],
        known: &mut Known<'a>,
    ) -> Result<Option<Object<'a>>> {
        let run = &mut *self.run;
        known.waiting_stubs.note(run.member_definitions[index].iter().copied());
        let member = &mut run.lazy[index];
        if run.opts.why_extract.is_some() {
            // What it is selected for is a definition of it that is needed.
            let symbol = known.names.get(run.selected_for[index].unwrap()).to_owned();
            let (inputs, positions) = (run.lto.named_inputs(), run.bitcode_positions);
            let reference = run.referrers.first(objects, active, &inputs, positions, run.opts, &symbol);
            run.extraction_rows.push((index, (reference, member.name.to_owned(), symbol)));
        }
        let object = if member.is_native() {
            // A selected member can introduce an earlier dependency than
            // another cached member. Consume errors only when selected.
            // The parse error already names the member.
            let mut object = run
                .parsed_members
                .remove(run.par, &index)
                .unwrap_or_else(|| parse::parse_for_link(run.opts, member.name.to_owned(), member.bytes))?;
            object.lazy = true;
            if object.comdats.is_empty() && run.opts.wrap.is_empty() {
                // The parsed member has exactly the scanned definitions.
                known.native.add_definitions(run.member_definitions[index].iter().copied())?;
                run.member_definitions[index].iter().for_each(|id| _ = known.needed.remove(id));
            }
            // A new native reference/definition can change the visibility or
            // winner of an IR definition. Merely satisfying an IR declaration
            // does not invalidate the generated code.
            if !run.lto.generated.is_empty()
                && object.symbols.iter().any(|s| !s.local() && run.lto.has_definition(s.name))
            {
                run.lto.invalidate();
            }
            Some(object)
        } else {
            run.member_bitcode.admit(index, &mut run.lazy, &mut run.lto, run.opts)?;
            None
        };
        reports::record(run.opts, &mut run.report_order, index, run.selected_for[index]);
        Ok(object)
    }

    fn widen(&mut self, objects: &[Object<'a>], active: &[bool], known: &mut Known<'a>) -> bool {
        let run = &mut *self.run;
        if !run.dtors_checked {
            run.dtors_checked = true;
            if run.opts.command_dtors(known.learned.ctors_used || run.lto.has_symbol("__wasm_call_ctors"))
                && known.names.find("__wasm_call_dtors").is_some()
            {
                run.roots.push("__wasm_call_dtors".into());
            }
        } else if run.wraps.next(|name| {
            // As in wasm-ld, a name only -u or --export asks for has no
            // symbol to wrap: an input must reference, define or offer it.
            known.names.find(name).is_some_and(|id| run.extraction.first_unselected_provider(&id).is_some())
                || run.lto.has_symbol(name)
                || run.shared_definitions.contains_key(name)
                || run.globals.contains(objects, active, name)
        }) {
            let defined = |id| run.lto.dirty() && run.lto.has_extraction_definition(id);
            for id in run.wrappers.decide(run.wraps.names(), &mut known.names, &mut known.needed, |id, names| {
                !defined(id) && unresolved((&known.native, names), run.shared_definitions, id)
            }) {
                run.queue.push(&run.extraction, id);
            }
        } else {
            return false;
        }
        true
    }

    fn generate(&mut self, state: &mut State<'a>) -> Result<Generated<Done<'a>>> {
        let run = &mut *self.run;
        if !run.lto.dirty() {
            return Ok(Generated::Nothing);
        }
        let State { objects, active, members, symbols, known, stubs, processed, comdats, .. } = state;
        if bald_wasm_archive_lto::stubs::preserve_runtime(&run.lto, stubs, &mut run.roots)? {
            return Ok(Generated::Again);
        }
        let variants = bald_wasm_replay_variants::signature_variants(objects, symbols, run.lto.input_count() > 0)?;
        let (met, met_names) = bald_wasm_replay_variants::met_variants(objects, symbols, &run.lto, &known.names)?;
        let sources = Sources {
            opts: run.opts,
            names: &known.names,
            eager: run.eager,
            positions: run.lazy_positions,
            definitions: run.member_definitions,
            providers: &run.extraction,
            members,
            symbols,
            bitcode_positions: run.bitcode_positions,
            bitcode_members: run.member_bitcode.positions(),
            selected_for: &run.selected_for,
            shared: (run.shared_definitions, run.library_inputs),
            dtors: run.roots.iter().any(|root| root == "__wasm_call_dtors"),
            runtime_roots: &run.runtime.selected_roots,
            complete: run.lto.input_count() == 0 && stubs.is_empty() && !run.opts.relocatable(),
            wrapped: run.wraps.names(),
            variants: &variants,
            met: &met,
            met_names: &met_names,
            groups: None,
        };
        use bald_wasm_archive_lto::{Action, Round};
        let (first_met, order) = first_met(&sources, active, &run.lto);
        let shared_weak = bald_wasm_archive_lto::shared::bitcode_names(&run.lto, objects, active, &order.shared_weak);
        let met = bald_wasm_replay_variants::met_verdicts(&order, objects, &run.lto, &known.names);
        if !order.unselected.is_empty() {
            run.unselected.extend(order.unselected.into_iter().rev());
            return Ok(Generated::Again);
        }
        // Include runtime IR and post-codegen native providers that
        // replay could not reach from pre-LTO references.
        let parsed_order = bald_wasm_archive_lto::order::parse_ranks(objects, &run.lto, &order.file_parse);
        let unreached = order.unreached;
        activate(active, members, &unreached);
        run.extraction_rows.retain(|(member, _)| !unreached.contains(member));
        if run.member_bitcode.return_unreached(&unreached, &mut run.lazy, &mut run.lto, |member| {
            run.extraction.deselect(member);
            run.queue.invalidate();
        })? {
            if run.lto.input_count() == 0 {
                // Nothing is left to compile.
                for object in run.lto.retire_generated() {
                    active[object] = false;
                }
            }
            return Ok(Generated::Again);
        }
        match bald_wasm_archive_lto::compile(
            run.par,
            Round {
                opts: run.opts,
                environment: run.environment,
                diagnostics: run.diagnostics,
                storage: run.storage,
                timer: run.timer,
                archive_pool: run.archive_pool,
                objects,
                active,
                lazy: &run.lazy,
                lto: &mut run.lto,
                names: &mut known.names,
                native: &mut known.native,
                referenced: &mut known.learned.referenced,
                processed,
                comdats,
                extraction: &run.extraction,
                shared_definitions: run.shared_definitions,
                input_order: &parsed_order,
                first_met: &first_met,
                met: &met,
                shared_weak: &shared_weak,
                file_parse: &order.file_parse,
                bitcode_parse: &order.bitcode_parse,
                roots: &run.roots,
                runtime: &mut run.runtime,
            },
        )? {
            Action::SelectMore => return Ok(Generated::Again),
            Action::IndexOnly => return Ok(Generated::Done(None)),
            Action::Generated => run.incremental_needed = false,
        }
        Ok(Generated::Again)
    }

    fn order(&mut self, state: &State<'a>) -> Result<Option<Option<Order>>> {
        let run = &mut *self.run;
        let State { objects, active, members, symbols, known, stubs, .. } = state;
        let variants = bald_wasm_replay_variants::signature_variants(objects, symbols, run.lto.input_count() > 0)?;
        // wasm-ld extracts a member for a reference it meets before
        // another file defines the name, which selection skips: replay
        // when a referenced name defined here is also lazy.
        let contested = || {
            run.lto.input_count() > 0
                || (known.learned.referenced.iter()).any(|&id| {
                    (known.native.is_defined(id) || run.shared_definitions.contains_key(known.names.get(id)))
                        && run.extraction.first_unselected_provider(&id).is_some()
                })
        };
        // A name an explicit import spelling constrains may be offered
        // lazily before references that then record no spelling.
        let lazy_constraints = || {
            (objects.iter().zip(active)).any(|(o, &a)| {
                a && o.import_constraints.iter().any(|&si| {
                    (known.names.find(o.symbols[si].name))
                        .is_some_and(|id| run.extraction.first_unselected_provider(&id).is_some())
                })
            })
        };
        let replayed = !run.shared_definitions.is_empty()
            || members.iter().any(Option::is_some)
            || (known.learned.ordered_exports && known.learned.lazy_symbol_order)
            || contested()
            || !run.opts.trace_symbols.is_empty()
            || lazy_constraints();
        if !replayed {
            return Ok(Some(None));
        }
        // Bitcode has groups that no object shows.
        let split =
            run.lto.input_count() == 0 && !bald_wasm_replay_variants::groups::agree(objects, symbols, &known.names);
        let groups = split.then(|| bald_wasm_replay_variants::groups::all(objects));
        let sources = Sources {
            opts: run.opts,
            names: &known.names,
            eager: run.eager,
            positions: run.lazy_positions,
            definitions: run.member_definitions,
            providers: &run.extraction,
            members,
            symbols,
            bitcode_positions: run.bitcode_positions,
            bitcode_members: run.member_bitcode.positions(),
            selected_for: &run.selected_for,
            shared: (run.shared_definitions, run.library_inputs),
            dtors: run.roots.iter().any(|root| root == "__wasm_call_dtors"),
            runtime_roots: &run.runtime.selected_roots,
            complete: run.lto.input_count() == 0 && stubs.is_empty() && !run.opts.relocatable(),
            wrapped: run.wraps.names(),
            variants: &variants,
            met: &[],
            met_names: &Default::default(),
            groups: groups.as_ref(),
        };
        let order = replay(&sources, active, &run.lto, &run.lto.generated, None);
        if order.unselected.is_empty() {
            return Ok(Some(Some(order)));
        }
        run.unselected.extend(order.unselected.into_iter().rev());
        Ok(None)
    }

    fn finish(&mut self, state: &mut State<'a>, order: Option<Order>) -> Result<Done<'a>> {
        let run = &mut *self.run;
        let replayed = order.map(|order| reorder(run, state, order)).unwrap_or_default();
        let State { objects, active, known, .. } = state;
        if !replayed.unreached.is_empty() {
            replayed.unreached.iter().for_each(|&member| run.extraction.deselect(member));
            run.extraction_rows.retain(|(member, _)| !replayed.unreached.contains(member));
        }
        let mut lazy_data: HashSet<_> = (known.learned.weak_data)
            .iter()
            .filter(|(id, _)| run.extraction.first_unselected_provider(id).is_some())
            .map(|&(_, name)| name)
            .collect();
        // PIC inputs still require their existing loader-supplied GOT
        // globals, even when the final output is not itself PIC.
        if !lazy_data.is_empty() {
            for (object, _) in objects.iter().zip(&*active).filter(|(_, active)| **active) {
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
        run.met_bitcode.clone_from(&replayed.bitcode_met.0);
        if let Some(slots) = known.slots.take() {
            let mut defs = Definitions::Interned { names: std::mem::take(&mut known.names), slots };
            keep_first_definitions(objects, rules(run.opts, &run.lto), &mut defs, &replayed.first_definitions);
            return Ok(Some((defs, BTreeMap::new(), duplicate_warnings, lazy_data)));
        }
        // An archive member's bitcode has no command-line position:
        // wasm-ld meets it once the objects listed before it finished.
        let met_positions: Vec<_> = (0..run.lto.input_count())
            .map(|i| {
                (replayed.bitcode_met.0.get(i).copied().flatten().map(|(at, _)| (at, 0)))
                    .or_else(|| run.bitcode_positions.get(i).copied())
                    .unwrap_or((objects.len(), 0))
            })
            .collect();
        let (mut defs, variants) = definitions(
            run.par,
            objects,
            active,
            run.opts,
            &mut duplicate_warnings,
            &run.lto,
            run.archive_pool.as_deref(),
            &replayed.suspensions,
            &met_positions,
            (&replayed.bitcode_met.0, &replayed.bitcode_met.1),
        )?;
        keep_first_definitions(objects, rules(run.opts, &run.lto), &mut defs, &replayed.first_definitions);
        Ok(Some((defs, variants, duplicate_warnings, lazy_data)))
    }
}
