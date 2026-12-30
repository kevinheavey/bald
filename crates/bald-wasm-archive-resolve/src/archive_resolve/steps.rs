//! What each step of archive resolution does.
use super::{LibraryInput, Replayed, reorder};
use anyhow::Result;
use bald_archive_extract::IdState;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_archive::archive::pending::Pending;
use bald_wasm_archive_replay::{Sources, first_met, replay};
use bald_wasm_archive_rounds::arrange::table;
use bald_wasm_archive_rounds::meet::Known;
use bald_wasm_archive_rounds::state::{Context, State};
use bald_wasm_archive_rounds::{Generated, Steps, rounds};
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
pub(super) struct Run<'x, 'scope, 'r, 'a> {
    /// The parse pool and the scope its jobs run in, when parsing is parallel.
    pub parallel: Option<(&'x rayon::ThreadPool, bald_par::ScopeFifo<'x, 'scope>)>,
    pub par: &'r bald_par::Par,
    pub opts: &'r Options,
    pub environment: bald_env::WorkerConfig,
    pub diagnostics: &'r bald_args_diagnostics::Diagnostics,
    pub storage: &'a bald_input_storage::LinkStorage,
    /// Reports a phase of code generation.
    pub phase: &'r dyn Fn(&str),
    pub archive_pool: &'r Option<ArchivePool>,
    pub lazy: Vec<Lazy<'a>>,
    pub lazy_positions: &'r [usize],
    pub bitcode_positions: &'r [(usize, usize)],
    pub library_inputs: &'r [LibraryInput],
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

/// What can define a name.
struct Definers<'x, 'a> {
    native: &'x IdState,
    names: &'x Names<'a>,
    lto: &'x bald_wasm_lto::lto::Lto<'a>,
    shared: &'x HashMap<String, usize>,
    providers: &'x bald_archive_providers::IdMemberOrder,
}

impl Definers<'_, '_> {
    /// New references join the frontier, unless something defines their names.
    #[inline]
    fn admit(&self, ids: &[usize], needed: &mut HashSet<usize>, queue: &mut bald_archive_providers::IdProviderQueue) {
        for &id in ids {
            let defined = self.lto.dirty() && self.lto.has_extraction_definition(id);
            if !defined && unresolved((self.native, self.names), self.shared, id) && needed.insert(id) {
                queue.push(self.providers, id);
            }
        }
    }
}

impl<'a> Run<'_, '_, '_, 'a> {
    /// Definitions leave the frontier as they are added. Admit only new
    /// references, and select without rescanning the frontier.
    fn admit_new(&mut self, known: &mut Known<'a>) -> Result<()> {
        let bitcode = self.lto.new_references(&mut known.names, &mut known.needed)?;
        let mut fresh = Vec::new();
        for name in &self.roots[self.roots_cursor..] {
            fresh.push(known.names.intern(name));
        }
        self.roots_cursor = self.roots.len();
        let referenced = &known.learned.referenced[self.referenced_cursor..];
        let definers = Definers {
            native: &known.native,
            names: &known.names,
            lto: &self.lto,
            shared: self.shared_definitions,
            providers: &self.extraction,
        };
        for ids in [&bitcode, referenced, &fresh] {
            definers.admit(ids, &mut known.needed, &mut self.queue);
            known.waiting_stubs.note(ids);
        }
        self.referenced_cursor = known.learned.referenced.len();
        Ok(())
    }

    /// Find all names that need a definition again.
    fn recompute(&mut self, known: &mut Known<'a>) -> Result<()> {
        known.waiting_stubs.rescan();
        if !self.incremental_needed {
            known.needed.clear();
            self.referenced_cursor = 0;
            self.roots_cursor = 0;
        }
        known.needed.extend(&known.learned.referenced[self.referenced_cursor..]);
        for name in &self.roots[self.roots_cursor..] {
            let id = known.names.intern(name);
            known.needed.insert(id);
        }
        if self.incremental_needed {
            self.referenced_cursor = known.learned.referenced.len();
            self.roots_cursor = self.roots.len();
        } else {
            for name in &self.opts.undefined {
                let id = known.names.intern(name);
                known.needed.insert(id);
            }
            known.needed.extend(&self.optional_roots);
        }
        known.needed.extend(&self.runtime.needed);
        self.lto.extend_needed(&mut known.names, &mut known.needed)?;
        if !self.incremental_needed {
            wrap::needed(self.wraps.names(), &mut known.names, &mut known.needed);
        }
        // Selected bitcode can define what wrapping references, as it
        // can any other name above; no member is selected for it.
        let wrapping = !self.wraps.names().is_empty();
        let (native, names, lto, shared) = (&known.native, &known.names, &self.lto, self.shared_definitions);
        known
            .needed
            .retain(|&n| unresolved((native, names), shared, n) && !(wrapping && lto.has_extraction_definition(n)));
        self.queue.rebuild(&self.extraction, &known.needed);
        Ok(())
    }

    /// Without an order, the objects stay in that of the command.
    fn arrange(&mut self, state: &mut State<'a>, order: Option<Order>) -> Replayed {
        match order {
            Some(order) => reorder(self, state, order),
            None => Replayed::default(),
        }
    }

    /// Members that wasm-ld never reaches are as if they had not been loaded.
    fn drop_unreached(&mut self, unreached: &[usize]) {
        if !unreached.is_empty() {
            for &member in unreached {
                self.extraction.deselect(member);
            }
            self.extraction_rows.retain(|(member, _)| !unreached.contains(member));
        }
    }

    /// Weakly referenced data that an archive could still define.
    fn lazy_data(&self, state: &State<'a>) -> HashSet<&'a str> {
        let mut lazy_data: HashSet<_> = (state.known.learned.weak_data)
            .iter()
            .filter(|(id, _)| self.extraction.first_unselected_provider(id).is_some())
            .map(|&(_, name)| name)
            .collect();
        // PIC inputs still require their existing loader-supplied GOT
        // globals, even when the final output is not itself PIC.
        if !lazy_data.is_empty() {
            for (object, _) in state.objects.iter().zip(&state.active).filter(|(_, active)| **active) {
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
        lazy_data
    }

    /// Find the definitions if the rounds kept no table of them.
    fn define(&self, state: &State<'a>, replayed: &Replayed, lazy_data: HashSet<&'a str>) -> Result<Done<'a>> {
        let State { objects, active, .. } = state;
        let mut duplicate_warnings = Vec::new();
        // An archive member's bitcode has no command-line position:
        // wasm-ld meets it once the objects listed before it finished.
        let met_positions: Vec<_> = (0..self.lto.input_count())
            .map(|i| {
                (replayed.bitcode_met.0.get(i).copied().flatten().map(|(at, _)| (at, 0)))
                    .or_else(|| self.bitcode_positions.get(i).copied())
                    .unwrap_or((objects.len(), 0))
            })
            .collect();
        let (mut defs, variants) = definitions(
            self.par,
            objects,
            active,
            self.opts,
            &mut duplicate_warnings,
            &self.lto,
            self.archive_pool.as_deref(),
            &replayed.suspensions,
            &met_positions,
            (&replayed.bitcode_met.0, &replayed.bitcode_met.1),
        )?;
        keep_first_definitions(objects, rules(self.opts, &self.lto), &mut defs, &replayed.first_definitions);
        Ok(Some((defs, variants, duplicate_warnings, lazy_data)))
    }

    /// Whether `--wrap` takes another name.
    fn wrap_more(&mut self, objects: &[Object<'a>], active: &[bool], known: &mut Known<'a>) -> bool {
        let run = &mut *self;
        if run.wraps.next(|name| {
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
            return true;
        }
        false
    }

    /// Compile the selected bitcode.
    fn compile(&mut self, state: &mut State<'a>) -> Result<Generated<Done<'a>>> {
        let run = &mut *self;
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
                phase: run.phase,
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

    /// The object of a native member.
    fn parsed(&mut self, index: usize, known: &mut Known<'a>) -> Result<Object<'a>> {
        // A selected member can introduce an earlier dependency than
        // another cached member. Consume errors only when selected.
        // The parse error already names the member.
        let parsed = match self.parsed_members.remove(self.par, &index) {
            Some(parsed) => parsed,
            None => {
                let member = &self.lazy[index];
                parse::parse_for_link(self.opts, member.name.to_owned(), member.bytes)
            }
        };
        let mut object = parsed?;
        object.lazy = true;
        if object.comdats.is_empty() && self.opts.wrap.is_empty() {
            // The parsed member has exactly the scanned definitions.
            known.native.add_definitions(self.member_definitions[index].iter().copied())?;
            for id in self.member_definitions[index] {
                known.needed.remove(id);
            }
        }
        self.outdate(&object);
        Ok(object)
    }

    /// A new native reference or definition can change the visibility or
    /// winner of an IR definition. Merely satisfying an IR declaration
    /// does not invalidate the generated code.
    fn outdate(&mut self, object: &Object<'a>) {
        if self.lto.generated.is_empty() {
            return;
        }
        if object.symbols.iter().any(|s| !s.local() && self.lto.has_definition(s.name)) {
            self.lto.invalidate();
        }
    }

    /// Note why a member is extracted, for `--why-extract`.
    fn explain(&mut self, index: usize, objects: &[Object<'a>], active: &[bool], names: &Names<'a>) {
        if self.opts.why_extract.is_none() {
            return;
        }
        // What it is selected for is a definition of it that is needed.
        let symbol = names.get(self.selected_for[index].unwrap()).to_owned();
        let (inputs, positions) = (self.lto.named_inputs(), self.bitcode_positions);
        let reference = self.referrers.first(objects, active, &inputs, positions, self.opts, &symbol);
        self.extraction_rows.push((index, (reference, self.lazy[index].name.to_owned(), symbol)));
    }

    /// Bring the names that need a definition up to date.
    fn update(&mut self, known: &mut Known<'a>) -> Result<()> {
        let ready = self.incremental_needed && self.queue.exact() && self.runtime.needed.is_empty();
        if ready && (self.bitcode_settled || !self.lto.dirty()) {
            return self.admit_new(known);
        }
        self.recompute(known)
    }

    /// The member to load next.
    fn next(&mut self, needed: &HashSet<usize>) -> Option<usize> {
        let forced = self.forced();
        if forced.is_some() {
            return forced;
        }
        self.wanted(needed)
    }

    /// A member that the order of the inputs asks for.
    fn forced(&mut self) -> Option<usize> {
        while let Some((member, id)) = self.unselected.pop() {
            if self.extraction.select_member(member) {
                // wasm-ld has this member before it decides what to wrap.
                self.wraps = self.opts.wrap.resolve();
                self.wrappers = Default::default();
                self.selected_for[member] = Some(id);
                return Some(member);
            }
        }
        None
    }

    /// The next member that defines a name which needs a definition.
    fn wanted(&mut self, needed: &HashSet<usize>) -> Option<usize> {
        let member = self.queue.select(&mut self.extraction, |id| needed.contains(&id))?;
        self.selected_for[member] = self.member_definitions[member].iter().copied().find(|id| needed.contains(id));
        Some(member)
    }
}

/// Load every member that the link needs, and find the definitions.
pub(super) fn load<'scope, 'r: 'scope, 'a: 'scope>(
    run: &mut Run<'_, 'scope, 'r, 'a>,
    state: &mut State<'a>,
) -> Result<Done<'a>> {
    rounds(run, state)
}

impl<'scope, 'r: 'scope, 'a: 'scope> Steps<'a> for Run<'_, 'scope, 'r, 'a> {
    type Done = Done<'a>;
    type Order = Option<Order>;

    fn reject<'s>(&'s mut self, objects: &mut [Object<'a>], processed: usize)
    where
        'a: 's,
    {
        let run = &mut *self;
        if !run.lto.winning_comdats.is_empty() {
            #[expect(clippy::needless_range_loop, reason = "Aeneas has no model of iter_mut().enumerate()")]
            for index in processed..objects.len() {
                if run.lto.generated.contains(&index) {
                    continue;
                }
                let object = &mut objects[index];
                for group in &object.comdats {
                    if run.lto.winning_comdats.contains(group.name) {
                        object.rejected_comdats.insert(group.name.to_owned());
                    }
                }
            }
        }
    }

    fn direct(&mut self, state: &State<'a>) -> Result<Option<Done<'a>>> {
        let run = &mut *self;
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
        let run = self;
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

    fn choose<'s>(
        &'s mut self,
        known: &mut Known<'a>,
        stubs: &mut HashMap<String, Vec<String>>,
    ) -> Result<Option<usize>>
    where
        'a: 's,
    {
        self.update(known)?;
        let run = &mut *self;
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
        let selected_member = run.next(&known.needed);
        bald_wasm_archive_prefetch::prefetch(bald_wasm_archive_prefetch::Prefetch {
            parallel: run.parallel,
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

    fn load<'s>(
        &'s mut self,
        index: usize,
        objects: &[Object<'a>],
        active: &[bool],
        known: &mut Known<'a>,
    ) -> Result<Option<Object<'a>>>
    where
        'a: 's,
    {
        known.waiting_stubs.note(self.member_definitions[index]);
        self.explain(index, objects, active, &known.names);
        let object = if self.lazy[index].is_native() {
            Some(self.parsed(index, known)?)
        } else {
            self.member_bitcode.admit(index, &mut self.lazy, &mut self.lto, self.opts)?;
            None
        };
        reports::record(self.opts, &mut self.report_order, index, self.selected_for[index]);
        Ok(object)
    }

    fn widen<'s>(&'s mut self, objects: &[Object<'a>], active: &[bool], known: &mut Known<'a>) -> bool
    where
        'a: 's,
    {
        if !self.dtors_checked {
            self.dtors_checked = true;
            if self.opts.command_dtors(known.learned.ctors_used || self.lto.has_symbol("__wasm_call_ctors"))
                && known.names.find("__wasm_call_dtors").is_some()
            {
                self.roots.push("__wasm_call_dtors".into());
            }
            return true;
        }
        !self.opts.wrap.is_empty() && self.wrap_more(objects, active, known)
    }

    fn generate<'s>(&'s mut self, state: &mut State<'a>) -> Result<Generated<Done<'a>>>
    where
        'a: 's,
    {
        if !self.lto.dirty() {
            return Ok(Generated::Nothing);
        }
        self.compile(state)
    }

    fn order(&mut self, state: &State<'a>) -> Result<Option<Option<Order>>> {
        let run = &mut *self;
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
        };
        let order = replay(&sources, active, &run.lto, &run.lto.generated, None);
        if order.unselected.is_empty() {
            return Ok(Some(Some(order)));
        }
        run.unselected.extend(order.unselected.into_iter().rev());
        Ok(None)
    }

    fn finish<'s>(&'s mut self, state: &mut State<'a>, order: Option<Order>) -> Result<Done<'a>>
    where
        'a: 's,
    {
        let replayed = self.arrange(state, order);
        self.drop_unreached(&replayed.unreached);
        let lazy_data = self.lazy_data(state);
        self.met_bitcode.clone_from(&replayed.bitcode_met.0);
        if let Some(defs) = table(state, rules(self.opts, &self.lto), &replayed.first_definitions) {
            return Ok(Some((defs, BTreeMap::new(), Vec::new(), lazy_data)));
        }
        self.define(state, &replayed, lazy_data)
    }
}
