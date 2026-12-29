#![forbid(unsafe_code)]
pub mod order;
mod recompile;
pub mod shared;
pub mod stubs;
use anyhow::{Context, Result};
use bald_wasm_archive::archive::Lazy;
use bald_wasm_inputs::inputs::ArchivePool;
use bald_wasm_lto::lto::Lto;
use bald_wasm_names::names::Names;
use bald_wasm_object::object::{ComdatKind, Object};
use bald_wasm_options::Options;
use bald_wasm_resolution::comdat::select_comdats;
use bald_wasm_select::select::{definitions, origins};
use hashbrown::{HashMap, HashSet};
#[derive(Default)]
pub struct Runtime {
    libcalls: Option<std::vec::IntoIter<usize>>,
    /// Runtime extraction roots, replayed after inputs and before generated code.
    pub selected_roots: Vec<usize>,
    pub needed: HashSet<usize>,
}
pub enum Action {
    SelectMore,
    IndexOnly,
    Generated,
}
pub struct Round<'view, 'ctx, 'a> {
    pub opts: &'ctx Options,
    pub environment: bald_env::WorkerConfig,
    pub diagnostics: &'ctx bald_args_diagnostics::Diagnostics,
    pub storage: &'a bald_input_storage::LinkStorage,
    pub timer: &'view mut bald_timing::Timer,
    pub archive_pool: &'view Option<ArchivePool>,
    pub objects: &'view mut Vec<Object<'a>>,
    pub active: &'view mut Vec<bool>,
    pub lazy: &'view [Lazy<'a>],
    pub lto: &'view mut Lto<'a>,
    pub names: &'view mut Names<'a>,
    pub native: &'view mut bald_archive_extract::IdState,
    pub referenced: &'view mut Vec<usize>,
    pub processed: &'view mut usize,
    pub comdats: &'view mut HashSet<&'a str>,
    pub extraction: &'view bald_archive_providers::IdMemberOrder,
    pub shared_definitions: &'view HashMap<String, usize>,
    pub input_order: &'view HashMap<String, usize>,
    /// See bald_wasm_lto::lto::Resolution::first_met.
    pub first_met: &'view HashMap<String, Option<usize>>,
    /// See bald_wasm_lto::lto::Resolution::met.
    pub met: &'view HashMap<String, bald_wasm_lto::lto::MetVerdict>,
    pub shared_weak: &'view HashSet<String>,
    pub file_parse: &'view [usize],
    pub bitcode_parse: &'view [usize],
    pub roots: &'view [String],
    pub runtime: &'view mut Runtime,
}
pub fn compile(par: &bald_par::Par, round: Round<'_, '_, '_>) -> Result<Action> {
    let Round {
        opts,
        environment,
        diagnostics,
        storage,
        timer,
        archive_pool,
        objects,
        active,
        lazy,
        lto,
        names,
        native,
        referenced,
        processed,
        comdats,
        extraction,
        shared_definitions,
        input_order,
        first_met,
        met,
        shared_weak,
        file_parse,
        bitcode_parse,
        roots,
        runtime,
    } = round;
    runtime.needed.clear();
    if runtime.libcalls.is_none() {
        // Native providers follow ordinary archive extraction after codegen.
        // Without lazy IR, no speculative runtime query can select a member.
        let pending = lazy
            .iter()
            .enumerate()
            .any(|(i, member)| !extraction.is_selected(i) && bald_llvm_lto::is_bitcode(member.bytes));
        let mut candidates: Vec<_> = if pending { lto.runtime_libcalls()? } else { Vec::new() }
            .into_iter()
            .filter_map(|name| {
                let id = names.find(&name)?;
                extraction
                    .first_unselected_provider(&id)
                    .is_some_and(|i| bald_llvm_lto::is_bitcode(lazy[i].bytes))
                    .then_some((name, id))
            })
            .collect();
        // LLD 23 visits its runtime-name set lexically. Sort only names
        // backed by lazy IR, without interning the other compiler libcalls.
        candidates.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        runtime.libcalls = Some(candidates.into_iter().map(|(_, id)| id).collect::<Vec<_>>().into_iter());
    }
    // Visit runtime candidates in LLD order, resolving each extracted member
    // before considering the next name: it can define several libcalls.
    // Native and already defined providers retain ordinary archive rules.
    for id in runtime.libcalls.as_mut().unwrap() {
        if !native.is_defined(id)
            && !lto.has_extraction_definition(id)
            && !shared_definitions.contains_key(names.get(id))
            && extraction.first_unselected_provider(&id).is_some_and(|i| bald_llvm_lto::is_bitcode(lazy[i].bytes))
        {
            runtime.needed.insert(id);
            runtime.selected_roots.push(id);
            return Ok(Action::SelectMore);
        }
    }
    for index in lto.generated.drain(..) {
        active[index] = false;
    }
    // Retirement can make an earlier discarded native COMDAT eligible.
    // Rebuild both COMDAT selection and the extraction cache.
    *processed = 0;
    comdats.clear();
    native.clear();
    referenced.clear();
    for object in objects.iter_mut() {
        object.rejected_comdats.clear();
        // Wrapping is applied after archive/LTO closure. Refresh original IR
        // binding history here when a later round changes the selected inputs.
        object.redirected_imports.clear();
    }
    // Claim native groups when their file begins parsing, before any
    // archive member its references extract. Physical layout order can differ.
    let mut native_groups = HashSet::new();
    for &file in file_parse {
        if file < objects.len() && active[file] {
            objects[file].rejected_comdats = objects[file]
                .comdats
                .iter()
                .filter(|group| !native_groups.insert(group.name))
                .map(|group| group.name.to_owned())
                .collect();
        }
    }
    select_comdats(objects, active, &mut HashSet::new());
    // Recompute after retiring generated objects: the previous merged
    // symbol table can hide a native definition behind an LTO winner.
    let (native_defs, _) =
        definitions(par, objects, active, opts, &mut Vec::new(), lto, archive_pool.as_deref(), &[], &[], (&[], &[]))?;
    let symbol_groups: Vec<HashMap<_, _>> = objects
        .iter()
        .map(|object| {
            object
                .comdats
                .iter()
                .flat_map(|group| {
                    group.entries.iter().map(|&(kind, index)| {
                        (
                            (
                                match kind {
                                    ComdatKind::Data => 1,
                                    ComdatKind::Function => 0,
                                    ComdatKind::Global => 2,
                                    ComdatKind::Tag => 4,
                                    ComdatKind::Custom => 255,
                                },
                                index,
                            ),
                            group.name,
                        )
                    })
                })
                .collect()
        })
        .collect();
    let native = native_defs
        .iter()
        .filter(|(_, (oi, _))| active[*oi])
        .map(|(name, &(oi, si))| {
            let symbol = &objects[oi].symbols[si];
            (
                (*name).to_owned(),
                bald_wasm_lto::lto::NativeDefinition {
                    comdat: symbol_groups[oi].get(&(symbol.kind, symbol.index)).map(|name| (*name).to_owned()),
                    rank: if symbol.weak() {
                        0
                    } else if symbol.common() {
                        1
                    } else {
                        2
                    },
                    order: input_order[&objects[oi].name],
                    object: oi,
                },
            )
        })
        .collect();
    let skipped = lazy
        .iter()
        .enumerate()
        .filter(|(i, m)| !extraction.is_selected(*i) && bald_llvm_lto::is_bitcode(m.bytes))
        .map(|(_, m)| m.name.to_owned())
        .collect::<Vec<_>>();
    // Code generation lowers global destructors to `__cxa_atexit` calls,
    // after LTO would have internalized a bitcode definition of it; wasm-ld
    // 23's runtime libcalls keep it whichever libLTO links.
    let visible = roots
        .iter()
        .chain(&opts.undefined)
        .chain(&opts.export_if_defined)
        .cloned()
        .chain(std::iter::once("__cxa_atexit".to_owned()))
        .chain(
            objects
                .iter()
                .enumerate()
                .filter(|(i, _)| active[*i])
                .flat_map(|(_, o)| o.symbols.iter().filter(|s| !s.local()).map(|s| s.name.to_owned())),
        )
        .collect();
    bald_wasm_replay_variants::imports::defined_before_constraints(objects, active, lto, input_order);
    timer.phase("wasm-lto-prepare");
    let mut parse_rank = vec![usize::MAX; objects.len() + lto.input_count()];
    for (rank, &file) in file_parse.iter().enumerate() {
        parse_rank[file] = rank;
    }
    let native_comdats = objects
        .iter()
        .enumerate()
        .filter(|(oi, _)| active[*oi])
        .flat_map(|(oi, object)| {
            let rank = parse_rank[oi];
            object
                .comdats
                .iter()
                .filter(|group| object.comdat_discarded(group) != Some(true))
                .map(move |group| (group.name.to_owned(), rank))
        })
        .collect();
    // LLVM may retain an earlier extern_weak declaration after merging IR.
    // Linker binding still includes every strong reference seen before LTO.
    let mut strong_references: HashSet<_> = lto
        .input_symbols()
        .flatten()
        .filter(|(_, flags)| flags & 0x700 == 0x400)
        .map(|(name, _)| name.to_vec())
        .collect();
    for object in objects.iter().zip(active.iter()).filter_map(|(o, &a)| a.then_some(o)) {
        strong_references.extend(
            object
                .symbols
                .iter()
                .filter(|s| s.undefined() && !s.weak() && !s.local())
                .map(|s| s.name.as_bytes().to_vec()),
        );
    }
    let generated = lto.compile(
        opts,
        // Reuse this link's bounded archive-pool policy, including its
        // environment override. Direct-only links use the common
        // topology policy; LLVM starts workers only for available tasks.
        // The pool caps an explicit count by input size, which says little
        // about what compiling takes.
        archive_pool
            .as_ref()
            .filter(|_| bald_pool::allows_automatic_route(environment, opts.threads))
            .map_or_else(|| bald_pool::threads(environment, opts.threads), |pool| pool.current_num_threads()),
        bald_wasm_lto::lto::Resolution {
            native: &native,
            native_file: &|native| &objects[native.object].name,
            native_comdats: &native_comdats,
            input_order,
            first_met,
            met,
            shared_weak,
            module_order: bitcode_parse,
            comdat_order: &parse_rank[objects.len()..],
            visible: &visible,
        },
        &skipped,
        diagnostics,
    )?;
    timer.phase("wasm-lto-adapter");
    for (object, active) in objects.iter_mut().zip(active.iter()) {
        if *active {
            object.rejected_comdats.extend(
                object
                    .comdats
                    .iter()
                    .filter(|group| lto.winning_comdats.contains(group.name))
                    .map(|group| group.name.to_owned()),
            );
        }
    }

    // Generated definitions can retire or disappear on later rounds.
    // Rebuild from authoritative native/IR state after the first LTO;
    // never retain speculative roots or pre-codegen references here.

    if opts.lto_adapter.index_only.enabled() {
        save_objects(par, opts, lto, generated.iter().map(Vec::as_slice))?;
        return Ok(Action::IndexOnly);
    }
    for (index, bytes) in generated.into_iter().enumerate() {
        let bytes = storage.retain(bytes);
        lto.generated.push(objects.len());
        let mut object = bald_wasm_reports::reports::parse(opts, format!("<LTO object {index}>"), bytes)?;
        for symbol in &mut object.symbols {
            if symbol.undefined() && symbol.weak() && strong_references.contains(symbol.name.as_bytes()) {
                symbol.flags &= !1;
            }
        }
        object.origins = origins(lto, &object);
        objects.push(object);
        active.push(true);
    }
    for object in stubs::strong_references(lto, objects, active) {
        lto.generated.push(objects.len());
        objects.push(object);
        active.push(true);
    }
    retain_used(&lto.generated, objects);
    recompile::check(opts, lto, objects, active, shared_weak);
    Ok(Action::Generated)
}

/// Marks definitions `NO_STRIP` that another generated object only declares so.
/// `--lto-partitions` leaves a module's list of used symbols in one partition,
/// and the definitions the others hold are ordinary to garbage collection.
fn retain_used(generated: &[usize], objects: &mut [Object<'_>]) {
    if generated.len() < 2 {
        return;
    }
    let used: hashbrown::HashSet<&str> = (generated.iter().flat_map(|&object| &objects[object].symbols))
        .filter(|s| s.undefined() && s.flags & 0x80 != 0 && s.kind != 3)
        .map(|s| s.name)
        .collect();
    if used.is_empty() {
        return;
    }
    for &object in generated {
        for symbol in &mut objects[object].symbols {
            if !symbol.undefined() && !symbol.local() && symbol.kind != 3 && used.contains(symbol.name) {
                symbol.flags |= 0x80;
            }
        }
    }
}

/// Writes `--lto-obj-path`'s files once no input will be compiled again.
pub fn save_generated(par: &bald_par::Par, opts: &Options, lto: &Lto<'_>, objects: &[Object<'_>]) -> Result<()> {
    save_objects(par, opts, lto, lto.generated.iter().map(|&object| objects[object].file))
}

fn save_objects<'b>(
    par: &bald_par::Par,
    opts: &Options,
    lto: &Lto<'_>,
    generated: impl Iterator<Item = &'b [u8]>,
) -> Result<()> {
    let Some(path) = &opts.lto_object else { return Ok(()) };
    for (task, bytes) in lto.tasks.iter().zip(generated) {
        let path = task.wasm_path(path);
        opts.write_report(par, &path, bytes).with_context(|| format!("writing LTO object {}", path.display()))?;
    }
    Ok(())
}

/// Selected lazy members are indexed by archive ordinal, never by display name.
pub struct SelectedBitcode {
    positions: Vec<Option<usize>>,
    /// How often each member was returned.
    returns: Vec<u8>,
}
/// A member returned this often is one that selection and the replay of
/// wasm-ld's order never agree on, and stays selected.
const MOST_RETURNS: u8 = 8;

impl SelectedBitcode {
    pub fn new(members: usize) -> Self {
        Self { positions: vec![None; members], returns: vec![0; members] }
    }
    pub fn positions(&self) -> &[Option<usize>] {
        &self.positions
    }

    pub fn admit<'a>(&mut self, index: usize, lazy: &mut [Lazy<'a>], lto: &mut Lto<'a>, opts: &Options) -> Result<()> {
        let member = &mut lazy[index];
        let metadata = member.select_bitcode()?;
        let input = lto.input_count();
        lto.add_lazy_metadata(member.name, member.bytes, metadata, opts)?;
        self.positions[index] = Some(input);
        Ok(())
    }

    pub fn return_unreached<'a>(
        &mut self,
        unreached: &[usize],
        lazy: &mut [Lazy<'a>],
        lto: &mut Lto<'a>,
        mut deselect: impl FnMut(usize),
    ) -> Result<bool> {
        let mut returned = (unreached.iter())
            .filter(|&&member| self.returns[member] < MOST_RETURNS)
            .filter_map(|&member| Some((self.positions[member]?, member)))
            .collect::<Vec<_>>();
        // Removing later inputs first keeps every pending position valid.
        returned.sort_unstable_by(|a, b| b.cmp(a));
        returned.dedup();
        for &(input, member) in &returned {
            let item = &mut lazy[member];
            *item = Lazy::bitcode(item.name, item.bytes, lto.remove(input))?;
            self.returns[member] += 1;
            self.positions[member] = None;
            for later in self.positions.iter_mut().flatten() {
                *later -= usize::from(*later > input);
            }
            deselect(member);
        }
        Ok(!returned.is_empty())
    }
}
