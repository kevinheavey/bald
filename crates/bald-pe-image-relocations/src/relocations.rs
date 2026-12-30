use anyhow::{Context, Result, bail};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Reloc, Symbol, SymbolId};
use bald_error::implementation::integer_context as int_context;
use bald_parallel_write::SharedMut;
use bald_pe_fast_reloc::fields::{Steps, apply_fields};
use bald_pe_fast_reloc::{Fast, apply_fast, loaded_amd64};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_incr_refs::RelocationOptions;
use bald_pe_placements::Placements;
use bald_pe_reloc_field::RelocInput;
use bald_pe_relocation_routing::{discarded, maybe_write_range_thunk, target_section};
use bald_pe_resolve_target::{
    DiscardedLocal, RelocTargetContext, absent_symbol, dropped_by_partial_link, ignored_local, resolve_target,
    script_discards,
};
use bald_pe_write_plan::{Placement, RelocTarget};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::{InputSectionRef, RelocationSite};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
#[derive(Default)]
pub struct Applied {
    pub base_relocations: Vec<(u64, u16)>,
    /// SECTION fields using the provisional absolute-symbol sentinel.
    pub absolute_sections: Vec<usize>,
    deferred: Vec<InputSectionRef>,
}
/// What a relocation's symbol and type decide, whatever its site.
#[derive(Clone, Copy)]
enum Step {
    /// Left as the input wrote it.
    Skip,
    /// A discarded target: the field is cleared (`unloaded`: not loaded data).
    Discarded {
        unloaded: bool,
    },
    Apply(Plan),
}
#[derive(Clone, Copy)]
struct Plan {
    target: bald_pe_write_plan::RelocTarget,
    gnu_unresolved: bool,
    gnu_section_relative: bool,
    target_section_offset: Option<u64>,
    target_section_number: Option<u16>,
    /// A GNU base relocation for an unresolved section-relative field.
    unresolved_base: Option<u16>,
    /// A SECTION field naming the provisional absolute-symbol sentinel.
    absolute_section: bool,
    debug_target: bool,
    defers: bool,
    code: bool,
    /// What the shared writer would add to the field, for the two forms
    /// DWARF is made of, when nothing else applies.
    fast: Fast,
}
struct SectionJob {
    input: InputSectionRef,
    file: std::ops::Range<usize>,
    rva: u64,
}

/// Shared by all jobs in one pass. The deferred pass borrows the updated
/// placements, symbols and section numbers after the debug tail moves.
struct RelocationInputs<'a> {
    objects: &'a [CoffObject<'a>],
    opts: RelocationOptions<'a>,
    pseudo_relocs: &'a bald_pe_pseudo_reloc::Table<'a>,
    prepared: &'a Prepared<'a>,
    symbols: &'a Symbols<'a>,
    imports: &'a ImportAddresses,
    /// What `script_discards` names, listed once a name does not resolve.
    discarded_names: bald_par::Once<FxHashSet<&'a [u8]>>,
}
#[expect(clippy::too_many_arguments, reason = "runtime-owned fields retain their reserved pseudo-relocation proof")]
pub fn apply(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    opts: RelocationOptions<'_>,
    pseudo_relocs: &bald_pe_pseudo_reloc::Table<'_>,
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    imports: &ImportAddresses,
) -> Result<Applied> {
    // Split small images by section so even one object can use several workers.
    // With one worker, copy each section as we discover it and skip the job buffer.
    let jobs = if file.len() < 8 * 1024 * 1024 && rayon::current_num_threads() > 1 {
        let mut jobs = Vec::new();
        for (object_index, object) in objects.iter().enumerate() {
            object_jobs(object_index, object, prepared, file.len(), |job| {
                jobs.push(job);
                Ok(())
            })?;
        }
        Some(jobs)
    } else {
        None
    };
    let stage_debug = bald_pe_image_section_layout::debug_tail(par, prepared, objects).is_some();
    let output = SharedMut::new(file);
    let inputs = RelocationInputs {
        objects,
        opts,
        pseudo_relocs,
        prepared,
        symbols,
        imports,
        discarded_names: Default::default(),
    };
    // Free the results before the job buffer. Reversing that order raised
    // peak memory by 1 MiB on a 160-object PDB link with the magazine allocator.
    let results = if let Some(jobs) = &jobs {
        // Accumulate relocations in section order within each parallel batch.
        // This avoids a separate set of result vectors for every short copy.
        par.iter(jobs)
            .try_fold(Work::new, |mut work, job| {
                apply_section(output, &inputs, job, &mut work, stage_debug)?;
                Ok(work)
            })
            .map(|work: Result<Work<'_, '_>>| work.map(Work::finish))
            .collect()
    } else {
        par.iter(objects)
            .enumerate()
            .map(|(object_index, object)| {
                let mut work = Work::new();
                object_jobs(object_index, object, prepared, output.len(), |job| {
                    apply_section(output, &inputs, &job, &mut work, stage_debug)
                })?;
                Ok(work.finish())
            })
            .collect()
    };
    concat(par, results)
}
fn concat(par: &bald_par::Par, results: Vec<Result<Applied>>) -> Result<Applied> {
    let mut applied = Applied::default();
    let mut base_relocations = Vec::with_capacity(results.len());
    for result in results {
        let result = result?;
        base_relocations.push(result.base_relocations);
        applied.absolute_sections.extend(result.absolute_sections);
        applied.deferred.extend(result.deferred);
    }
    applied.base_relocations = bald_parallel_write::par_flatten(par, base_relocations);
    Ok(applied)
}
/// Run `each` on every retained, file-backed section relocation job in one object.
fn object_jobs(
    object_index: usize,
    object: &CoffObject<'_>,
    prepared: &Prepared<'_>,
    file_len: usize,
    mut each: impl FnMut(SectionJob) -> Result<()>,
) -> Result<()> {
    let placements = prepared
        .placements
        .get(object_index)
        .with_context(|| format!("{}: PE placement state is missing object {object_index}", object.name))?;
    anyhow::ensure!(placements.len() == object.sections.len(), "{}: PE placement state is out of step", object.name);
    for (section_index, &placement) in placements.kept() {
        if let Some(job) = section_job(object_index, section_index, object, placement, prepared, file_len)? {
            if let Some(path) = std::env::var_os("BALD_DUMP") {
                use std::io::Write as _;
                let line = format!("W\t{object_index}\t{section_index}\t{}\n", job.rva);
                std::fs::OpenOptions::new().append(true).open(path).unwrap().write_all(line.as_bytes()).unwrap();
            }
            each(job)?;
        }
    }
    Ok(())
}
/// Everything up to the field write depends only on the relocation's
/// symbol and type, not its site, so each section decides each pair once.
/// DWARF names a few section symbols tens of thousands of times, and code
/// reuses a pair about three times (a ripgrep MinGW link: 620,000 DWARF
/// relocations in 8,800 pairs, 172,000 others in 55,000).
struct Decide<'s, 'a> {
    inputs: &'s RelocationInputs<'a>,
    object: &'s CoffObject<'a>,
    section: usize,
    machine: u16,
    dwarf: bool,
    stage_debug: bool,
    discarded_local: DiscardedLocal,
    placements: &'s Placements,
    context: &'s RelocTargetContext<'s, 'a>,
}
impl Decide<'_, '_> {
    #[inline]
    fn step(&self, reloc: Reloc) -> Result<Step> {
        let object = self.object;
        let symbol = object.symbols.get(reloc.symbol.index()).with_context(|| {
            format!(
                "{}: relocation names symbol {} but the table has {}",
                object.name,
                reloc.symbol.get(),
                object.symbols.len()
            )
        })?;
        let target = match resolve_target(object, &symbol, reloc.symbol, self.context, self.discarded_local) {
            Ok(target) => target,
            Err(error) => return self.without_target(&symbol).ok_or(error),
        };
        if self.discarded_local == DiscardedLocal::Ignore
            && target.absolute()
            && target.rva == 0
            && ignored_local(&symbol, self.placements)
        {
            return Ok(Step::Discarded { unloaded: self.dwarf || self.eh_frame() });
        }
        self.plan(target, reloc.rtype).map(Step::Apply)
    }
    fn eh_frame(&self) -> bool {
        self.object.section_name_at(self.section) == b".eh_frame"
    }
    /// What becomes of a field whose symbol has no address, if that is not an error.
    #[cold]
    fn without_target(&self, symbol: &Symbol) -> Option<Step> {
        let (placements, dwarf) = (self.placements, self.dwarf);
        let RelocationOptions { mingw, gnu, .. } = self.inputs.opts;
        let dropped = || {
            symbol.section_number > 0
                && placements.get(symbol.section_number as usize - 1).is_some_and(Placement::dropped)
        };
        if mingw && absent_symbol(self.object, symbol, placements) {
            return Some(Step::Skip);
        }
        // A GC-collected target has no address. GNU clears debug
        // relocation fields including their in-place addends, just as
        // for a discarded COMDAT, rather than leaving stale addresses.
        // lld-link's `.eh_frame` keeps nothing alive, as DWARF does.
        if (dwarf || !gnu && self.eh_frame()) && dropped() {
            return Some(Step::Discarded { unloaded: true });
        }
        // GCC retains ordinary jump tables and unwind sections belonging
        // to losing COMDAT copies. Their dead edges keep their input
        // fields, as with lld-link's MinGW mode and GNU ld.
        if mingw
            && dropped()
            && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL
            && symbol.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL
        {
            return Some(Step::Skip);
        }
        // `ld -r` leaves a section symbol without a section for each COMDAT
        // copy it drops, which GNU ld binds to zero.
        if mingw && dropped_by_partial_link(symbol) {
            return Some(if dwarf || self.eh_frame() { Step::Discarded { unloaded: true } } else { Step::Skip });
        }
        // Debug information about code COMDAT selection or GC dropped
        // names address zero, as in GNU ld.
        if dwarf && symbol.section_number > 0 {
            return Some(Step::Skip);
        }
        if !mingw && ignored_local(symbol, placements) && self.eh_frame() {
            return Some(Step::Discarded { unloaded: true });
        }
        // A definition a script discards, in any object: GNU ld clears the
        // field, as for a reference through a section's own symbol.
        let RelocationInputs { objects, prepared, ref discarded_names, .. } = *self.inputs;
        let discards = || discarded_names.get_or_init(|| script_discards(objects, &prepared.placements));
        (gnu && discards().contains(self.object.symbol_name(symbol)))
            .then(|| Step::Discarded { unloaded: dwarf || self.eh_frame() })
    }
    /// GNU ld's section offset of a target without a section.
    #[cold]
    fn gnu_offset(&self, rva: u64, unresolved: bool) -> u64 {
        let RelocationInputs { ref opts, prepared, .. } = *self.inputs;
        let base = if self.dwarf { 0 } else { opts.image_base };
        let first = self.placements.get(0).and_then(|p| prepared.outsecs.get(p.out.index()));
        bald_pe_gnu_reach::section_value(rva, base, unresolved, self.machine, first)
    }
    #[inline]
    fn plan(&self, mut target: RelocTarget, rtype: u16) -> Result<Plan> {
        let RelocationInputs { ref opts, prepared, .. } = *self.inputs;
        let (machine, dwarf) = (self.machine, self.dwarf);
        if opts.gnu && machine != bald_coff_types::IMAGE_FILE_MACHINE_ARM64 {
            target = bald_pe_gnu_reach::section_target(target, rtype, opts.image_base);
        }
        let gnu_unresolved = opts.gnu && target.absolute() && {
            let out = self.placements[self.section].out;
            bald_pe_gnu_reach::bind_unresolved(&mut target, (prepared.outsecs[out.index()].rva, out))
        };
        let output_section = target.out().map(|out| &prepared.outsecs[out.index()]);
        let targets_dwarf =
            || output_section.is_some_and(|section| bald_coff_types::section_family::is_dwarf(&section.name));
        let defers = self.stage_debug && targets_dwarf();
        let code = output_section.is_some_and(|section| section.chars & bald_coff_types::IMAGE_SCN_CNT_CODE != 0);
        let gnu_section_relative = opts.gnu
            && (target.absolute() || gnu_unresolved)
            && machine != bald_coff_types::IMAGE_FILE_MACHINE_ARM64
            && matches!(rtype, 10 | 11);
        let mut unresolved_base = None;
        let (target_section_offset, target_section_number) = if gnu_section_relative {
            if gnu_unresolved && !dwarf {
                unresolved_base = Some(if rtype == 10 { 2 } else { 3 });
            }
            (Some(self.gnu_offset(target.rva, gnu_unresolved)), Some(0))
        } else {
            target_section(target, prepared, machine, rtype)?
        };
        let absolute_section = target.out().is_none()
            && target_section_offset.is_none()
            && matches!((machine, rtype), (0x8664 | 0x14c, 10) | (0xaa64, 13));
        // DWARF-to-DWARF references are section offsets even for absolute COFF relocs.
        // lld-link's debug RVAs cancel image_base because debug sections are not loaded.
        // (ADDR64 and ADDR32 on x64 and ARM64; DIR32 on i386.)
        let debug_target =
            dwarf && matches!((machine, rtype), (0x8664, 1 | 2) | (0xaa64, 1 | 14) | (0x14c, 6)) && targets_dwarf();
        let routed_absolute = target.absolute() && !gnu_section_relative;
        let fast = if gnu_unresolved || machine != bald_coff_types::IMAGE_FILE_MACHINE_AMD64 {
            Fast::No
        } else if dwarf {
            unloaded_amd64(rtype, target.rva, opts.image_base, target_section_offset, debug_target, routed_absolute)
        } else if target.absolute() {
            Fast::No
        } else {
            loaded_amd64(rtype, target.rva, opts.image_base)
        };
        Ok(Plan {
            fast,
            target,
            gnu_unresolved,
            gnu_section_relative,
            target_section_offset,
            target_section_number,
            unresolved_base,
            absolute_section,
            debug_target,
            defers,
            code,
        })
    }
}
/// The short form of a field in debug information. `debug`: the target is
/// there too. `absolute`: it is a number.
#[inline]
fn unloaded_amd64(rtype: u16, rva: u64, base: u64, offset: Option<u64>, debug: bool, absolute: bool) -> Fast {
    match rtype {
        bald_coff_types::IMAGE_REL_AMD64_SECREL if !absolute => {
            offset.and_then(|offset| u32::try_from(offset).ok()).map_or(Fast::No, Fast::Add32)
        }
        bald_coff_types::IMAGE_REL_AMD64_ADDR64 if debug => Fast::Add64(offset.unwrap_or(0)),
        bald_coff_types::IMAGE_REL_AMD64_ADDR64 if !absolute => Fast::Add64(rva.wrapping_add(base)),
        _ => Fast::No,
    }
}
fn apply_section<'s, 'a>(
    output: SharedMut<'s, u8>,
    inputs: &'s RelocationInputs<'a>,
    job: &SectionJob,
    work: &mut Work<'s, 'a>,
    stage_debug: bool,
) -> Result<()> {
    let Work { applied, state } = work;
    let RelocationInputs { objects, ref opts, prepared, symbols, imports, .. } = *inputs;
    let oi = job.input.object().index();
    let si = job.input.section().index();
    let object = &objects[oi];
    let machine = bald_coff_types::relocation_machine(opts.machine, object.header.machine, &object.sections[si]);
    // DWARF that /MERGE put in a loaded section is ordinary data there, with
    // base relocations: lld-link leaves only discardable sections unrelocated.
    let out = &prepared.outsecs[prepared.placements[oi][si].out.index()];
    let dwarf = object.is_kept_dwarf(si)
        && (out.chars & bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE != 0
            || bald_coff_types::section_family::is_dwarf(&out.name));
    if stage_debug && dwarf {
        applied.deferred.push(job.input);
        return Ok(());
    }
    let source = object.section_data(&object.sections[si]);
    // SAFETY: section_job derives the destination length from this immutable
    // source and checks image bounds. Both dispatch paths assign each retained
    // section to one worker; finalized placements and thunk slots are disjoint.
    let file = unsafe { output.range(job.file.clone()) };
    bald_output_bytes::copy_bytes(file, source);
    if let Some(crcs) = opts.data_crcs {
        crcs.record(objects, job.input);
    }
    let relocs = object.relocs(si);
    if relocs.len() == 0 {
        return Ok(());
    }
    if !stage_debug
        && opts.interiors.is_none()
        && symbols.local_rvas.object(oi, object, &prepared.placements[oi]).is_some_and(|local| {
            bald_pe_resolve_target::import_rva::local(object, si, machine, local)
                .is_some_and(|(field, target)| bald_pe_fast_reloc::write_local_rva(file, field, target))
        })
    {
        return Ok(());
    }
    // Debug information is not loaded: its addresses need no base relocation.
    let mut unloaded = Vec::new();
    let discarded_local = if opts.mingw || dwarf { DiscardedLocal::Ignore } else { DiscardedLocal::Forbid };
    let base_relocations = if dwarf { &mut unloaded } else { &mut applied.base_relocations };
    let placements = &prepared.placements[oi];
    let local_rvas = symbols
        .local_rvas
        .object(oi, object, placements)
        .with_context(|| format!("{}: PE symbol state is missing object {}", object.name, oi))?;
    let context = RelocTargetContext { objects, local_rvas, placements, ..symbols.name_context(prepared, imports) };
    let roles = &prepared.comdats[oi];
    let decide = Decide {
        inputs,
        object,
        section: si,
        machine,
        dwarf,
        stage_debug,
        discarded_local,
        placements,
        context: &context,
    };
    let generation = state.slots.0.start(object.symbols.len());
    if !state.memo.is_empty() {
        state.memo.clear();
    }
    state.proof = opts.proof(object, job.input, roles);
    state.deferred = false;
    let fields = Fields { output, inputs, job, object, machine, local_rvas, decide: &decide, generation };
    section_fields(&fields, state, file, relocs, job.rva, base_relocations)?;
    if state.deferred {
        applied.deferred.push(job.input);
    }
    Ok(())
}

/// What a worker keeps from one section to the next.
struct Work<'s, 'a> {
    applied: Applied,
    state: State<'s, 'a>,
}

impl Work<'_, '_> {
    fn new() -> Self {
        Self {
            applied: Applied::default(),
            state: State {
                slots: Slots::borrow(),
                memo: rustc_hash::FxHashMap::default(),
                proof: None,
                absolute_sections: Vec::new(),
                deferred: false,
            },
        }
    }
    fn finish(self) -> Applied {
        Applied { absolute_sections: self.state.absolute_sections, ..self.applied }
    }
}

/// Write all fields of a section.
#[inline(always)]
fn section_fields<'w, 'a>(
    fields: &Fields<'_, 'a>,
    state: &mut State<'w, 'a>,
    file: &mut [u8],
    relocs: impl Iterator<Item = Reloc>,
    rva: u64,
    base_relocations: &mut Vec<(u64, u16)>,
) -> Result<()> {
    apply_fields(fields, state, file, relocs, rva, base_relocations)
}

/// The fields of one section. `apply_fields` is the only caller of its
/// methods: out of line they cost up to 2% of a large link.
///
/// What is lent to a function that isn't inlined lives behind a reference,
/// since it would keep all of this in memory.
struct Fields<'s, 'a> {
    output: SharedMut<'s, u8>,
    inputs: &'s RelocationInputs<'a>,
    job: &'s SectionJob,
    object: &'s CoffObject<'a>,
    machine: u16,
    local_rvas: bald_pe_local_rvas::Locals<'s>,
    decide: &'s Decide<'s, 'a>,
    generation: u32,
}

/// What changes from one field to the next.
struct State<'s, 'a> {
    slots: SlotsGuard,
    /// Pairs beyond a symbol's two slots, by index into the slots' steps.
    memo: rustc_hash::FxHashMap<(u32, u16), u32>,
    proof: Option<bald_pe_incr_refs::SectionProof<'a, 's>>,
    absolute_sections: Vec<usize>,
    /// Whether a field waits for the debug tail.
    deferred: bool,
}

/// The step of a pair that an earlier relocation of the section had.
#[inline(always)]
fn known(pairs: &[Pairs], memo: &rustc_hash::FxHashMap<(u32, u16), u32>, generation: u32, reloc: Reloc) -> Option<u32> {
    match pairs.get(reloc.symbol.index()).and_then(|pairs| pairs.find(generation, reloc.rtype)) {
        Some(at) => Some(at),
        None => memo.get(&(reloc.symbol.get(), reloc.rtype)).copied(),
    }
}

/// Keep the step of a new pair. `only`: no proof has to see each relocation.
#[inline(always)]
fn keep(
    slots: &mut Slots,
    memo: &mut rustc_hash::FxHashMap<(u32, u16), u32>,
    generation: u32,
    reloc: Reloc,
    step: Step,
    only: bool,
) -> Result<u32> {
    let at = u32::try_from(slots.steps.len()).context("too many PE relocation pairs")?;
    let fits = match slots.pairs.get_mut(reloc.symbol.index()) {
        Some(pairs) => pairs.insert(generation, reloc.rtype, at),
        None => false,
    };
    if !fits {
        memo.insert((reloc.symbol.get(), reloc.rtype), at);
    }
    slots.steps.push(step);
    // Anything else a plan asks rules out the field-only path.
    slots.fasts.push(match step {
        Step::Apply(plan) if only && !plan.defers && plan.unresolved_base.is_none() => plan.fast,
        Step::Skip | Step::Discarded { .. } | Step::Apply(_) => Fast::No,
    });
    Ok(at)
}

/// Show the proof of an incremental link a relocation.
#[inline(always)]
fn record(
    proof: &mut Option<bald_pe_incr_refs::SectionProof<'_, '_>>,
    local_rvas: bald_pe_local_rvas::Locals<'_>,
    reloc: Reloc,
    plan: &Plan,
) {
    if let Some(proof) = proof {
        let from = local_rvas.get(reloc.symbol.index()).unwrap_or(bald_pe_write_plan::NO_RVA);
        proof.record(reloc, from, plan.target.rva, plan.code);
    }
}

/// A relocation of a section and the address of its field.
#[derive(Clone, Copy)]
struct FieldSite {
    section: InputSectionRef,
    /// The number of the relocation in the section.
    index: usize,
    reloc: Reloc,
    rva: u64,
}

/// What a field is computed for, as an address or a number. An ARM64 branch
/// that is too far goes to a thunk.
#[inline(always)]
fn aim(output: SharedMut<'_, u8>, prepared: &Prepared<'_>, site: FieldSite, plan: &Plan) -> Result<(u64, bool)> {
    let location = RelocationSite::from_indices_unchecked(
        site.section.object().index(),
        site.section.section().index(),
        site.index,
    );
    let (rva, absolute) = maybe_write_range_thunk(output, prepared, location, site.reloc.rtype, site.rva, plan.target)?;
    if plan.debug_target {
        return Ok((plan.target_section_offset.unwrap_or(0), true));
    }
    Ok((rva, absolute && !plan.gnu_section_relative))
}

/// Whether GNU ld refuses a field out of reach before it writes it, and the
/// writer doesn't.
#[inline(always)]
fn checked_first(machine: u16, rtype: u16, absolute: bool, plan: &Plan) -> bool {
    !plan.gnu_unresolved
        && !plan.debug_target
        && bald_pe_gnu_reach::checked(machine, rtype, absolute)
        && !writer_checks(rtype)
}

/// Whether the shared writer checks the range of a field as GNU ld does.
#[inline(always)]
fn writer_checks(rtype: u16) -> bool {
    matches!(rtype, bald_coff_types::IMAGE_REL_AMD64_ADDR32 | bald_coff_types::IMAGE_REL_AMD64_ADDR32NB)
}

/// Refuse a field out of GNU ld's reach.
#[inline]
fn reach(
    inputs: &RelocationInputs<'_>,
    file: &[u8],
    site: FieldSite,
    machine: u16,
    (target_rva, target_absolute): (u64, bool),
) -> Result<()> {
    let object = &inputs.objects[site.section.object().index()];
    bald_pe_gnu_reach::check(
        file,
        object,
        site.section.section().index(),
        site.reloc,
        &object.symbols.at(site.reloc.symbol.index()),
        (machine, inputs.opts.image_base),
        site.rva,
        target_rva,
        target_absolute,
        || null_name(inputs, object, site.reloc.symbol),
    )
}

/// Whether nothing in the link defines a weak symbol's name. GNU ld decides
/// that for the whole link, also where a file's own fallback has a definition.
#[cold]
fn null_name(inputs: &RelocationInputs<'_>, object: &CoffObject<'_>, symbol: SymbolId) -> bool {
    inputs.symbols.null_weak.contains(object.symbol_name(&object.symbols.at(symbol.index())))
}

/// Whether the relocation is in code and its symbol falls back to zero.
#[cold]
fn falls_to_zero(inputs: &RelocationInputs<'_>, object: &CoffObject<'_>, section: usize, symbol: SymbolId) -> bool {
    object.sections[section].characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE != 0
        && (object.weak_fallback_index(symbol).and_then(|index| object.symbols.get(index.index())).is_some_and(
            |fallback| fallback.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE && fallback.value == 0,
        ) || null_name(inputs, object, symbol))
}

/// What to do with a field that the writer refused with `error`.
#[cold]
fn refused(
    inputs: &RelocationInputs<'_>,
    file: &mut [u8],
    input: RelocInput,
    site: FieldSite,
    target: RelocTarget,
    base_relocations: &mut Vec<(u64, u16)>,
    error: anyhow::Error,
) -> Result<()> {
    let RelocationInputs { objects, ref opts, pseudo_relocs, prepared, .. } = *inputs;
    let (oi, si) = (site.section.object().index(), site.section.section().index());
    if bald_pe_write_reloc::apply_unresolved(file, input, target)? {
        return Ok(());
    }
    // MinGW's runtime owns these exact fields and adjusts their low
    // word after loading. Keep this exception off the successful path
    // and preserve GNU ld's checked-overflow policy.
    if !opts.gnu && pseudo_relocs.apply_narrow_address(file, input, (oi, si, site.index), base_relocations)? {
        return Ok(());
    }
    // The shared writer checks addresses and RVAs. Preserve GNU's detailed
    // diagnostic on failure without checking every valid field twice.
    if opts.gnu && writer_checks(input.rtype) {
        reach(inputs, file, site, input.machine, (input.target_rva, input.target_absolute))?;
    }
    Err(error.context(place(objects, prepared, site)))
}

/// Where a relocation is, for a message.
#[cold]
fn place(objects: &[CoffObject<'_>], prepared: &Prepared<'_>, site: FieldSite) -> String {
    let oi = site.section.object().index();
    let object = &objects[oi];
    let symbol = &object.symbols.at(site.reloc.symbol.index());
    let at = bald_pe_locations::Site { section: site.section.section().index(), offset: site.reloc.virtual_address };
    bald_pe_locations::Locations::new(objects, prepared.spelling).relocation(oi, at, object.symbol_name(symbol))
}

/// Write a field as `plan` says, and record its base relocation.
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "a structure of them would live in memory")]
fn write(
    output: SharedMut<'_, u8>,
    inputs: &RelocationInputs<'_>,
    object: &CoffObject<'_>,
    machine: u16,
    file: &mut [u8],
    site: FieldSite,
    plan: &Plan,
    base_relocations: &mut Vec<(u64, u16)>,
) -> Result<()> {
    let RelocationInputs { ref opts, prepared, .. } = *inputs;
    let field = site.reloc.virtual_address as usize;
    let rtype = site.reloc.rtype;
    if let Some(kind) = plan.unresolved_base {
        base_relocations.push((site.rva, kind));
    }
    if apply_fast(plan.fast, file, field, site.rva, base_relocations) {
        return Ok(());
    }
    let (target_rva, target_absolute) = aim(output, prepared, site, plan)?;
    if opts.gnu && checked_first(machine, rtype, target_absolute, plan) {
        if !target_absolute
            && machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64
            && bald_pe_gnu_reach::apply_relative(file, site.reloc, (target_rva, site.rva))
        {
            return Ok(());
        }
        reach(inputs, file, site, machine, (target_rva, target_absolute))?;
    }
    // Applied directly: a retained memo per field made cached links
    // many times slower.
    let input = RelocInput {
        target_absolute,
        machine,
        field,
        rtype,
        target_rva,
        target_section_offset: plan.target_section_offset,
        target_section_number: plan.target_section_number,
        site_rva: site.rva,
        image_base: opts.image_base,
    };
    if opts.gnu
        && (0x0f..=0x14).contains(&rtype)
        && bald_pe_write_reloc::gnu_extensions::apply(file, &input, base_relocations, opts.fixed)?
    {
        return Ok(());
    }
    let done = bald_pe_write_reloc::apply_reloc_with_weak(file, &input, base_relocations, || {
        falls_to_zero(inputs, object, site.section.section().index(), site.reloc.symbol)
    });
    match done {
        Ok(()) => Ok(()),
        Err(error) => refused(inputs, file, input, site, plan.target, base_relocations, error),
    }
}

impl<'w, 'a> Steps<State<'w, 'a>, anyhow::Error> for Fields<'_, 'a> {
    #[inline(always)]
    fn find(&self, state: &mut State<'w, 'a>, reloc: Reloc) -> Result<usize> {
        Ok(match known(&state.slots.0.pairs, &state.memo, self.generation, reloc) {
            Some(at) => at,
            None => {
                let step = self.decide.step(reloc)?;
                keep(&mut state.slots.0, &mut state.memo, self.generation, reloc, step, state.proof.is_none())?
            }
        } as usize)
    }

    #[inline(always)]
    fn short(&self, state: &State<'w, 'a>, at: usize) -> Fast {
        state.slots.0.fasts[at]
    }

    #[inline(always)]
    fn apply(
        &self,
        state: &mut State<'w, 'a>,
        file: &mut [u8],
        reloc_index: usize,
        reloc: Reloc,
        site_rva: u64,
        at: usize,
        base_relocations: &mut Vec<(u64, u16)>,
    ) -> Result<()> {
        let plan = match state.slots.0.steps[at] {
            Step::Skip => return Ok(()),
            Step::Discarded { unloaded } => {
                let gnu = self.inputs.opts.gnu.then(|| self.object.section_name_at(self.job.input.section().index()));
                return discarded::field(file, reloc, self.machine, gnu, unloaded, site_rva, base_relocations);
            }
            Step::Apply(plan) => plan,
        };
        if plan.defers {
            state.deferred = true;
        }
        record(&mut state.proof, self.local_rvas, reloc, &plan);
        if plan.absolute_section {
            state.absolute_sections.push(self.job.file.start + reloc.virtual_address as usize);
        }
        let site = FieldSite { section: self.job.input, index: reloc_index, reloc, rva: site_rva };
        write(self.output, self.inputs, self.object, self.machine, file, site, &plan, base_relocations)
    }

    #[cold]
    fn overflow() -> anyhow::Error {
        anyhow::anyhow!("PE relocation site RVA overflows u64")
    }
}

#[inline]
fn section_job(
    object_index: usize,
    section_index: usize,
    object: &CoffObject<'_>,
    placement: Placement,
    prepared: &Prepared<'_>,
    file_len: usize,
) -> Result<Option<SectionJob>> {
    if placement.dropped() || placement.folded || object.section_data(&object.sections[section_index]).is_empty() {
        return Ok(None);
    }
    let output_section = prepared.outsecs.get(placement.out.index()).with_context(|| {
        format!("{}: PE placement references missing output section {}", object.name, placement.out.index())
    })?;
    if !output_section.has_raw {
        return Ok(None);
    }
    let file_start =
        output_section.file_off.checked_add(placement.off).context("PE input-section file offset overflows u64")?;
    let file_start =
        usize::try_from(file_start).map_err(|e| int_context(e, "PE input-section file offset exceeds usize"))?;
    let file_end = file_start
        .checked_add(object.section_data(&object.sections[section_index]).len())
        .context("PE input-section file range overflows usize")?;
    if file_end > file_len {
        bail!(
            "{}: PE input section {section_index} range {file_start:#x}..{file_end:#x} exceeds the {:#x}-byte image",
            object.name,
            file_len
        );
    }
    let rva = output_section.rva.checked_add(placement.off).context("PE input-section RVA overflows u64")?;
    // The output range and original section must describe the same bytes.
    // Reject narrowing even for a caller bypassing validate_options.
    if (object_index | section_index) > u32::MAX as usize {
        bail!("PE relocation job input index exceeds u32");
    }
    let input = InputSectionRef::from_indices_unchecked(object_index, section_index);
    Ok(Some(SectionJob { input, file: file_start..file_end, rva }))
}
/// Write deferred DWARF once, and refresh the rare loaded section referencing it.
#[expect(clippy::too_many_arguments, reason = "same explicit contexts as the first pass")]
pub fn finish_deferred(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    opts: RelocationOptions<'_>,
    pseudo_relocs: &bald_pe_pseudo_reloc::Table<'_>,
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    imports: &ImportAddresses,
    applied: &mut Applied,
) -> Result<()> {
    let deferred = std::mem::take(&mut applied.deferred);
    if deferred.is_empty() {
        return Ok(());
    }
    let output = SharedMut::new(file);
    let inputs = RelocationInputs {
        objects,
        opts,
        pseudo_relocs,
        prepared,
        symbols,
        imports,
        discarded_names: Default::default(),
    };
    let results: Vec<Result<Option<std::ops::Range<usize>>>> = par
        .iter(&deferred)
        .map(|&input| {
            let (oi, si) = (input.object().index(), input.section().index());
            let mut work = Work::new();
            let job = section_job(oi, si, &objects[oi], prepared.placements[oi][si], prepared, output.len())?;
            if let Some(job) = &job {
                apply_section(output, &inputs, job, &mut work, false)?;
            }
            Ok(job.map(|job| job.file))
        })
        .collect();
    // The section order now counts the base-relocation section, so this
    // pass wrote final SECTION sentinels: they take no further `.reloc`
    // adjustment. A loaded section written again here drops the sites its
    // first pass recorded, which would otherwise be adjusted too.
    let mut rewritten = Vec::new();
    for result in results {
        rewritten.extend(result?);
    }
    bald_pe_fast_reloc::discard_rewritten(&mut applied.absolute_sections, &mut rewritten);
    Ok(())
}

/// Resolve absolute/image-base/import entries through ordinary name resolution.
pub fn entry_rva(
    name: &str,
    image_base: u64,
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    imports: &ImportAddresses,
) -> Option<u64> {
    let context = symbols.name_context(prepared, imports);
    let target = bald_pe_resolve_target::resolve_name(name.as_bytes(), &context, || None).ok()?;
    if target.unresolved() {
        return None;
    }
    Some(if target.absolute() { target.rva.wrapping_sub(image_base) & u64::from(u32::MAX) } else { target.rva })
}

/// A symbol's steps in the section being applied: up to two relocation
/// types (code uses one, DWARF often two), stamped with the section's
/// generation so a new section needs no clearing.
#[derive(Clone, Copy, Default)]
struct Pairs {
    generation: u32,
    filled: u32,
    /// Each relocation type and its step's index in `Slots::steps`.
    pairs: [(u16, u32); 2],
}

impl Pairs {
    fn find(&self, generation: u32, rtype: u16) -> Option<u32> {
        if self.generation != generation {
            return None;
        }
        self.pairs[..self.filled as usize].iter().find(|(kind, _)| *kind == rtype).map(|&(_, at)| at)
    }
    /// Whether the step at `at` found room.
    fn insert(&mut self, generation: u32, rtype: u16, at: u32) -> bool {
        if self.generation != generation {
            (self.generation, self.filled) = (generation, 0);
        }
        let Some(slot) = self.pairs.get_mut(self.filled as usize) else { return false };
        *slot = (rtype, at);
        self.filled += 1;
        true
    }
}

/// Per-thread `Pairs` by symbol index, reused across sections (the
/// symbol-and-type memo hashed every relocation that broke a run).
#[derive(Default)]
struct Slots {
    generation: u32,
    pairs: Vec<Pairs>,
    /// The section's steps, which `pairs` index.
    steps: Vec<Step>,
    /// Each step's field-only form, read first.
    fasts: Vec<Fast>,
}

thread_local! {
    static SLOTS: std::cell::RefCell<Slots> = std::cell::RefCell::default();
}

/// This thread's `Slots`, returned to it when dropped.
struct SlotsGuard(Slots);

impl Slots {
    fn borrow() -> SlotsGuard {
        SlotsGuard(SLOTS.take())
    }
}

impl Drop for SlotsGuard {
    fn drop(&mut self) {
        SLOTS.set(std::mem::take(&mut self.0));
    }
}

impl Slots {
    /// A new generation for a section of an object with `symbols` symbols.
    fn start(&mut self, symbols: usize) -> u32 {
        if self.pairs.len() < symbols {
            self.pairs.resize(symbols, Pairs::default());
        }
        self.steps.clear();
        self.fasts.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.pairs.fill(Pairs::default());
            self.generation = 1;
        }
        self.generation
    }
}

#[test]
fn deferred_jobs_keep_object_identity_and_the_file_range() {
    let jobs =
        [1, 2].map(|oi| SectionJob { input: InputSectionRef::from_indices_unchecked(oi, 0), file: 17..33, rva: 4096 });
    assert_ne!(jobs[0].input, jobs[1].input);
    assert_eq!(jobs[0].file.len(), 16);
    assert_eq!(jobs[0].rva, 4096);
}
