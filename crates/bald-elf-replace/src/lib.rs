//! Re-place changed ELF objects in added image segments.
mod apply;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::Writes;
use bald_elf_replace_headers as headers;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Areas, Old};
use bald_elf_replace_reloc::{Dynamic, Pointers};
use bald_elf_replace_spans::cursor::{Area, Cursor};
use bald_elf_replace_state::State;
use bald_elf_replace_state_words::Contribution;
pub struct Changed<'a> {
    pub key: String,
    pub hash: u64,
    pub object: Object<'a>,
    pub old: Old,
}
/// Finds what points to the functions a plan moves, to be pointed to where
/// they go; refuses with the names whose users must be laid out again.
pub type Pointed<'a> = &'a dyn Fn(&bald_elf_replace_plan::Plan) -> Result<Pointers, Refused>;

pub struct Options<'a> {
    pub rebound: Option<&'a rustc_hash::FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding>>,
    pub name_keys: &'a bald_input_name::NameHashKeys,
    pub hidden_call_targets: &'a bald_elf_replace_state::calls::Session,
    pub gc: bool,
    pub relax: bool,
    /// Some input reads a symbol's size, or refers to a function other than
    /// by its entry.
    pub size_relocations: bool,
    pub lld: bool,
    /// `--discard-all`: `.symtab` lists no input's locals.
    pub discard_locals: bool,
    pub gnu_unique: bool,
    pub dead_reloc: &'a [(String, u64)],
    pub unused: &'a rustc_hash::FxHashSet<Vec<u8>>,
    /// The names the changed objects newly define that the link exports,
    /// when the patch may change what the image exports.
    pub exports: Option<&'a rustc_hash::FxHashSet<Vec<u8>>>,
    /// The names the changed objects newly use that a shared library of
    /// the link defines.
    pub imports: &'a [bald_elf_replace_dynsym::imports::NewImport],
    /// Imports an earlier patch added that nothing uses any more.
    pub unimported: &'a [Vec<u8>],
    /// How the image's link writes a hidden global definition, and the
    /// hidden names its dynamic list makes local.
    pub hidden: bald_elf_replace_symtab::Hidden,
    pub localized: rustc_hash::FxHashSet<Vec<u8>>,
    /// The names the changed objects define that the link's version script
    /// makes local.
    pub scripted: rustc_hash::FxHashSet<Vec<u8>>,
    /// The data names the patch may move: every object that names one is
    /// among the changed ones.
    pub movable: &'a rustc_hash::FxHashSet<Vec<u8>>,
    pub pointed: Pointed<'a>,
    /// Closed function names whose original weak provider is being superseded.
    pub order: &'a rustc_hash::FxHashMap<String, usize>,
    /// Each object's place in the full link's order, as the cache records
    /// it, by its key: for an archive member, which `order` lacks.
    pub recorded_order: &'a dyn Fn(&bald_par::Par, &str) -> Option<u64>,
    pub promotions: &'a [Vec<u8>],
    /// The room the full link left: what the loader protects after
    /// relocation, and after the unwind records.
    pub room: bald_elf_replace_room::Room,
    /// The link neither sorts nor shuffles an object's sections.
    pub several: bool,
    /// Each object's part in an array of initializers, as the full link
    /// laid the array out.
    pub contributions: &'a dyn Fn(&bald_elf_replace_state_words::Array) -> Result<Vec<Contribution>, String>,
    /// The place in the link of the object with a key, which its first
    /// initializers go by.
    pub initializer_place: &'a dyn Fn(&str) -> Result<u64, String>,
    pub shared: bool,
    /// Set to lay the thread-local template out afresh: the place in the
    /// link's order of each object that has thread-local data, by its key.
    pub template: Option<&'a rustc_hash::FxHashMap<String, u64>>,
    /// Set where the image's link exports what live code loads through the
    /// GOT, as GNU's RISC-V links do: whether the image's export of a
    /// name stands whatever the changed objects load now.
    pub export_stands: Option<Stands<'a>>,
    /// Set for a link that collects unused sections, which imports a name
    /// only for a section it keeps: asked, of the patch as planned, whether
    /// its imports are those of the sections such a link would keep.
    pub kept: Option<Kept<'a>>,
    /// Where the image's link sent branches on to (`--branch-to-branch`).
    pub routes: &'a bald_elf_replace_routes::ValidatedBranchRoutes,
    /// The ends of the text, data and BSS ranges that the image exports, in
    /// order.
    pub exported_bounds: &'a [Vec<u8>],
    pub loaded_words: LoadedWords,
}
/// What the link asks of the words that the loader writes.
#[derive(Clone, Copy)]
pub struct LoadedWords {
    /// It packs relative relocations (`-z pack-relative-relocs`).
    pub packs_relative: bool,
    /// Whether they are to hold what the loader writes there too
    /// (`--apply-dynamic-relocs`), which is the default except on RISC-V.
    pub applied: Option<bool>,
}
pub type Kept<'a> = &'a dyn Fn(&[(&Object<'_>, &Old)], &bald_elf_replace_plan::Plan) -> Result<(), Refused>;
/// Whether the image's export of a name stands without the changed objects.
pub type Stands<'a> = &'a dyn Fn(&[u8]) -> Result<bool, String>;
use bald_elf_replace_refused::Refused;
pub struct Patched {
    pub writes: Writes,
    pub length: u64,
    pub build_id: Option<(u64, usize)>,
    pub state: State,
    pub unexported: Vec<Vec<u8>>,
}
/// Cached placements cannot prove which observable GC table records
/// died: an image with a table a program walks, or one ordered by other
/// sections, is not re-placed where the link collects sections.
pub fn collectable(image: &Image<'_>, gc: bool) -> Result<(), String> {
    let table = |(i, section): (usize, &bald_elf_replace_elf::Section)| {
        bald_elf_types::is_gc_table(section.flags, image.elf.section_name(i).unwrap_or_default())
    };
    // A table's member is live by what refers to it, and an edit may take
    // the last reference away: the link's record of what kept each says
    // whether this one can.
    let known =
        |section: &bald_elf_replace_elf::Section| image.kept.as_ref().is_some_and(|kept| kept.covers(section.addr));
    if gc && image.elf.sections.iter().enumerate().any(|(i, section)| table((i, section)) && !known(section)) {
        return Err("GC table membership requires a full liveness pass".into());
    }
    Ok(())
}
/// What a patch does not write of an AArch64 link: memory tagging's table
/// of globals, a procedure call standard the loader must be told of, and
/// procedure linkage entries that authenticate the pointers they load.
fn aarch64(image: &Image<'_>, changed: &[Changed<'_>]) -> Result<(), String> {
    // DT_AARCH64_MEMTAG_MODE to DT_AARCH64_MEMTAG_GLOBALSSZ
    const MEMTAG: std::ops::RangeInclusive<u64> = 0x7000_0009..=0x7000_000f;
    // STO_AARCH64_VARIANT_PCS
    const VARIANT_PCS: u8 = 0x80;
    const DT_AARCH64_PAC_PLT: u64 = 0x7000_0003;
    if image.dynamic.as_ref().is_some_and(|dynamic| dynamic.get(DT_AARCH64_PAC_PLT).is_some()) {
        return Err("an image with authenticated procedure linkage entries is not re-placed".into());
    }
    if image
        .dynamic
        .as_ref()
        .is_some_and(|dynamic| dynamic.entries.iter().any(|(_, entry)| MEMTAG.contains(&entry.tag)))
    {
        return Err("an image with tagged globals is not re-placed".into());
    }
    if changed.iter().any(|c| c.object.symbols.iter().any(|symbol| symbol.other & VARIANT_PCS != 0)) {
        return Err("a symbol of a variant procedure call standard needs a full link".into());
    }
    Ok(())
}
/// A refused patch never stages its proposed hidden-call changes.
/// A successful patch stages them on the exact session it resolved against.
///
/// A proposal cannot be applied to another proof.
///
/// ```compile_fail,E0624
/// use bald_elf_replace_state::calls::Proof;
/// let session = Proof::default().session();
/// let proposal = session.changes(&[((1, 2, 3), 1)]).unwrap().0;
/// Proof::default().apply(&proposal);
/// ```
///
/// Each accepted update is committed at most once.
///
/// ```compile_fail,E0382
/// use bald_elf_replace_state::calls::Update;
/// fn twice(update: Update) {
///     update.commit();
///     update.commit();
/// }
/// ```
pub fn patch(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: Option<State>,
    changed: &[Changed<'_>],
    options: &Options<'_>,
    generation: [u8; 16],
    replan: &bald_elf_replace_replan::Slot,
) -> Result<Patched, Refused> {
    let data = image.elf.data;
    let machine = image.machine.ok_or("only x86-64, AArch64 and RISC-V images are re-placed")?;
    if changed.iter().any(|c| !c.object.of_machine(image.elf.header.machine)) {
        return Err("a changed object is of another machine than the image".into());
    }
    if machine == Machine::Aarch64 {
        aarch64(image, changed)?;
    }
    if image.symtab.is_none() {
        return Err("the image has no symbol table".into());
    }
    bald_elf_replace_valid::valid(
        par,
        image,
        changed.iter().map(|c| (c.key.as_str(), c.object.elf.data)),
        options.lld,
    )?;
    collectable(image, options.gc)?;
    let first = state.is_none();
    if first && image.spare_segments().len() < 3 {
        return Err("the image has no spare program headers".into());
    }
    let mut state = state
        .or_else(|| {
            let mut edit = bald_elf_replace_first::Edit::default();
            changed.iter().for_each(|c| edit.add(&c.object.elf));
            bald_elf_replace_first::first(image, generation, data.len() as u64, options.room, edit)
        })
        .ok_or("the patch segments exceed the address space")?;
    let replaced = changed.iter().flat_map(|c| c.old.replaced()).map(|&(start, size, _)| (start, size));
    let keys: rustc_hash::FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    state.overlaps(|key| keys.contains(key), replaced)?;
    let rodata_end = bald_elf_replace_dynsym::rodata_limit(&state)?;
    let mut rodata = state.rodata.cursor();
    rodata.take_tail(rodata.end() - rodata_end, 1)?;
    // A previous template may occupy the tail of either writable area.
    // Keep the segment's full capacity for file layout, but bound both
    // ends of the free space for this patch by the active PT_TLS.
    let writable = |area: Area| -> Result<Cursor, String> {
        let mut free = area.cursor();
        if !first
            && let Some(tls) = image.tls
            && (area.vaddr()..free.end()).contains(&tls.start)
        {
            free.take_tail(free.end() - tls.start, 1)?;
        }
        Ok(free)
    };
    let mut areas = Areas {
        code: state.code.cursor(),
        rodata,
        data: writable(state.data)?,
        relro: writable(state.relro)?,
        room: state.relro.vaddr(),
    };
    let objects: Vec<_> = changed.iter().map(|c| (&c.object, &c.old)).collect();
    if machine == Machine::Riscv64 {
        bald_elf_replace_riscv::check(image, &objects)?;
    }
    let Options { imports, exports, unimported, movable, .. } = *options;
    let provisional = bald_elf_replace_dynsym::imports::provisional(image);
    let numbered = |(n, import): (usize, &bald_elf_replace_dynsym::imports::NewImport)| {
        let index = provisional + n as u32;
        (import.name.clone(), bald_elf_replace_image::Import { index, weak: import.weak, ..Default::default() })
    };
    // A shared library's new exports are numbered after the new imports,
    // in the order of their names, until the table is rebuilt.
    // A name some object sees protected binds directly, as a hidden one.
    let guarded: rustc_hash::FxHashSet<&[u8]> = (changed.iter())
        .flat_map(|c| (0..c.object.symbols.len()).map(move |i| (&c.object, i)))
        .filter(|(object, i)| object.symbols[*i].binding() != 0 && object.symbols[*i].visibility() != 0)
        .map(|(object, i)| object.symbol_name(i))
        .collect();
    let mut added: Vec<&Vec<u8>> =
        exports.into_iter().flatten().filter(|name| !guarded.contains(name.as_slice())).collect();
    added.sort_unstable();
    let added: Vec<Vec<u8>> = added.into_iter().cloned().collect();
    let past = provisional + imports.len() as u32;
    let export = |(n, name): (usize, &Vec<u8>)| {
        (name.clone(), bald_elf_replace_image::Import { index: past + n as u32, ..Default::default() })
    };
    let shared = options.shared.then(|| added.iter().enumerate().map(export).collect());
    let fixed_local = options.localized.union(&options.scripted).map(Vec::as_slice).collect();
    // Read only when a copy of a group may lack a command-line place.
    let grouped = |c: &&Changed<'_>| c.object.groups.iter().any(|group| group.comdat);
    let recorded_order: Vec<Option<u64>> =
        if changed.iter().filter(grouped).any(|c| !options.order.contains_key(&c.key)) {
            let recorded = |c: &Changed<'_>| grouped(&c).then(|| (options.recorded_order)(par, &c.key)).flatten();
            changed.iter().map(recorded).collect()
        } else {
            Vec::new()
        };
    let planning = bald_elf_replace_plan::Options {
        fixed_local: &fixed_local,
        call_all_fixed: options.hidden != bald_elf_replace_symtab::Hidden::Global,
        name_keys: options.name_keys,
        hidden_call_targets: options.hidden_call_targets,
        shared,
        imports: imports.iter().enumerate().map(numbered).collect(),
        exports,
        several: options.several,
        gc: options.gc,
        relax: options.relax,
        lld: options.lld,
        unused: options.unused,
        unfold: movable,
        promotions: options.promotions,
        order: &|k| options.order.get(&changed[k.0].key).copied().map(bald_elf_replace_copies::LinkOrder),
        recorded_order: &|k| recorded_order.get(k.0).copied().flatten(),
        template: options.template.map(|order| changed.iter().map(|c| order.get(&c.key).copied()).collect()),
        exported_bounds: options.exported_bounds,
        interior: options.size_relocations,
    };
    let keys = || changed.iter().map(|c| c.key.as_str());
    let initializers = bald_elf_replace_arrays::Source {
        arrays: &state.arrays,
        recorded: &|which| (options.contributions)(&state.arrays[which]),
        place: &|k| (options.initializer_place)(&changed[k].key),
        several: options.several,
    };
    let mut plan = replan.take_or(keys(), options.shared, &planning.imports, &mut areas, |areas| {
        bald_elf_replace_plan::plan(par, image, &objects, areas, &planning, Some(&initializers))
    })?;
    if plan.retemplate {
        return Err(Refused::Template);
    }
    // A call the link sent on to code here goes to this address still: a
    // function that moves leaves a jump to where it goes, or the link runs.
    if let Some(routes) = options.routes.destinations() {
        let replaced = changed.iter().flat_map(|c| c.old.replaced());
        let sent = replaced.flat_map(|&(start, size, _)| routes.within(start, size));
        let jumps: rustc_hash::FxHashSet<u64> = plan.thunks.iter().map(|&(at, _)| at).collect();
        if sent.copied().any(|to| !jumps.contains(&to)) {
            return Err("the edit moves code the link sent other branches on to, leaving no jump there".into());
        }
    }
    // A jump at a pinned address forwards calls, but cannot update a
    // caller's embedded size. Use the current image, since replacement
    // state records storage capacity and does not retain symbol sizes.
    if options.size_relocations && machine == Machine::X86_64 {
        let pending = || plan.defined.iter().flatten().filter(|(name, _)| !movable.contains(*name));
        let names = pending().map(|(name, _)| name.as_slice()).collect();
        let previous = image.globals(par, &names);
        let sizes = pending().map(|(name, symbol)| (name.as_slice(), symbol.size));
        let resized = bald_size_readers::resized(sizes, |name| Some(previous.get(name)?.as_ref()?.size));
        if !resized.is_empty() {
            let resized = resized.into_iter().map(<[u8]>::to_vec).collect();
            return Err(Refused::Moves(bald_elf_replace_refused::Movement::Addresses(resized)));
        }
    }
    // Data that moves is the caller's to answer for before anything else
    // is asked of this layout: it lays out what names the data and plans
    // again, or finds that too much to patch. Resolving the names and
    // settling what is kept first took as long as the plan, for nothing.
    let check_moves = |plan: &bald_elf_replace_plan::Plan| {
        let moved: Vec<_> =
            plan.moved.iter().map(|(name, ..)| name).filter(|name| !movable.contains(*name)).cloned().collect();
        if !moved.is_empty() {
            return Err(Refused::Moves(bald_elf_replace_refused::Movement::Addresses(moved)));
        }
        Ok(())
    };
    check_moves(&plan)?;
    // Asked before resolution, which it does not read.
    if let Some(Err(refused)) = options.kept.map(|kept| kept(&objects, &plan)) {
        if matches!(refused, Refused::Retry) && !options.shared {
            replan.leave(keys(), plan, areas, &planning.imports);
        }
        return Err(refused);
    }
    let pointers = (options.pointed)(&plan)?;
    let bodies = &pointers.bodies;
    let (calls, context) =
        bald_elf_replace_resolve::resolve(par, image, &objects, &mut areas, &planning, bodies, &mut plan)?;
    let loads =
        options.export_stands.map(|stands| bald_elf_replace_riscv::exports(par, image, &objects, &plan, stands));
    let loads = loads.transpose()?.unwrap_or_default();
    // An AArch64 link says of its procedure linkage table, in dynamic
    // tags, how its entries are protected: with the table's first entry
    // a full link writes them.
    let linkage = |dynamic: &bald_elf_replace_image::Dynamic| dynamic.get(bald_elf_types::DT_JMPREL as u64).is_some();
    if machine == Machine::Aarch64 && !plan.stubs.is_empty() && image.dynamic.as_ref().is_some_and(|d| !linkage(d)) {
        return Err("a first procedure linkage entry needs a full link's dynamic tags".into());
    }
    check_moves(&plan)?;
    state.shared_ownership |= plan.shared_ownership;
    let mut writes = Writes::default();
    let mut applied = apply::apply(
        par,
        image,
        &state,
        &objects,
        &plan,
        &areas,
        &context,
        options.size_relocations,
        options.loaded_words,
        &mut writes,
    )?;
    for (at, field) in pointers.fields {
        writes.put(at, field);
    }
    let repointed = Old { ranges: pointers.words.iter().map(|&(at, _)| (at, 8, false)).collect(), ..Old::default() };
    applied
        .dynamic
        .extend(pointers.words.iter().map(|&(at, to)| apply::dynamic(machine, at, Dynamic::Relative(to as i64))));
    // A definition that is no longer what its folded address holds moves:
    // the caller lays out what names it, and asks again.
    if !applied.unfolded.is_empty() {
        let names = applied.unfolded.iter().flat_map(|&(k, section)| {
            let object = objects[k].0;
            let defined = move |(i, symbol): (usize, &bald_elf_replace_elf::Symbol)| {
                (symbol.binding() != 0 && symbol.shndx as usize == section).then(|| object.symbol_name(i).to_vec())
            };
            object.symbols.iter().enumerate().filter_map(defined)
        });
        return Err(Refused::Moves(bald_elf_replace_refused::Movement::Addresses(names.collect())));
    }
    // What stays folded is not laid out: the image has it.
    for laid in &mut plan.objects {
        for &section in &laid.verify {
            laid.live[section] = false;
        }
    }
    let finish = |area: Area, cursor: Cursor| {
        cursor
            .next()
            .checked_sub(area.vaddr())
            .and_then(|used| area.with_used(used))
            .ok_or("a patch segment exceeds its reservation")
    };
    state.code = finish(state.code, areas.code)?;
    state.rodata = finish(state.rodata, areas.rodata)?;
    state.data = finish(state.data, areas.data)?;
    state.relro = finish(state.relro, areas.relro)?;
    let bindings = bald_elf_replace_symtab::Bindings {
        rebound: options.rebound,
        hidden: options.hidden,
        discard_locals: options.discard_locals,
        gnu_unique: options.gnu_unique,
        called: &plan.gnu_called,
        localized: &options.localized,
        scripted: &options.scripted,
        imports,
        unimported,
    };
    let symbols = bald_elf_replace_symtab::rewrite(par, image, &state, &objects, &plan, &bindings)?;
    // (GNU links describe folded sections, too.)
    if options.lld {
        let keys: Vec<&str> = keys().collect();
        bald_elf_replace_debug::folded::check(image, &state, &objects, &keys, &plan, &symbols.symtab)?;
    }
    let old_globals = objects.iter().flat_map(|(_, old)| old.globals.keys().map(Vec::as_slice));
    let retired = old_globals.chain(loads.unexported.iter().map(Vec::as_slice)).collect();
    let (defined, newly) = loads.widen(&symbols.defined, exports)?;
    let exported = bald_elf_replace_dynsym::rewrite(
        par,
        image,
        &mut state,
        &bald_elf_replace_dynsym::Exports {
            retired,
            defined: &defined,
            added: newly.as_deref(),
            unused: options.unused,
            unexported: &loads.unexported,
            lld: options.lld,
            numbered: if options.shared { &added } else { &[] },
        },
        (imports, unimported),
        &mut writes,
    )?;
    let tables = bald_elf_replace_tables::rewrite(
        par,
        image,
        &mut state,
        first,
        &objects,
        &plan,
        (&applied.dynamic, &repointed),
        exported.as_ref(),
        (options.loaded_words.packs_relative, options.lld),
        &mut writes,
    )?;
    let debug = bald_elf_replace_debug::rewrite::rewrite(
        par,
        image,
        &mut state,
        &objects,
        &plan,
        &mut writes,
        options.lld,
        options.dead_reloc,
    )?;
    let headers = headers::rewrite(image, &mut state, first, &tables, symbols, &mut writes)?;
    state.imports.retain(|name| !unimported.contains(name));
    state.imports.extend(imports.iter().map(|import| import.name.clone()));
    // Each record on a core of its own: one is of all an object's bytes
    // (its signature), and an edit of mold changes 42 objects.
    use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
    let records: Vec<_> = (par.iter(changed).zip(debug).enumerate())
        .map(|(k, (changed, debug))| apply::record(changed, &plan, k, debug, machine.stub_size()))
        .collect();
    let placed: rustc_hash::FxHashSet<&str> = changed.iter().map(|changed| changed.key.as_str()).collect();
    state.objects.retain(|object| !placed.contains(object.key.as_str()));
    if !plan.arrays.is_empty() {
        state.objects.iter_mut().for_each(|object| bald_elf_replace_arrays::follow(&plan.arrays, object));
    }
    state.objects.extend(records);
    // A promotion released its old pin. Keep the ownership guard only if the
    // actual storage is shared or a folded range was excluded from the records.
    if !options.promotions.is_empty() && !state.shared_ownership {
        let ranges = state
            .objects
            .iter()
            .enumerate()
            .flat_map(|(owner, o)| o.ranges.iter().map(move |&(start, size, _)| (owner, start, size)));
        state.shared_ownership = changed.iter().any(|c| !c.old.held.is_empty() || !c.old.folded.is_empty())
            || bald_elf_replace_spans::owners_overlap(ranges);
    }
    let length = state.end().max(data.len() as u64);
    state.output_size = length;
    let unexported = exported.map(|e| e.removed).unwrap_or_default();
    if let Some(calls) = calls {
        calls.accept()?;
    }
    Ok(Patched { writes, length, build_id: headers.build_id, state, unexported })
}
