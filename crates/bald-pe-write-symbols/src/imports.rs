use anyhow::{Context, Result, bail};
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{IMAGE_FILE_MACHINE_ARM64, IMAGE_SYM_UNDEFINED};
use bald_pe_externals::Externals;
use bald_pe_gnu_import_order as gnu_order;
use bald_pe_import as import;
use bald_pe_import_selection::{ImportSelection, add_import, import_of, select_import};
use bald_pe_placements::Placements;
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_plan::collect_forced_symbols;
use bald_pe_write_types::OutputSectionId;
use bstr::BString;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};
pub struct ImportPlan<'a> {
    pub forced_symbols: Vec<&'a [u8]>,
    pub forced_imports: FxHashSet<&'a [u8]>,
    pub thunk_syms: Vec<BString>,
    pub idata: import::Idata,
    pub delay: bald_pe_delay_import::Plan,
    pub mixed_out: Option<OutputSectionId>,
}

type ImportOptions<'a> = (&'a [ShortImport], (&'a [String], bool), u16, bool, bool, Option<bool>, bool, (bool, bool));

#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the planning inputs")]
pub fn plan<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    // The short imports available, and the DLLs `/DELAYLOAD` names.
    (imports, (delay_load, unload), machine, safe_seh, guard_cf, duplicate_imports, gc, (gnu_ld, gnu_default_layout)): ImportOptions<'_>,
    sections: &mut SectionPlan<'a>,
    defined: &bald_pe_names::names::NameMap<'a, ()>,
    alternate_by_source: &FxHashMap<&'a [u8], &'a [u8]>,
    coff_weak_by_source: &FxHashMap<&'a [u8], &'a [u8]>,
    roots: &[&[u8]],
) -> Result<ImportPlan<'a>> {
    let available = imports.iter().map(|import| (import.name.as_slice(), import)).collect();
    let ec = machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC;
    let forced_symbols = collect_forced_symbols(objects, gnu_ld)?;
    let mut forced_imports = FxHashSet::default();
    let mut needed = Vec::new();
    let mut needed_seen = FxHashSet::default();
    let mut thunk_syms = Vec::new();
    let mut thunk_seen = FxHashSet::default();
    let mut selection = ImportSelection {
        alternate_names: alternate_by_source,
        defined,
        coff_weak: coff_weak_by_source,
        available: &available,
        ends: Default::default(),
        needed: &mut needed,
        needed_seen: &mut needed_seen,
        thunk_symbols: &mut thunk_syms,
        thunk_seen: &mut thunk_seen,
    };
    select_relocation_imports(par, objects, (&sections.placements, &sections.externals), (gc, ec), &mut selection)?;
    for object in objects.iter().filter(|_| !gc && (safe_seh || guard_cf)) {
        for section in 0..object.sections.len() {
            if (safe_seh && object.section_name_at(section) == b".sxdata")
                || (guard_cf && object.section_name_at(section) == b".gfids$y")
            {
                let data = object.section_data(&object.sections[section]);
                if !data.len().is_multiple_of(4) {
                    continue;
                }
                for word in data.as_chunks::<4>().0 {
                    let index = u32::from_le_bytes(*word) as usize;
                    let Some(symbol) = object.symbols.get(index).filter(|s| s.storage_class != 0) else {
                        continue;
                    };
                    let name = object.symbol_name(&symbol);
                    if !defined.contains_key(name) {
                        select(name, &mut selection, ec);
                    }
                }
            }
        }
    }
    for &name in &forced_symbols {
        if !defined.contains_key(name) && select(name, &mut selection, ec) {
            forced_imports.insert(name);
        }
    }
    // Entry and export roots may name an import's thunk or __imp_ slot.
    for &name in roots {
        if !defined.contains_key(name) {
            select(name, &mut selection, ec);
        }
    }
    if gnu_ld && selection.needed_seen.len() < available.len() {
        // A data import extracted before a native definition still supplies
        // its IAT slot. GNU keeps the import even when all bare uses bind locally.
        for import in imports {
            let name = import.name.as_slice();
            if import.import_type == bald_coff_archive::IMPORT_TYPE_DATA
                && !selection.needed_seen.contains(name)
                && defined.contains_key(name)
            {
                select(&[b"__imp_", name].concat(), &mut selection, ec);
            }
        }
    }

    // Import names and live uses are already indexed here. Visit the smaller
    // namespace when checking conflicts instead of constructing every __imp_
    // spelling in an import-heavy application with only a few native globals.
    if let Some(keep_unused) = duplicate_imports {
        if defined.is_shorter_than(imports.len()) {
            let duplicate = |name: &&[u8]| {
                let slot = name.strip_prefix(b"__imp_");
                available.get(slot.unwrap_or(name)).is_some_and(|import| {
                    (slot.is_some() || import.import_type != bald_coff_archive::IMPORT_TYPE_DATA)
                        && (keep_unused || needed_seen.contains(import.name.as_slice()))
                        && !(gnu_ld && import.direct_dll && slot.is_none())
                })
            };
            // The names come in no particular order.
            if let Some(name) = defined.entries().map(|(name, _)| name).filter(duplicate).min() {
                return Err(bald_error::resolution(format!(
                    "duplicate symbol: {} is defined by an object and an import library",
                    String::from_utf8_lossy(name)
                )));
            }
        } else {
            super::symbols::check_import_duplicates(imports, defined, gnu_ld, |name| {
                keep_unused || needed_seen.contains(name)
            })?;
        }
    }
    // Every loaded code import keeps its thunk when section GC is disabled.
    if !gc && !gnu_ld {
        for import in imports {
            if import.import_type == 0 && needed_seen.contains(import.name.as_slice()) {
                // And in an ARM64EC link, its ARM64EC thunk too.
                let aux = bald_pe_arm64ec_imports::aux_thunk(ec, import.name.as_slice());
                for name in std::iter::once(import.name.clone()).chain(aux.map(BString::from)) {
                    if thunk_seen.insert(name.clone()) {
                        thunk_syms.push(name);
                    }
                }
            }
        }
    }
    // GNU SORT(*) compares archive names, then the DLL-named synthetic ILF
    // member. LLD uses the extractor's import-file discovery order.
    if gnu_ld {
        import::order::sort(&mut needed, |symbol| gnu_order::Key(available[symbol]));
    } else {
        // Every available import borrows this one input slice. Pointer order
        // therefore preserves its discovery ranks, not archive member offsets.
        needed.sort_by_cached_key(|import| std::ptr::from_ref(available[import.symbol.as_slice()]).addr());
    }
    let (delayed, needed): (Vec<_>, Vec<_>) =
        needed.into_iter().partition(|n| delay_load.iter().any(|dll| dll.as_bytes().eq_ignore_ascii_case(&n.dll)));
    if let Some(invalid) = delayed.iter().filter(|n| available[n.symbol.as_slice()].import_type != 0).min_by(|a, b| {
        let (a, b) = (available[a.symbol.as_slice()], available[b.symbol.as_slice()]);
        if gnu_ld {
            gnu_order::Key(a).cmp(&gnu_order::Key(b))
        } else {
            std::ptr::from_ref(a).addr().cmp(&std::ptr::from_ref(b).addr())
        }
    }) {
        let import = available[invalid.symbol.as_slice()];
        let (dll, name, lib) = (&import.dll, &import.name, &import.library);
        bail!("cannot delay-load {lib}({dll}) due to import of data: __declspec(dllimport) {name}");
    }
    // A PE32 image's lookup and address entries are 4 bytes.
    let i386 = machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let mut delay = bald_pe_delay_import::plan_for(
        &delayed,
        if machine == IMAGE_FILE_MACHINE_ARM64 {
            bald_pe_delay_import::Machine::Arm64
        } else if i386 {
            bald_pe_delay_import::Machine::I386
        } else {
            bald_pe_delay_import::Machine::Amd64
        },
        guard_cf,
    )?;
    if unload {
        delay = delay.with_unload()?;
    }
    if gnu_ld && needed.is_empty() {
        sections.adopt_script_null_import();
    }
    // Only the built-in GNU script contributes a null descriptor on its
    // own. A replacement script can supply its own .idata contents.
    let mut idata = if gnu_ld && (!needed.is_empty() || gnu_default_layout && sections.traditional_import.is_none()) {
        import::plan_gnu(&needed, if i386 { 4 } else { 8 })?
    } else {
        import::plan(&needed, if i386 { 4 } else { 8 })?
    };
    let mixed_out = merge_traditional_imports(sections, &needed, &mut idata, gnu_ld)?;
    if gnu_ld && mixed_out.is_some() {
        gnu_order::arrange(objects, sections, &needed, &available, &mut idata);
    }
    Ok(ImportPlan { forced_symbols, forced_imports, thunk_syms, idata, delay, mixed_out })
}

/// `select_import`, which in an ARM64EC link also takes the names the
/// import defines there (`bald_pe_arm64ec_imports`): `#f` needs `f`'s
/// ARM64EC thunk, listed with the thunks by that name.
fn select(name: &[u8], selection: &mut ImportSelection<'_>, ec: bool) -> bool {
    use bald_pe_arm64ec_imports::Role;
    if ec
        && !selection.defined.contains_key(name)
        && let Some((import, role)) =
            bald_pe_arm64ec_imports::classify(name, |n| selection.available.get(n).map(|i| i.import_type))
        && role != Role::Thunk
    {
        let selected = select_import(&[b"__imp_".as_slice(), &import].concat(), selection);
        if role == Role::AuxThunk && selected && selection.thunk_seen.insert(BString::from(name)) {
            selection.thunk_symbols.push(BString::from(name));
        }
        return selected;
    }
    select_import(name, selection)
}

fn select_relocation_imports(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    (placements, externals): (&[Placements], &Externals<'_>),
    (gc, ec): (bool, bool),
    selection: &mut ImportSelection<'_>,
) -> Result<()> {
    // With no provider, the no-GC symbol walk cannot select an import.
    if !gc && selection.available.is_empty() {
        return Ok(());
    }
    let defined = selection.defined;
    // The names that lead to an import, of those some object refers to and
    // none defines: few, though each object refers to others that it leaves
    // undefined. An ARM64EC link finds imports in more ways.
    let leading: Vec<AtomicBool> =
        par.into_iter(0..externals.count()).with_min_len(1 << 14).map(|_| AtomicBool::new(ec)).collect();
    let shared = &*selection;
    if !ec {
        par.iter(&externals.undefined(par)).for_each(|&(id, object, symbol)| {
            let name = objects[object].symbol_name(&objects[object].symbols.at(symbol));
            leading[id as usize].store(import_of(name, shared).is_some(), Relaxed);
        });
    }
    let id_of = |object: &CoffObject<'_>, at: u32| {
        let id = externals.table_ids(object).map(|ids| ids[at as usize]).filter(|&id| id != u32::MAX);
        id.or_else(|| externals.id(object.symbol_name_of(at)))
    };
    // A name defined, found by its ID, needs no import.
    let known = |object: &CoffObject<'_>, index: usize| {
        let ids = defined.id_table().and_then(|table| object.name_ids(table));
        let id = ids.and_then(|ids| ids.get(index)).copied().filter(|&id| id != u32::MAX);
        id.is_some_and(|id| defined.get_at(Some(id as usize), || b"").is_some())
    };
    let every_undefined_is_listed = |object: &CoffObject<'_>| {
        let index = object.symbol_index();
        !index.common && !index.undefined_locals
    };
    // The symbols of such an object that live sections refer to and that
    // lead to an import, but for those whose name an earlier object has:
    // only a name's first use counts, and hardly any object has one. The
    // earlier one has to use it: where it is not known what live sections
    // refer to, as in GNU mode, or one of the object's own gets no address,
    // the use may be in a section that is not in the image.
    let wanted: Vec<Vec<u32>> = if gc {
        let first: Vec<AtomicU32> =
            par.into_iter(0..externals.count()).with_min_len(1 << 14).map(|_| AtomicU32::new(u32::MAX)).collect();
        let wanted: Vec<Vec<(u32, Option<u32>)>> = (par.iter(objects).enumerate())
            .map(|(object_index, object)| {
                if !every_undefined_is_listed(object) {
                    return Vec::new();
                }
                let index = object.symbol_index();
                let referred = externals.referred.as_ref();
                let named = |&&at: &&u32| referred.is_none_or(|referred| referred.has(object_index, at as usize));
                let undefined = (index.undefined.iter().filter(named)).filter_map(|&at| {
                    let id = id_of(object, at);
                    id.is_none_or(|id| leading[id as usize].load(Relaxed)).then_some((at, id))
                });
                let weaks = index.weaks.iter().filter(named).map(|&at| (at, id_of(object, at)));
                let wanted = undefined.chain(weaks).filter(|&(at, _)| {
                    let name = || object.symbol_name_of(at);
                    object.symbols.at(at as usize).section_number == IMAGE_SYM_UNDEFINED
                        && !known(object, at as usize)
                        && !defined.contains_key(name())
                        && (ec || import_of(name(), shared).is_some())
                });
                let wanted: Vec<_> = wanted.collect();
                let used = referred.is_some_and(|referred| !referred.is_loose(object_index));
                for id in wanted.iter().filter_map(|&(_, id)| id).filter(|_| used) {
                    first[id as usize].fetch_min(object_index as u32, Relaxed);
                }
                wanted
            })
            .collect();
        (par.into_iter(wanted).enumerate())
            .map(|(object_index, wanted)| {
                let own = |id: u32| first[id as usize].load(Relaxed) >= object_index as u32;
                wanted.into_iter().filter(|&(_, id)| id.is_none_or(own)).map(|(at, _)| at).collect()
            })
            .collect()
    } else {
        Vec::new()
    };
    let candidates: Vec<Result<Vec<_>>> = par
        .iter(objects)
        .enumerate()
        .map(|(object_index, object)| {
            let known = |index: usize| known(object, index);
            // Keep each name's first use; most relocations repeat an import.
            let mut names = Vec::new();
            let mut seen = FxHashSet::default();
            let index = object.symbol_index();
            let every_undefined_is_listed = every_undefined_is_listed(object);
            if !gc && every_undefined_is_listed {
                let mut undefined: Vec<u32> = index
                    .undefined
                    .iter()
                    .copied()
                    .filter(|&at| id_of(object, at).is_none_or(|id| leading[id as usize].load(Relaxed)))
                    .collect();
                undefined.extend(&index.weaks);
                undefined.sort_unstable();
                for at in undefined {
                    let symbol = &object.symbols.at(at as usize);
                    if symbol.section_number != IMAGE_SYM_UNDEFINED || known(at as usize) {
                        continue;
                    }
                    let name = object.symbol_name(symbol);
                    if seen.insert(name) && !defined.contains_key(name) {
                        names.push(name);
                    }
                }
                return Ok(names);
            }
            if !gc {
                for (index, symbol) in object.symbols.iter().enumerate() {
                    if symbol.section_number != IMAGE_SYM_UNDEFINED || known(index) {
                        continue;
                    }
                    let name = object.symbol_name(&symbol);
                    if seen.insert(name) && !defined.contains_key(name) {
                        names.push(name);
                    }
                }
                return Ok(names);
            }
            // Relocations repeat a symbol (debug fields name a few section
            // symbols thousands of times): look at each symbol once, and only
            // at those that can need an import, which few objects have.
            let mut left = usize::MAX;
            if every_undefined_is_listed {
                left = wanted[object_index].len();
                if left == 0 {
                    return Ok(names);
                }
            }
            let mut visited = vec![every_undefined_is_listed; object.symbols.len()];
            if every_undefined_is_listed {
                wanted[object_index].iter().for_each(|&at| visited[at as usize] = false);
            }
            for (section_index, _) in placements[object_index].kept() {
                if left == 0 {
                    break;
                }
                for relocation in object.relocs(section_index) {
                    if visited.get(relocation.symbol.index()).is_some_and(|&seen| seen) {
                        continue;
                    }
                    let symbol = object.symbols.get(relocation.symbol.index()).with_context(|| {
                        format!(
                            "{}: relocation names symbol {} but the table has {}",
                            object.name,
                            relocation.symbol.get(),
                            object.symbols.len()
                        )
                    })?;
                    visited[relocation.symbol.index()] = true;
                    left -= 1;
                    if symbol.section_number == IMAGE_SYM_UNDEFINED && !known(relocation.symbol.index()) {
                        let name = object.symbol_name(&symbol);
                        if seen.insert(name) && !defined.contains_key(name) {
                            names.push(name);
                        }
                    }
                }
            }
            Ok(names)
        })
        .collect();
    // Indexed collection preserves first-use ordering of import slots/thunks.
    if ec {
        let mut selected = FxHashSet::default();
        for names in candidates {
            for name in names? {
                if selected.insert(name) {
                    select(name, selection, ec);
                }
            }
        }
        return Ok(());
    }
    // Most names lead to no import: C++'s are weak aliases of functions.
    let shared = &*selection;
    let found: Vec<Vec<_>> = (par.into_iter(candidates))
        .map(|names| Ok(names?.into_iter().filter_map(|name| import_of(name, shared)).collect()))
        .collect::<Result<_>>()?;
    for import in found.into_iter().flatten() {
        add_import(import, selection);
    }
    Ok(())
}

fn merge_traditional_imports<'a>(
    sections: &mut SectionPlan<'a>,
    needed: &[import::Needed],
    idata: &mut import::Idata,
    gnu_ld: bool,
) -> Result<Option<OutputSectionId>> {
    if idata.size == 0 {
        return Ok(None);
    }
    let Some(traditional) = sections.traditional_import.as_mut() else {
        return Ok(None);
    };
    let descriptor_size = idata.dir_size.checked_sub(20).context("short import table has no null descriptor")?;
    let descriptor_end =
        traditional.dir_size.checked_sub(20).context("traditional import table has no null descriptor")?;
    let descriptor_insert =
        traditional.dir_off.checked_add(descriptor_end).context("mixed import layout exceeds 64 bits")?;
    let output = &mut sections.outsecs[traditional.out.index()];
    let entry = idata.entry_width();
    let descriptor_growth = align_up(descriptor_size, output.align.max(entry));
    shift_placements(&mut sections.placements, traditional.out, descriptor_insert, descriptor_growth)?;
    output.size = output.size.checked_add(descriptor_growth).context("mixed import layout exceeds 64 bits")?;
    traditional.dir_size =
        traditional.dir_size.checked_add(descriptor_size).context("mixed import layout exceeds 64 bits")?;
    traditional.iat_off =
        traditional.iat_off.checked_add(descriptor_growth).context("mixed import layout exceeds 64 bits")?;

    let iat_insert =
        traditional.iat_off.checked_add(traditional.iat_size).context("mixed import layout exceeds 64 bits")?;
    let iat_growth = align_up(idata.iat_size, output.align.max(entry));
    shift_placements(&mut sections.placements, traditional.out, iat_insert, iat_growth)?;
    output.size = output.size.checked_add(iat_growth).context("mixed import layout exceeds 64 bits")?;
    traditional.iat_size =
        traditional.iat_size.checked_add(iat_growth).context("mixed import layout exceeds 64 bits")?;

    let body_offset = align_up(output.size, 8);
    *idata = import::plan_mixed(needed, descriptor_insert, iat_insert, body_offset, entry, gnu_ld)?;
    output.size = idata.size;
    output.align = output.align.max(8);
    output.has_raw = true;
    Ok(Some(traditional.out))
}

fn shift_placements(placements: &mut [Placements], output: OutputSectionId, start: u64, amount: u64) -> Result<()> {
    for object_placements in placements {
        for placement in object_placements.each_mut() {
            if !placement.dropped() && placement.out == output && placement.off >= start {
                placement.off = placement.off.checked_add(amount).context("mixed import layout exceeds 64 bits")?;
            }
        }
    }
    Ok(())
}
