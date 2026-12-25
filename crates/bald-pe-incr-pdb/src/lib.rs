//! Bring the PDB along with a re-placing patch: rebuild the changed
//! modules from their new layout, replace their section contributions and
//! procedure references, and move the image and PDB to a new GUID.
mod linker;
mod pdata;
use bald_coff::CoffObject;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_place::place::Layout;
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_incr_tables::headers::Headers;
use bald_pe_write_plan::{Def, OutSec, Placement};
use bald_pe_write_types::OutputSectionId;

/// The PDB a patch updates with the image: its bytes and page size.
#[derive(Clone, Copy)]
pub struct PdbInput<'p> {
    pub bytes: &'p [u8],
    /// The file `bytes` maps, which large streams are read from instead.
    pub file: Option<&'p std::fs::File>,
    pub page_size: Option<u32>,
    /// GNU ld's rule for public functions (`ModuleMetadata::code_publics`).
    pub code_publics: bool,
    /// The PDB has `S_COFFGROUP`s, as lld-link's has outside its MinGW mode.
    pub coff_groups: bool,
    /// The use-count tables (`bald_pdb_uses`) of the full link and patches.
    pub uses: Option<bald_pdb_uses::uses::UseTables<&'p [u8]>>,
    /// `/PDBSOURCEPATH`.
    pub source_path: Option<&'p str>,
    /// A GUID GNU `--build-id` fixed, which the patch keeps.
    pub fixed_guid: bool,
    /// The compiler PDBs (`/Zi`) that changed: each path and its bytes.
    pub servers: &'p [(&'p str, &'p [u8])],
}

/// Each output section's 1-based number in the section headers, or 0 if the
/// headers no longer list it.
pub fn section_numbers(state: &State, headers: &Headers) -> Vec<u16> {
    state.outputs.iter().map(|o| headers.section_at(o.rva).map_or(0, |(i, _)| i as u16 + 1)).collect()
}

pub struct PdbWrites {
    pub writes: Vec<(usize, Vec<u8>)>,
    pub len: usize,
    /// Each changed object's next PDB type state.
    pub states: Vec<(usize, Vec<u8>)>,
    /// Writes to the use-count tables: at offsets, and new lengths.
    pub uses: Option<bald_pdb_uses::uses::UseTables<bald_pdb_uses::uses::FileWrites>>,
}

/// Disjoint public edits for aliases outside the auto-import ledger.
#[derive(Default)]
pub struct AliasEdits {
    added: Vec<Vec<u8>>,
    retired: rustc_hash::FxHashSet<u128>,
}

impl AliasEdits {
    pub fn apply(self, retired: &mut rustc_hash::FxHashSet<u128>) -> Vec<Vec<u8>> {
        retired.extend(self.retired);
        self.added
    }
}

/// An /alternatename fallback can exist before its first caller. Only
/// retire a public if this patch owns all its previous object references.
pub fn alias_edits(state: &State, objects: &[(usize, CoffObject<'_>)]) -> AliasEdits {
    let Some(roots) = state.roots.as_ref().filter(|r| r.has_aliases()) else { return AliasEdits::default() };
    let mut aliases = rustc_hash::FxHashSet::default();
    let mut previous = rustc_hash::FxHashSet::default();
    // The auto-import ledger already publishes these names, including
    // their transitions between an IAT slot and a real provider.
    let pseudo = state.pseudo.as_deref().and_then(bald_pe_incr_pseudo_state::View::parse);
    for key in roots.alias_keys() {
        if pseudo.is_some_and(|view| view.aliases().get(key).is_some()) {
            continue;
        }
        aliases.insert(key);
        if let Some(users) = bald_pe_incr_live_users::users(state, key)
            && !users.objects.is_empty()
            && users.objects.iter().all(|owner| state.in_patch.contains(&(*owner as usize)))
        {
            previous.insert(key);
        }
    }
    if aliases.is_empty() {
        return AliasEdits::default();
    }
    let mut added = Vec::new();
    for (_, object) in objects {
        for symbol in &object.symbols {
            // An object's own weak external (clang's `??_E`) may be the
            // alias's only user as well as its declaration.
            if symbol.section_number == 0
                && matches!(
                    symbol.storage_class,
                    bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL | bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                )
            {
                let name = object.symbol_name(symbol);
                let key = name_key(name);
                if aliases.remove(&key) {
                    previous.remove(&key);
                    added.push(name.to_vec());
                }
            }
        }
    }
    AliasEdits { added, retired: previous }
}

/// The indices of `object`'s function symbols whose old addresses only jump to them
/// now. Their public symbols name the bodies, as the COFF symbol table does
/// and link.exe's incremental links do: otherwise a debugger gives the code
/// of one without other debug records its neighbour's name.
pub fn moved_functions(object: &CoffObject<'_>, layout: &Layout) -> impl Iterator<Item = usize> {
    let symbols = if layout.thunks.is_empty() { &[][..] } else { &object.symbols[..] };
    symbols.iter().enumerate().filter_map(|(i, symbol)| {
        (symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
            && layout.actual[i] != bald_pe_write_plan::NO_RVA
            && layout.actual[i] != layout.public[i])
            .then_some(i)
    })
}

#[inline(always)]
fn alias_publics<'a>(
    state: &State,
    numbers: &[u16],
    names: &'a [Vec<u8>],
) -> Result<Vec<(bald_pdb_model::PublicSymbol<'a>, u128)>, String> {
    // A weak or /alternatename public inherits its terminal definition's
    // COFF type. The address alone cannot distinguish co-located symbols.
    let mut aliases = Vec::new();
    if let Some(roots) = &state.roots {
        for name in names {
            let key = name_key(name);
            let (rva, out) = match state.resolve_key(key) {
                Some(Resolved::Defined { rva, out }) => (rva, out),
                // An import's slot or jump, or a table of the linker.
                Some(Resolved::Address(rva)) => {
                    let holds = |o: &bald_pe_incr_model::OutputState| (o.rva..o.rva + o.size).contains(&rva);
                    let Some(out) = state.outputs.iter().position(holds) else { continue };
                    (rva, out as u32)
                }
                Some(Resolved::Absolute(_) | Resolved::Gone) | None => continue,
            };
            let Some(&section) = numbers.get(out as usize).filter(|&&n| n != 0) else { continue };
            let target = roots.for_key(key).find_map(|root| {
                let bald_pe_incr_roots::Action::Alias(target) = root.action else { return None };
                Some(target)
            });
            let offset = (rva - state.outputs[out as usize].rva) as u32;
            let public = bald_pdb_model::PublicSymbol { name, section, offset, function: false };
            aliases.push((public, target.ok_or("missing PDB alias provider")?));
        }
    }
    Ok(aliases)
}

/// Whether the DBI stream (3) of `pdb` names an old or new FPO stream in
/// the optional debug header that ends it: x86 frame records listed by
/// RVA. None if unreadable.
fn has_frame_data(reader: &bald_pe_pdb::PatchReader<'_>, pdb: &[u8]) -> Option<bool> {
    let mut header = [0u8; 22];
    let mut at = 0;
    for (offset, length) in reader.ranges_from_end(3, header.len(), header.len())? {
        header[at..at + length].copy_from_slice(pdb.get(offset..offset + length)?);
        at += length;
    }
    let stream = |index: usize| u16::from_le_bytes([header[2 * index], header[2 * index + 1]]);
    Some(stream(0) != u16::MAX || stream(9) != u16::MAX)
}

pub struct Bindings<'a> {
    pub aliases: &'a [Vec<u8>],
    pub publics: &'a [(Vec<u8>, u64, u32)],
    pub common: &'a [bald_pe_incr_common::Change],
}
#[expect(clippy::too_many_arguments)]
pub fn update(
    par: &bald_par::Par,
    state: &State,
    headers: &Headers,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    image: &mut bald_pe_incr_image::image::Image<'_>,
    pdb_input: &PdbInput<'_>,
    sections: Option<&[u8]>,
    retired: &rustc_hash::FxHashSet<u128>,
    bindings: Bindings<'_>,
    phase: &mut dyn FnMut(&str),
) -> Result<PdbWrites, String> {
    let imported = bindings.publics;
    let pseudo = state.pseudo.as_deref().and_then(bald_pe_incr_pseudo_state::View::parse);
    let pdb = pdb_input.bytes;
    let guid_at =
        bald_pe_incr_directories::guid::offset(image.base(), headers).ok_or("the image has no CodeView record")?;
    let old_guid: [u8; 16] = image.base()[guid_at..guid_at + 16].try_into().unwrap();
    let reader = bald_pe_pdb::PatchReader::new(pdb).ok_or("the PDB is unreadable")?;
    let pdb_guid = reader.guid_offset().ok_or("the PDB is unreadable")?;
    if pdb.get(pdb_guid..pdb_guid + 16) != Some(&old_guid[..]) {
        return Err("the PDB does not match the image".into());
    }
    // x86 frame data (the DBI's FPO streams) lists frames by RVA, which a
    // patch does not rewrite: relink in full rather than leave records
    // that describe the old code to debuggers walking the stack.
    if has_frame_data(&reader, pdb) != Some(false) {
        return Err("a patch does not update the PDB's x86 frame data".into());
    }
    // Output sections in header order give the PDB's section numbers.
    let numbers = section_numbers(state, headers);
    let aliases = alias_publics(state, &numbers, bindings.aliases)?;
    let outsecs: Vec<OutSec> = state
        .outputs
        .iter()
        .zip(&numbers)
        .map(|(o, &number)| {
            let raw = headers.sections.get(usize::from(number.wrapping_sub(1))).map_or(0, |h| u64::from(h.raw_size));
            OutSec {
                number: std::num::NonZeroU16::new(number),
                name: o.name.clone(),
                chars: o.chars,
                align: 1,
                size: o.size,
                rva: o.rva,
                file_off: o.file_off,
                has_raw: raw != 0,
                initialized_size: Some(raw),
            }
        })
        .collect();
    let mut modules = Vec::with_capacity(objects.len());
    for ((index, object), layout) in objects.iter().zip(layouts) {
        let mut placements =
            vec![
                Placement { disposition: bald_pe_write_plan::Disposition::Discarded, ..Default::default() };
                object.sections.len()
            ];
        let mut contributions = Vec::new();
        for p in &layout.placed {
            placements[p.section] = Placement {
                out: OutputSectionId::from_u32(p.out),
                off: p.off,
                disposition: Default::default(),
                folded: false,
                local_only: false,
                script_sequence: 0,
            };
            let header = &object.sections[p.section];
            let size = header.contribution_size();
            let number = numbers[p.out as usize];
            if number == 0 {
                continue;
            }
            contributions.push(bald_pdb_model::Contribution {
                module: u16::try_from(*index).map_err(|_| "too many PDB modules")?,
                section: number,
                offset: u32::try_from(p.off).map_err(|_| "a contribution is past 4 GiB")?,
                size,
                characteristics: header.characteristics,
                data_crc: bald_pdb_model::data_crc(object.data, header.pointer_to_raw_data, header.size_of_raw_data),
            });
        }
        let module = u16::try_from(*index).map_err(|_| "too many PDB modules")?;
        contributions.extend(pdata::contributions(state, image, object, layout, &numbers, module));
        // The object's own definitions, at their new addresses.
        let defs: Vec<(&[u8], Def)> = object
            .symbols
            .iter()
            .enumerate()
            .filter(|(i, s)| {
                s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && layout.actual[*i] != bald_pe_write_plan::NO_RVA
            })
            .filter_map(|(i, s)| {
                let out = layout.outs.get(s.section_number as usize - 1).copied().flatten()?;
                Some((object.symbol_name(s), Def::synthetic(layout.actual[i], OutputSectionId::from_u32(out))))
            })
            .collect();
        let defs = bald_pe_names::names::NameMap::from_groups(par, &[defs], |_, _| {});
        let mut input = bald_pe_write_debug::collect_pdb_modules_with_metadata(
            par,
            std::slice::from_ref(object),
            &[placements.into()],
            &defs,
            &bald_pe_local_rvas::LocalRvas::listed(vec![layout.actual.clone()]),
            &outsecs,
            bald_pe_write_debug::ModuleMetadata {
                collected: None,
                source_names: None,
                record_patches: false,
                relocation_target: &|_, reloc| bald_pe_incr_emit::debug_target(state, object, layout, reloc.symbol),
                image_base: state.image_base,
                patch_inputs: None,
                comdats: None,
                public_sources: Some(&[Vec::new()]),
                code_publics: false,
            },
        )
        .map_err(|e| format!("{}: {e:#}", object.name))?
        .pop()
        .ok_or("no PDB module was built")?;
        // Only a full link prints what it warns about.
        if let Some(warning) = input.warnings.first() {
            return Err(format!("{}: {warning}", object.name));
        }
        if !input.frame_data.is_empty() || !input.old_fpo.is_empty() {
            return Err(format!("{}: a patch does not add x86 frame data to the PDB", object.name));
        }
        let archives = state.archives.iter().map(|(path, _)| path.as_str());
        bald_pe_write_types::name_as_full_link(&mut input, archives, pdb_input.source_path);
        // Names the patch defines anew get public symbols, and the first
        // module takes the imports it bound, as the full link names them: a
        // jump in code is a function, an address slot is data.
        let imports = if modules.is_empty() { imported } else { &[] };
        // GNU ld's `--pdb` takes a public's section rather than its type.
        let code = |out: u32| {
            (state.outputs.get(out as usize)).is_some_and(|o| o.chars & bald_coff_types::IMAGE_SCN_CNT_CODE != 0)
        };
        let imported = imports.iter().map(|(name, rva, out)| {
            let key = name_key(name);
            // COMMONs and IAT slots remain data when merged into code. Only
            // an actual imported function thunk, or an alias of one, receives
            // a function public.
            let imported = pseudo.and_then(|view| view.aliases().get(key)).map_or(key, |alias| alias.base);
            let function = matches!(state.resolve_key(key), Some(Resolved::Address(_)))
                && state
                    .importable
                    .names
                    .binary_search_by_key(&imported, |entry| entry.0)
                    .ok()
                    .is_some_and(|at| state.importable.entry(at).is_thunk());
            let alias_function = pdb_input.code_publics
                && code(*out)
                && matches!(state.resolve_key(key), Some(Resolved::Defined { .. }))
                && pseudo.and_then(|view| view.aliases().get(key)).is_some_and(|alias| alias.source != alias.base);
            (name, *rva, *out, function || alias_function)
        });
        let moved = moved_functions(object, layout).filter_map(|i| {
            let symbol = &object.symbols[i];
            let out = layout.outs.get(symbol.section_number as usize - 1).copied().flatten()?;
            let function = pdb_input.code_publics || bald_coff_types::is_function_type(symbol.sym_type);
            Some((object.symbol_name(symbol), layout.actual[i], out, function))
        });
        let publics: Vec<bald_pdb_model::PublicSymbol<'_>> = (layout.new_names.iter())
            .map(|(name, rva, out, function)| {
                let function = if pdb_input.code_publics { code(*out) } else { *function };
                (name, *rva, *out, function)
            })
            .chain(imported)
            .map(|(name, rva, out, function)| (name.as_slice(), rva, out, function))
            .chain(moved)
            .filter_map(|(name, rva, out, function)| {
                let number = *numbers.get(out as usize)?;
                let o = &state.outputs[out as usize];
                (number != 0).then(|| bald_pdb_model::PublicSymbol {
                    name,
                    section: number,
                    offset: (rva - o.rva) as u32,
                    function,
                })
            })
            .collect();
        modules.push((*index, input, contributions, publics));
    }
    phase("pe-replace-pdb-modules");
    let detail_state =
        |index: usize| -> &[u8] { state.objects[index].detail.as_ref().map_or(&[], |d| d.pdb_state.as_slice()) };
    let mut guid_input = old_guid.to_vec();
    for (index, _) in objects {
        guid_input.extend_from_slice(&state.objects[*index].digest);
    }
    let guid = if pdb_input.fixed_guid {
        old_guid
    } else {
        bald_pe_incr_directories::guid::hashed(state)
            .unwrap_or_else(|| twox_hash::XxHash3_128::oneshot(&guid_input).to_le_bytes())
    };
    // Names the changed objects stopped defining lose their public symbols.
    let retire = |name: &[u8]| retired.contains(&name_key(name));
    let retire = (!retired.is_empty()).then_some(&retire as bald_pdb_globals::globals::Retired<'_>);
    // Each changed object's PDB module: those before it have one each, but
    // for the linker's own objects, which lead, and bitcode inputs.
    let hidden = bald_pe_write_types::pdb_hidden_objects(state.objects.iter().map(|o| o.name.as_str()));
    let mut numbered: rustc_hash::FxHashMap<usize, usize> = objects.iter().map(|(index, _)| (*index, 0)).collect();
    let listed = (state.objects.iter().enumerate().skip(hidden)).filter(|(_, object)| !object.no_pdb_module);
    let mut placed = 0;
    for (module, (index, _)) in listed.enumerate() {
        if placed == numbered.len() {
            break;
        }
        if let Some(slot) = numbered.get_mut(&index) {
            *slot = module;
            placed += 1;
        }
    }
    if placed != numbered.len() {
        return Err("a patch changed an object the PDB has no module for".into());
    }
    let changes: Vec<_> = modules
        .into_iter()
        .map(|(index, input, contributions, publics)| bald_pdb_incremental::incremental::Change {
            module: numbered[&index],
            input,
            state: detail_state(index),
            sizes: Vec::new(),
            data_crcs: Vec::new(),
            contributions: Some(contributions),
            publics,
            retired: retire,
        })
        .collect();
    let library = |path: &str| match pdb_input.source_path {
        Some(base) => bald_pe_write_types::pdb_absolute_path(base, path),
        None => std::path::absolute(path).map_or_else(|_| path.to_owned(), |path| path.display().to_string()),
    };
    let mut linker = linker::edits(state, &numbers, objects, layouts, image, imported, &library, pdb_input.coff_groups);
    linker::common(state, &numbers, bindings.common, &mut linker, pdb_input.coff_groups)?;
    let patched = linker::Patched(image);
    let patched = bald_pe_pdb_chunks::Image::parse(&patched);
    let kept = |jump: &_| patched.as_ref().is_some_and(|image| linker::has_jump(state, image, jump));
    let jumps = bald_pdb_incremental_jumps::Jumps {
        new: patched.as_ref().map_or_else(Vec::new, |image| linker::jumps(state, layouts, image)),
        kept: Some(&kept),
    };
    phase("pe-replace-pdb-linker");
    let replacing = bald_pdb_incremental::incremental::Replacing {
        uses: pdb_input.uses,
        linker,
        jumps,
        moved: pdata::moved_all(par, state, headers, image, &numbers),
        servers: pdb_input.servers.to_vec(),
    };
    let section_names: Vec<_> = if sections.is_some() {
        state.outputs.iter().zip(&numbers).map(|(output, &number)| (number, output.name.as_slice())).collect()
    } else {
        Vec::new()
    };
    let sections =
        sections.map(|headers| bald_pdb_incremental_edits::sections::Sections { headers, names: &section_names });
    let update = bald_pdb_incremental::incremental::prepare_with_aliases(
        par,
        (pdb, pdb_input.file),
        guid,
        &changes,
        sections,
        pdb_input.page_size,
        replacing,
        (!aliases.is_empty()).then_some(bald_pdb_globals::globals::PublicAliases { symbols: aliases, name_key }),
        phase,
    )
    .map_err(|e| format!("the PDB update is outside the recorded proof: {e:#}"))?;
    // Changed type graphs only append records, so no other module's type
    // proof moves.
    let mut new_states: rustc_hash::FxHashMap<usize, Vec<u8>> = update.states.into_iter().collect();
    let advanced: Vec<(usize, Vec<u8>)> = objects
        .iter()
        .map(|(index, object)| {
            let next = match new_states.remove(&numbered[index]) {
                Some(next) => next,
                None if detail_state(*index).is_empty() => Vec::new(),
                None => bald_pdb_incremental_state::state::advance_state(
                    detail_state(*index),
                    &bald_pdb_incremental_edits::edits::type_digest(
                        object.codeview_types().map_err(|error| error.to_string())?,
                    ),
                )
                .ok_or("unreadable PDB type state")?,
            };
            Ok((*index, next))
        })
        .collect::<Result<_, String>>()?;
    image.write(guid_at, &guid)?;
    Ok(PdbWrites { writes: update.writes, len: update.len, states: advanced, uses: update.uses })
}
