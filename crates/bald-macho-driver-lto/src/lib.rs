use bald_macho_driver_archive::{order, visibility};
use bald_macho_name_map::{NameMap, NameSet};
use std::io::Write as _;
mod archive;
#[cfg(test)]
mod tests;
use bald_macho_driver_archive::lto::Symbols as LtoModuleSymbols;

use anyhow::{Context, Result};
use bald_input_load::{InputContext, mmap_input};
use bald_llvm_lto::native::{NativeInput, NativeLink};
use bald_llvm_lto::{ModuleSymbolKind, Session};
use bald_macho_driver_paths::default_lto_library;
use bald_macho_input as macho_input;
use bald_macho_load_types::{LoadRequest, LoadedState};
use bald_macho_names::{NameId, NameTable};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

type DylibExports<'link, 'a> = dyn FnMut(&LoadedState<'link>, &[&[u8]]) -> Result<FxHashMap<Vec<u8>, usize>> + 'a;

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn run_lto<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    state: &mut LoadedState<'link>,
    request: &LoadRequest<'_, '_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    roots: &[&[u8]],
    phase: &mut dyn FnMut(&str),
    dylib_exports: &mut DylibExports<'link, '_>,
    autolink: &mut dyn FnMut(&mut LoadedState<'link>) -> Result<bool>,
) -> Result<()> {
    if state.bitcode.is_empty() && state.bitcode_members.is_empty() {
        return Ok(());
    }
    Session::require_support()?;
    let mut settings = bald_macho_lto_settings::settings(request.options)?;
    let index_only = settings.adapter.index_only.enabled();
    settings.adapter.regular_object = index_only && request.options.object_path_lto.is_some();
    // An incremental link naming no ThinLTO cache keeps one beside its relink cache.
    // A cached module skips the backend, and what it would report.
    let reports = settings.adapter.debug_pass_manager
        || (request.common.llvm_options.iter().chain(&settings.backend))
            .any(|option| bald_lto_cache_dir::reports_modules(option));
    let wants_cache =
        request.incremental && request.options.lto_cache.is_none() && !settings.adapter.emit_llvm && !reports;
    let chosen_cache = bald_lto_cache_dir::beside(wants_cache && !index_only, input_context.cache_read().cache_path());
    if chosen_cache.is_some() {
        settings.adapter.use_own_cache();
    }
    // Archive members load in the order references ask for them, not the order
    // they stand in, so any member may need its place in the read order.
    let members = !state.bitcode_members.is_empty() || !state.archive_members.is_empty();
    let mut eager = (index_only || members).then(|| {
        state
            .bitcode
            .iter()
            .map(|input| input.bytes().as_ptr() as usize)
            .chain(state.objects.iter().map(|object| object.data.as_ptr() as usize))
            .collect::<FxHashSet<_>>()
    });
    let mut unsupported_apple = None;
    let library = match request.options.lto_library.clone() {
        Some(library) => Some(library),
        None => {
            // Unselected archive members need not have an installed LLVM release.
            let producer = |input: &NativeInput<'_>| bald_llvm_irsymtab::producer_major(input.bytes());
            let inputs = state.bitcode.iter().filter_map(producer).max();
            let apple = |input: &NativeInput<'_>| bald_llvm_irsymtab::apple_producer(input.bytes());
            let input_apple = state.bitcode.iter().any(apple);
            let members = || state.bitcode_members.iter().map(|(_, input)| input);
            let all = inputs.max(members().filter_map(producer).max());
            let all_apple = input_apple || members().any(apple);
            let library = match default_lto_library(all, all_apple) {
                Err(error) if inputs < all || input_apple != all_apple => {
                    match default_lto_library(inputs, input_apple) {
                        Ok(Some(library)) => {
                            unsupported_apple = all_apple.then(|| error.to_string());
                            Some(library)
                        }
                        _ => return Err(error),
                    }
                }
                found => found?,
            };
            if let Some(library) = &library
                && input_context.verbose()
            {
                let _ = writeln!(std::io::stderr(), "bald: using libLTO {}", library.display());
            }
            library
        }
    }
    .ok_or_else(|| anyhow::anyhow!("this link has LLVM bitcode inputs but no LTO library; pass --lto-library"))?;
    mmap_input(par, input_context, &library)?;
    let backend = [request.common.llvm_options.as_slice(), &settings.backend].concat();
    let lto = Session::open_with_options(&library, &backend)?;
    mmap_input(par, input_context, lto.runtime().image())?;
    // Cache category metadata only for ObjC in this immutable arena/libLTO session.
    let mut objc_members: Option<Box<FxHashMap<(usize, usize), u8>>> = request.options.objc_load.then(Default::default);
    let mut native_visible = FxHashSet::default();
    // LLVM does not name every libcall its code generation adds (`___bzero`;
    // libLTO's C API names none): keep what an earlier round's generated code
    // referenced and only bitcode defines.
    let mut generated_references = std::collections::BTreeSet::new();
    // The native names generated code refers to, which keep what they reach.
    let mut generated_uses = FxHashSet::<Vec<u8>>::default();
    let mut selected_before = false;
    // An archive member that only generated code needs changes nothing LLVM is
    // given: the next round then uses the same objects again.
    let mut last = bald_llvm_lto_policy::last::Last::default();
    let mut last_objects = Vec::<&'link [u8]>::new();
    loop {
        select_bitcode_archive_members(
            par,
            state,
            std::mem::replace(&mut selected_before, true),
            roots,
            &lto,
            objc_members.as_deref_mut(),
            request,
            dylib_exports,
        )?;
        if bald_macho_lto_tentative::load_overrides(state, &lto)? {
            continue;
        }
        if let Some(error) = &unsupported_apple
            && state.bitcode.iter().any(|input| bald_llvm_irsymtab::apple_producer(input.bytes()))
        {
            anyhow::bail!("{error}");
        }
        for module in &state.bitcode {
            let text = std::str::from_utf8(module.linker_options(&lto)?)?;
            let mut tokens = text.split_ascii_whitespace();
            while let Some(option) = tokens.next() {
                if option == "-framework" {
                    if let Some(name) = tokens.next() {
                        state.extra_linker_options.push(vec![option.to_owned(), name.to_owned()]);
                    }
                } else if option.starts_with("-l") {
                    state.extra_linker_options.push(vec![option.to_owned()]);
                }
            }
        }
        let before_autolink = state.bitcode.len();
        let before_native_autolink = state.objects.len();
        if autolink(state)? {
            if let Some(eager) = &mut eager {
                eager.extend(state.bitcode[before_autolink..].iter().map(|input| input.bytes().as_ptr() as usize));
                eager
                    .extend(state.objects[before_native_autolink..].iter().map(|object| object.data.as_ptr() as usize));
            }
            continue;
        }
        let native_count = state.objects.len();
        if state.bitcode.is_empty() {
            return Ok(());
        }
        // An archive may contain bitcode without the link selecting any of it.
        if let Some(profile) = settings.adapter.profiles.as_deref_mut()
            && profile.fingerprint.is_none()
        {
            bald_lto_profile::prepare(
                profile,
                |path| input_context.resolve(&input_context.remap_path(path)).into_owned(),
                |path| mmap_input(par, input_context, path),
            )?;
        }
        if index_only && let Some(order) = &state.input_order {
            state
                .bitcode
                .sort_by_key(|input| order.get(&(input.bytes().as_ptr() as usize)).map(|&(position, _)| position));
        }
        let mut read_ranks = FxHashMap::default();
        if !index_only && let Some(eager) = &eager {
            order::indices(state, &lto, eager, roots, request.options.objc_load, Some(&mut read_ranks))?;
            let rank = |data: *const u8| read_ranks.get(&(data as usize)).copied().unwrap_or(usize::MAX);
            state.bitcode.sort_by_key(|input| rank(input.bytes().as_ptr()));
            state.objects.sort_by_key(|object| rank(object.data.as_ptr()));
        }
        let (visible_weak, strong_references) = bald_macho_lto_weak::select(
            state,
            &lto,
            (!read_ranks.is_empty()).then_some(&read_ranks),
            request.options.exported_symbols.is_some() || request.options.reexported_symbols.is_some(),
            request.incremental,
        )?;
        native_visible.extend(visible_weak);
        let hidden = visibility::hidden_definitions(state, &lto)?;
        let bitcode_count = state.bitcode.len();
        let tuning = settings.adapter.save_temps.then(|| bald_llvm_lto_types::Tuning {
            save_macho_objects: true,
            save_temps: Some(bald_llvm_lto_types::SaveTemps {
                output: request.common.output.clone(),
                stages: Vec::new(),
            }),
            ..Default::default()
        });
        let options = bald_llvm_lto_types::CompileOptions {
            threads: settings.threads.unwrap_or_else(rayon::current_num_threads),
            cache_dir: request.options.lto_cache.as_deref().or(chosen_cache.as_deref()),
            backend: &backend,
            tuning: tuning.as_ref(),
        };
        let (native, commons) = {
            let mut native = std::collections::BTreeSet::new();
            let mut commons = std::collections::BTreeSet::new();
            for object in &mut state.objects {
                for index in 0..object.symbols.len() {
                    let symbol = object.symbols[index];
                    // Losing weak bodies still vote on the prevailing native copy's visibility.
                    if !symbol.is_stab()
                        && symbol.is_ext()
                        && symbol.is_weak_def()
                        && (symbol.is_private_ext() || symbol.n_desc & bald_macho_types::N_WEAK_REF != 0)
                        && native_visible.contains(object.sym_name(&symbol))
                    {
                        object.symbols[index].n_type &= !bald_macho_types::N_PEXT;
                        object.symbols[index].n_desc &= !bald_macho_types::N_WEAK_REF;
                    }
                    if !object.is_lto_weak_loser(index)
                        && !symbol.is_stab()
                        && symbol.is_ext()
                        && (!symbol.is_undef() || symbol.is_common())
                    {
                        // A tentative definition needs an external IR body but
                        // cannot prevail over it, even when that body is weak.
                        let definitions = if symbol.is_common() { &mut commons } else { &mut native };
                        definitions.insert(std::str::from_utf8(object.sym_name(&symbol))?.to_owned());
                    }
                }
            }
            (native, commons)
        };
        let bitcode = match eager.as_ref().filter(|_| index_only) {
            Some(eager) => order::indices(state, &lto, eager, roots, request.options.objc_load, None)?,
            None => state.bitcode.iter().collect(),
        };
        let mut compilation = lto.native_link(&bitcode, options).with_adapter_options(settings.adapter.clone());
        let explicit = request.options.lto_adapter.as_deref();
        let worker = match compilation.adapter(explicit, input_context.verbose(), |path| {
            bald_input_probe::record_file_probe(par, input_context, path)
        }) {
            Ok(worker) => Some(worker),
            // Xcode ships no LLVM headers for a helper; use libLTO directly.
            Err(error) if explicit.is_none() && !settings.need_helper() && NativeLink::no_matching_adapter(&error) => {
                if input_context.verbose() {
                    let _ = writeln!(std::io::stderr(), "bald: using libLTO C API without a helper: {error:#}");
                }
                None
            }
            Err(error) => return Err(error),
        };
        let mut auto_hidden: FxHashMap<&[u8], bool> = FxHashMap::default();
        // libLTO's module merge gives a name its most restrictive visibility,
        // but a strong default definition prevails over weak hidden copies.
        let mut strong_default: FxHashSet<&[u8]> = FxHashSet::default();
        let objects = {
            let live =
                bald_macho_lto_live::live_references(par, state, native_count, request, roots, &generated_uses, &lto)?;
            let preserve = lto_preserve_set(state, request, roots, &lto, live.as_ref())?;
            let mut visible =
                preserve.iter().map(|name| Ok(std::str::from_utf8(name)?.to_owned())).collect::<Result<Vec<_>>>()?;
            visible.extend(commons);
            visible.extend(generated_references.iter().cloned());
            let visible_names: FxHashSet<_> = visible.iter().map(String::as_bytes).collect();
            let mut interposable = Vec::new();
            for module in &state.bitcode {
                for (name, flags) in &module.metadata(&lto)?.symbols {
                    if flags & 0x700 == 0x100
                        && matches!(flags & 0x3800, 0x1800 | 0x2000)
                        && visible_names.contains(name.as_slice())
                    {
                        strong_default.insert(name.as_slice());
                    }
                    if flags & 0x700 == 0x300 {
                        let may_hide = !native_visible.contains(name.as_slice())
                            && matches!(flags & 0x3800, 0x800 | 0x1000 | 0x2800);
                        auto_hidden.entry(name.as_slice()).and_modify(|hidden| *hidden &= may_hide).or_insert(may_hide);
                    }
                    if (request.options.flat_namespace || matches!(flags & 0x700, 0x200 | 0x300))
                        && !matches!(flags & 0x3800, 0x800 | 0x1000)
                        && (flags & 0x700 == 0x300 || visible_names.contains(name.as_slice()))
                    {
                        interposable.push(std::str::from_utf8(name)?.to_owned());
                    }
                }
                // Module assembly can give a name an absolute address, out of
                // reach of the PC-relative code a local definition allows.
                if worker.is_some() {
                    let assembly = bald_llvm_assembly_symbols::assembly_symbols(module.bytes());
                    for (name, _) in assembly.into_iter().filter(|&(_, defined)| defined) {
                        interposable.push(std::str::from_utf8(name)?.to_owned());
                    }
                }
            }
            match &worker {
                Some(worker) => compilation.compile_adapter::<true>(
                    worker,
                    bald_llvm_lto_types::NativeSymbols {
                        native_prevailing: true,
                        linker_redefined: false,
                        definitions: &native.into_iter().collect::<Vec<_>>(),
                        visible: &visible,
                        interposable: &interposable,
                    },
                    (!reports).then_some(&mut last),
                ),
                // Keep native definitions external for final arbitration.
                None => {
                    let keep = visible.iter().chain(&native);
                    compilation.compile_liblto(&keep.map(|name| name.as_bytes()).collect::<Vec<_>>()).map(Some)
                }
            }
            .map_err(|error| {
                let duplicate = format!("{error:#}").contains("duplicate LLVM symbol: ");
                // LLVM's own error names the first of the two inputs alone.
                let named = duplicate.then(|| {
                    let inputs = state.bitcode.iter().filter_map(|input| {
                        Some((input.name().unwrap_or("<bitcode>"), &input.metadata(&lto).ok()?.symbols))
                    });
                    bald_macho_symbol_errors::bitcode_duplicates(
                        inputs,
                        request.options.demangle,
                        diagnostics.error_limit(),
                    )
                });
                named.flatten().unwrap_or(error)
            })?
        };
        // Each round's objects have their own addresses, which identify them.
        last_objects = objects
            .unwrap_or_else(|| last_objects.iter().map(|object| object.to_vec()).collect())
            .into_iter()
            .map(|object| input_context.storage().retain(object).as_slice())
            .collect();
        let objects = &last_objects;
        for warning in lto.take_warnings() {
            diagnostics.warn(format_args!("{warning}"));
        }
        // An index-only link may still emit a regular native object.
        if index_only {
            if let Some(path) = &request.options.object_path_lto {
                let bytes = *objects.first().context("missing regular LTO object")?;
                let path = bald_llvm_lto_types::ObjectOrdinal(0).macho_path(path, false);
                state.lto_objects.push((path, bytes));
            }
            return Ok(());
        }
        // ld64.lld writes the final task's module for --lto-emit-llvm.
        if settings.adapter.emit_llvm {
            state.lto_emitted = Some(*objects.last().context("LTO emitted no bitcode")?);
            return Ok(());
        }
        let multiple = objects.len() > 1;
        // Bitcode does not say that module assembly made a name
        // `.private_extern`; the generated object does. Read on first need.
        let assembly = std::cell::OnceCell::new();
        let assembly_only = |name: &[u8]| {
            let modules = &state.bitcode;
            assembly.get_or_init(|| visibility::assembly_definitions(modules, &lto)).contains(name)
        };
        for (i, &generated) in objects.iter().enumerate() {
            let path = request
                .options
                .object_path_lto
                .as_ref()
                .map(|path| bald_llvm_lto_types::ObjectOrdinal(i).macho_path(path, multiple));
            let name = path.as_ref().map_or_else(|| format!("<lto:{i}>"), |p| p.display().to_string());
            if let Some(path) = path {
                state.lto_objects.push((path, generated));
            }
            let mut object = macho_input::parse_bytes(name, generated).map_err(bald_error_core::Error::into_anyhow)?;
            object.lto_generated = true;
            for index in 0..object.symbols.len() {
                let symbol = &object.symbols[index];
                if symbol.is_ext()
                    && symbol.is_undef()
                    && !symbol.is_common()
                    && symbol.n_desc & bald_macho_types::N_WEAK_REF != 0
                    && strong_references.contains(object.sym_name(symbol))
                {
                    object.symbols[index].n_desc &= !bald_macho_types::N_WEAK_REF;
                }
                let symbol = &object.symbols[index];
                // Restore canBeOmittedFromSymbolTable for intersection with native copies.
                if symbol.is_ext()
                    && symbol.is_weak_def()
                    && let Some(&may_hide) = auto_hidden.get(object.sym_name(symbol))
                {
                    if may_hide {
                        object.symbols[index].n_desc |= bald_macho_types::N_WEAK_REF;
                    } else if !(symbol.is_private_ext() && assembly_only(object.sym_name(symbol))) {
                        object.symbols[index].n_desc &= !bald_macho_types::N_WEAK_REF;
                        object.symbols[index].n_type &= !bald_macho_types::N_PEXT;
                    }
                }
                let symbol = &object.symbols[index];
                if symbol.is_ext()
                    && symbol.is_private_ext()
                    && !symbol.is_weak_def()
                    && symbol.is_defined_sect()
                    && strong_default.contains(object.sym_name(symbol))
                    && !assembly_only(object.sym_name(symbol))
                {
                    object.symbols[index].n_type &= !bald_macho_types::N_PEXT;
                }
                let symbol = &object.symbols[index];
                if symbol.is_ext()
                    && (symbol.is_defined_sect() || symbol.is_common() || symbol.is_absolute())
                    && hidden.contains(object.sym_name(symbol))
                {
                    object.symbols[index].n_type |= bald_macho_types::N_PEXT;
                }
            }
            state.objects.push(object);
        }
        let generated_end = state.objects.len();
        // Include internalized IR providers so generated references retain archive precedence.
        select_bitcode_archive_members(
            par,
            state,
            true,
            roots,
            &lto,
            objc_members.as_deref_mut(),
            request,
            dylib_exports,
        )?;
        let selected = state.objects.len() != generated_end || state.bitcode.len() != bitcode_count;
        let mut dropped = dropped_definitions(state, native_count..generated_end, &lto)?;
        let uses = native_uses(state, native_count..generated_end, &generated_uses, &lto)?;
        if !selected && !uses.is_empty() {
            let before =
                bald_macho_lto_live::live_references(par, state, native_count, request, roots, &generated_uses, &lto)?;
            generated_uses.extend(uses);
            let after =
                bald_macho_lto_live::live_references(par, state, native_count, request, roots, &generated_uses, &lto)?;
            if let (Some(before), Some(after)) = (before, after) {
                let joined: FxHashSet<_> = after.difference(&before).copied().collect();
                dropped.extend(undefined_bitcode(state, joined, &lto)?);
            }
        }
        // Kept already and still not emitted: another round would not help.
        dropped.retain(|name| !generated_references.contains(name));
        if !selected && dropped.is_empty() {
            break;
        }
        // Reoptimize with newly selected inputs, or with the definitions the
        // generated code needs; replace only generated objects.
        generated_references.extend(dropped);
        state.objects.drain(native_count..generated_end);
        state.lto_objects.clear();
    }
    bald_macho_lto_weak::hide_archives(state, &native_visible);
    phase("lto");
    Ok(())
}

/// The names `generated` objects refer to that no object defines, though
/// bitcode does: LTO dropped the definition before code generation called it.
fn dropped_definitions(
    state: &LoadedState<'_>,
    generated: std::ops::Range<usize>,
    lto: &Session,
) -> Result<Vec<String>> {
    undefined_bitcode(
        state,
        state.objects[generated].iter().flat_map(|object| external_names(object, true)).collect(),
        lto,
    )
}

/// Of `undefined`, the names bitcode defines and no object does.
fn undefined_bitcode(state: &LoadedState<'_>, undefined: FxHashSet<&[u8]>, lto: &Session) -> Result<Vec<String>> {
    let mut dropped = FxHashSet::<&[u8]>::default();
    for module in &state.bitcode {
        for (name, flags) in &module.metadata(lto)?.symbols {
            if !matches!(flags & 0x700, 0x400 | 0x500) && flags & 0x3800 != 0x800 {
                dropped.extend(undefined.get(name.as_slice()));
            }
        }
    }
    if !dropped.is_empty() {
        for name in state.objects.iter().flat_map(|object| external_names(object, false)) {
            dropped.remove(name);
        }
    }
    dropped.into_iter().map(|name| Ok(std::str::from_utf8(name)?.to_owned())).collect()
}

/// The names `generated` objects refer to that native ones define, and that
/// neither bitcode nor `known` names: code generation chose them itself.
fn native_uses(
    state: &LoadedState<'_>,
    generated: std::ops::Range<usize>,
    known: &FxHashSet<Vec<u8>>,
    lto: &Session,
) -> Result<Vec<Vec<u8>>> {
    let natives = &state.objects[..generated.start];
    let undefined: FxHashSet<&[u8]> =
        state.objects[generated].iter().flat_map(|object| external_names(object, true)).collect();
    let mut uses: FxHashSet<&[u8]> = natives
        .iter()
        .flat_map(|object| external_names(object, false))
        .filter(|name| undefined.contains(name) && !known.contains(*name))
        .collect();
    for module in state.bitcode.iter().take(if uses.is_empty() { 0 } else { usize::MAX }) {
        for (name, _) in &module.metadata(lto)?.symbols {
            uses.remove(name.as_slice());
        }
    }
    Ok(uses.into_iter().map(<[u8]>::to_vec).collect())
}

/// The external names `object` refers to, or those it defines.
fn external_names<'a>(object: &'a macho_input::MachoObject<'_>, undefined: bool) -> impl Iterator<Item = &'a [u8]> {
    let symbols = object
        .symbols
        .iter()
        .filter(move |symbol| !symbol.is_stab() && symbol.is_ext() && symbol.is_undef() == undefined);
    symbols.map(|symbol| object.sym_name(symbol))
}

#[expect(clippy::too_many_arguments, reason = "the selection reads the whole link's inputs and options")]
fn select_bitcode_archive_members<'link>(
    par: &bald_par::Par,
    state: &mut LoadedState<'link>,
    selected_before: bool,
    roots: &[&[u8]],
    lto: &Session,
    objc: Option<&mut FxHashMap<(usize, usize), u8>>,
    request: &LoadRequest<'_, '_>,
    dylib_exports: &mut DylibExports<'link, '_>,
) -> Result<()> {
    if state.bitcode_members.is_empty() && state.archive_members.is_empty() {
        return Ok(());
    }
    let mut names = NameTable::default();
    let mut eager = archive::eager(state, &mut names, lto)?;
    if selected_before {
        archive::read_already(&mut eager);
    }
    for root in roots {
        intern_lto_name(&mut names, root)?;
    }
    let mut symbols: Vec<LtoModuleSymbols> = state
        .bitcode_members
        .iter()
        .map(|(_, module)| intern_lto_module_symbols(&mut names, lto, module))
        .collect::<Result<_>>()?;
    let bitcode_count = symbols.len();
    for member in &state.archive_members {
        let native = member.symbols();
        symbols.push(LtoModuleSymbols {
            defined: native
                .defined
                .iter()
                .map(|name| intern_lto_name(&mut names, name.bytes()))
                .collect::<Result<_>>()?,
            undefined: native
                .undefined
                .iter()
                .map(|name| intern_lto_name(&mut names, name.bytes()))
                .collect::<Result<_>>()?,
        });
    }
    let force_objc = objc.is_some();
    let forced = if let Some(cache) = objc {
        symbols
            .iter()
            .take(bitcode_count)
            .zip(&state.bitcode_members)
            .map(|(symbols, (_, module))| {
                let bytes = module.bytes();
                let key = (bytes.as_ptr() as usize, bytes.len());
                if let Some(&forced) = cache.get(&key) {
                    return Ok(forced);
                }
                let class = symbols.defined.iter().any(|&name| names[name].starts_with(b"_OBJC_CLASS_$_"));
                let forced = if class { 2 } else { u8::from(lto.has_objc(bytes)?) };
                cache.insert(key, forced);
                Ok(forced)
            })
            .collect::<Result<Vec<_>>>()?
    } else {
        Vec::new()
    };
    let forced = if force_objc { [forced, vec![0; symbols.len() - bitcode_count]].concat() } else { forced };
    if force_objc {
        let priorities = state
            .bitcode_members
            .iter()
            .zip(&forced)
            .map(|((_, module), &rank)| (module.bytes().as_ptr() as usize, rank == 2))
            .collect();
        bald_macho_driver_archive::lto::classes_first(state, priorities);
    }
    // Resolve native/IR providers together to retain cross-archive precedence.
    let exports = if state.dylibs.is_empty() && request.options.bundle_loader.is_none() {
        FxHashMap::default()
    } else {
        dylib_exports(state, &symbols.iter().flat_map(|s| s.defined.iter().map(|&n| names.get(n))).collect::<Vec<_>>())?
    };
    let position = |data: &[u8]| {
        state
            .input_order
            .as_ref()
            .and_then(|order| order.get(&(data.as_ptr() as usize)))
            .copied()
            .unwrap_or((usize::MAX, 0))
    };
    let mut positions: Vec<_> = state
        .bitcode_members
        .iter()
        .map(|(_, module)| position(module.bytes()))
        .chain(state.archive_members.iter().map(|member| {
            position(match member {
                bald_macho_load_types::ArchiveMember::Lazy { data, .. } => data,
                bald_macho_load_types::ArchiveMember::Parsed(object) => object.data,
            })
        }))
        .enumerate()
        .map(|(index, position)| (position, index))
        .collect();
    let mut providers = NameMap::default();
    for (index, symbols) in symbols.iter().enumerate() {
        for &name in &symbols.defined {
            if exports.get(names.get(name)).is_some_and(|&dylib| dylib <= positions[index].0.0) {
                continue;
            }
            let entry = providers.entry(name).or_insert(index);
            if positions[index].0 < positions[*entry].0 {
                *entry = index;
            }
        }
    }
    demand_dispatcher(state, &names, &providers, &mut symbols, &mut eager);
    positions.sort_unstable();
    let selected = archive::select(
        &symbols,
        &positions,
        &forced,
        &providers,
        &eager,
        &roots.iter().filter_map(|root| names.find(root)).collect::<Vec<_>>(),
        names.len(),
    )?;
    let mut selected_ir = Vec::new();
    for ((name, input), &selected) in std::mem::take(&mut state.bitcode_members).into_iter().zip(&selected) {
        if selected.is_some() {
            selected_ir.push(input);
        } else {
            state.bitcode_members.push((name, input));
        }
    }
    if force_objc {
        selected_ir.sort_by_key(|module| position(module.bytes()));
    }
    state.bitcode.extend(selected_ir);
    let mut native = Vec::new();
    let mut why_load = request.options.why_load.then(|| std::io::stdout().lock());
    for (index, (member, &selected)) in
        std::mem::take(&mut state.archive_members).into_iter().zip(&selected[bitcode_count..]).enumerate()
    {
        if let Some(reason) = selected {
            if let Some(stdout) = &mut why_load
                && let Some(&reason) = symbols[index + bitcode_count].defined.iter().find(|name| name.index() == reason)
            {
                use std::io::Write as _;
                writeln!(
                    stdout,
                    "{} forced load of {}",
                    bald_macho_names::diagnostic_symbol(&names[reason], request.options.demangle),
                    member.name()
                )
                .context("cannot write -why_load report")?;
            }
            native.push(member);
        } else {
            state.archive_members.push(member);
        }
    }
    drop(why_load);
    state.objects.extend({
        par.into_iter(native).map(bald_macho_load_types::ArchiveMember::materialize).collect::<Result<Vec<_>>>()
    }?);
    Ok(())
}

struct LtoPreserveSet {
    names: NameTable<'static>,
    ids: Vec<NameId>,
}

impl LtoPreserveSet {
    fn iter(&self) -> impl Iterator<Item = &[u8]> {
        self.ids.iter().map(|&id| self.names.get(id))
    }
}

/// A `_objc_msgSend$sel` reference no input defines is a stub the linker
/// writes, which calls `_objc_msgSend`: it demands the dispatcher from the
/// archives, as `extract_archive_members_in` decides in a native link.
fn demand_dispatcher(
    state: &LoadedState<'_>,
    names: &NameTable<'_>,
    providers: &NameMap<usize>,
    symbols: &mut [LtoModuleSymbols],
    eager: &mut [archive::Eager],
) {
    const SELECTOR: &[u8] = b"_objc_msgSend$";
    let Some(dispatcher) = names.find(b"_objc_msgSend").filter(|name| providers.contains_key(name)) else {
        return;
    };
    let local: NameSet = (state.objects.iter())
        .flat_map(|object| {
            (object.symbols.iter())
                .filter(|symbol| symbol.is_ext() && symbol.is_defined_sect())
                .map(|symbol| object.sym_name(symbol))
                .filter(|name| name.starts_with(SELECTOR))
                .filter_map(|name| names.find(name))
        })
        .collect();
    let stub =
        |name: &NameId| names[*name].starts_with(SELECTOR) && !providers.contains_key(name) && !local.contains(name);
    for symbols in symbols.iter_mut().chain(eager.iter_mut().map(|(_, symbols)| symbols)) {
        if symbols.undefined.iter().any(stub) {
            symbols.undefined.push(dispatcher);
        }
    }
}

fn intern_lto_module_symbols(
    names: &mut NameTable,
    lto: &Session,
    module: &NativeInput<'_>,
) -> Result<LtoModuleSymbols> {
    let mut symbols = LtoModuleSymbols::default();
    let mut capacity_exceeded = false;
    module.visit_symbols(lto, |kind, name| {
        let Some(name) = names.try_intern(name) else {
            capacity_exceeded = true;
            return;
        };
        match kind {
            ModuleSymbolKind::Defined => symbols.defined.push(name),
            ModuleSymbolKind::Undefined => symbols.undefined.push(name),
        }
    })?;
    if capacity_exceeded {
        anyhow::bail!("Mach-O LTO symbol-name count exceeds u32");
    }
    Ok(symbols)
}

#[inline]
fn intern_lto_name(names: &mut NameTable, name: &[u8]) -> Result<NameId> {
    names.try_intern(name).context("Mach-O LTO symbol-name count exceeds u32")
}

fn lto_preserve_set(
    state: &LoadedState<'_>,
    request: &LoadRequest<'_, '_>,
    roots: &[&[u8]],
    lto: &Session,
    live: Option<&FxHashSet<&[u8]>>,
) -> Result<LtoPreserveSet> {
    let mut names = NameTable::default();
    let mut preserve = Vec::new();
    for object in &state.objects {
        for (index, symbol) in object.symbols.iter().enumerate() {
            if !symbol.is_stab()
                && symbol.is_ext()
                && (symbol.is_undef() || object.is_lto_weak_loser(index))
                && live.is_none_or(|live| live.contains(object.sym_name(symbol)))
            {
                preserve.push(intern_lto_name(&mut names, object.sym_name(symbol))?);
            }
        }
    }
    for &root in roots {
        preserve.push(intern_lto_name(&mut names, root)?);
    }
    let exported_patterns =
        request.options.exported_symbols.as_deref().map(bald_symbol_pattern::bytes::PatternSet::new);
    let unexported_patterns =
        request.options.unexported_symbols.as_deref().map(bald_symbol_pattern::bytes::PatternSet::new);
    for module in &state.bitcode {
        let hidden = module.name().is_some_and(|name| {
            state.hidden_archives.iter().any(|path| name.starts_with(&format!("{}(", path.display())))
        });
        for (name, flags) in &module.metadata(lto)?.symbols {
            if matches!(flags & 0x700, 0x400 | 0x500) {
                continue;
            }
            let exported = exported_patterns.as_ref().map_or(
                request.common.shared || request.options.bundle || request.options.export_dynamic,
                |patterns| patterns.matches(name),
            ) && !unexported_patterns.as_ref().is_some_and(|patterns| patterns.matches(name));

            // Whether a dylib's definition replaces a common, or is an error,
            // is decided after code generation: keep the common until then.
            let common = request.options.commons != bald_args_macho::Commons::IgnoreDylibs && flags & 0x700 == 0x200;
            if request.common.relocatable
                || common
                || (exported
                    && !hidden
                    && !matches!(flags & 0x3800, 0x800 | 0x1000)
                    && (flags & 0x3800 != 0x2800 || exported_patterns.is_some()))
            {
                preserve.push(intern_lto_name(&mut names, name)?);
            }
        }
    }
    preserve.sort_unstable_by(|&left, &right| names.get(left).cmp(names.get(right)));
    preserve.dedup();
    Ok(LtoPreserveSet { names, ids: preserve })
}
