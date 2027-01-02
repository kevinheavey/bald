//! Experimental MSVC /GL code generation for COFF inputs.
//! The backend emits one native object or one per /GL input with /LTCG:OFF. Only Bald
//! writes the requested image. Nothing names a tool based on input bytes.
mod libraries;
use anyhow::{Context, Result, bail, ensure};
use bald_c2_inputs::Mode;
use bald_c2_toolset::cache::Cache;
use bald_coff_archive::is_archive;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64, IMAGE_FILE_MACHINE_I386 as X86, MsvcCodegen,
};
use bald_input_load::InputContext;
use bald_pe_driver_inputs::InputMode;
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_inputs::archive::{Kind, Selection, classify, promote};
use bald_pe_msvc_inputs::manifest::Manifest;
use bald_pe_msvc_inputs::thin;
use bald_pe_msvc_state as state;
use std::fs;
use std::path::{Path, PathBuf};

type Definition<'a> = Option<(&'a [u8], &'a bald_pe_definition_types::ModuleDefinition)>;

type Inputs<'v, 'a> = (
    &'v mut Vec<PathBuf>,
    &'v mut Vec<&'a [u8]>,
    &'v mut Vec<InputMode>,
    &'v mut bald_pe_driver_paths::DefaultLibraryCache,
);

#[derive(Default)]
pub struct Prepared<'a> {
    /// Identify a combined object by its bytes in the input arena.
    pub generated: Option<MsvcCodegen<&'a [u8]>>,
    pub defaults: Vec<String>,
    /// Set only when direct C2 actually processed /GL inputs.
    pub direct: bool,
    pub required: Vec<Vec<u8>>,
    /// Optional archive roots and the helper for surviving delayed imports.
    pub optional: Vec<Vec<u8>>,
}

#[inline]
pub fn prepare<'a>(
    loader: (&bald_par::Par, &InputContext<'a>),
    request: &LinkRequest<'_, '_>,
    dirs: &[PathBuf],
    definition: Definition<'_>,
    inputs: Inputs<'_, 'a>,
    implicit_ltcg: bool,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Prepared<'a>> {
    let pe = request.options;
    let direct = pe.msvc_c2 || implicit_ltcg;
    if pe.msvc_ltcg.is_some() || (direct && pe.lld_link && !pe.lld_mingw) {
        generate(loader, request, dirs, definition, inputs, implicit_ltcg, phase)
    } else {
        Ok(Prepared::default())
    }
}

/// An indexed library needs no worker, even when it contains /GL.
fn lazy_index(cache: &Cache<'_>, work: &Path, objects: Vec<&[u8]>) -> Result<Vec<u8>> {
    if objects.is_empty() {
        return Ok(Vec::new());
    }
    cache.index(&objects, |machine, one_shot, missing| {
        let dir = tempfile::Builder::new().prefix("index-").tempdir_in(work)?;
        let requests = Manifest::stage_index(dir.path(), machine, missing)?;
        bald_c2_driver::index_with(dir.path(), &requests, one_shot, cache.helper)
    })
}

#[cold]
fn generate<'a>(
    (par, context): (&bald_par::Par, &InputContext<'a>),
    request: &LinkRequest<'_, '_>,
    dirs: &[PathBuf],
    definition: Definition<'_>,
    (paths, datas, modes, cache): Inputs<'_, 'a>,
    implicit_ltcg: bool,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Prepared<'a>> {
    let pe = request.options;
    let direct = pe.msvc_c2 || implicit_ltcg;
    let work = tempfile::Builder::new().prefix("bald-ltcg-").tempdir()?;
    let mut batch = bald_msvc_librarian::lazy::Batch::default();
    let mut staging = bald_msvc_librarian::Work::default();
    if let Some(link) = pe.msvc_ltcg.as_deref().filter(|_| !direct) {
        let mut i = 0;
        while i < datas.len() {
            if modes[i].lazy {
                let end = i + modes[i..].iter().take_while(|m| m.lazy).count();
                let archive =
                    bald_msvc_librarian::library(&mut staging, link, work.path(), datas[i..end].iter().copied())?;
                datas[i] = context.storage().retain(archive).as_slice();
                modes[i].lazy = false;
                paths.drain(i + 1..end);
                datas.drain(i + 1..end);
                modes.drain(i + 1..end);
            } else if thin::is_thin(datas[i]) {
                let archive = if cfg!(windows)
                    && !modes[i].whole
                    && let Some(machine) = datas.iter().find_map(|d| bald_msvc_librarian::lazy::machine(d))
                    && let Some(data) =
                        batch.prepare(machine, i, &paths[i], work.path().join(format!("{i}.lib")), datas[i])?
                {
                    data
                } else {
                    bald_msvc_librarian::materialize(
                        &mut staging,
                        link,
                        work.path(),
                        &paths[i],
                        datas[i],
                        modes[i].whole,
                        |p| bald_input_load::mmap_input(par, context, p),
                    )?
                };
                datas[i] = context.storage().retain(archive).as_slice();
            }
            i += 1;
        }
    }
    let mut thin = thin::Catalog::default();
    let mut slot = 0;
    while slot < datas.len() {
        let i = slot;
        slot += 1;
        if !thin::is_thin(datas[i]) {
            continue;
        }
        ensure!(
            direct && (pe.msvc_ltcg.is_none() || pe.msvc_bc26 || pe.msvc_profile.is_some()),
            "thin archives require BC26 or automatic MSVC LTCG"
        );
        let load = |path: &Path| bald_input_load::mmap_input(par, context, path);
        if modes[i].whole {
            let archive = thin::whole(&paths[i], datas[i], load)?;
            datas[i] = context.storage().retain(archive).as_slice();
        } else {
            let extra = thin.register(i, &paths[i], datas[i], load)?;
            if !extra.is_empty() {
                let mode = InputMode { lazy: true, ..modes[i] };
                let n = extra.len();
                modes.splice(slot..slot, std::iter::repeat_n(mode, n));
                datas.splice(slot..slot, extra.iter().map(|&(_, bytes)| bytes));
                paths.splice(slot..slot, extra.into_iter().map(|(path, _)| path));
                slot += n;
            }
        }
    }
    let mut machine = pe.machine;
    let mut kinds = paths
        .iter()
        .zip(datas.iter())
        .map(|(path, bytes)| {
            classify(bytes, &mut machine).with_context(|| format!("reading {} for MSVC LTCG", path.display()))
        })
        .collect::<Result<Vec<_>>>()?;
    if kinds.iter().all(|k| matches!(k, Kind::Native)) {
        if !implicit_ltcg {
            ensure!(pe.msvc_profile.is_none(), "profile-guided MSVC LTCG requires /GL inputs");
            return Ok(Prepared::default());
        }
        // Initial extraction reached a /GL member through a native
        // object's directive. Resolve that search while C2 is selecting.
        machine =
            machine.or_else(|| datas.iter().find_map(|d| bald_pe_library_machine::coff_data_machine(d))).or(Some(X64));
    }
    let machine = machine.context("missing /GL machine")?;
    let helper = pe.msvc_ltcg.as_deref();
    // A current explicit C2 helper uses BC26 for profile requests.
    let link = helper.filter(|_| !direct || (!pe.msvc_bc26 && pe.msvc_profile.is_none()));
    ensure!(
        (!direct || link.is_none()) || (pe.include_optional.is_empty() && pe.include_glob.is_empty()),
        "optional includes require the automatic MSVC LTCG backend"
    );

    let mut state = state::Outputs::new(request, machine, paths)?;
    if pe.msvc_incremental_codegen && !pe.incremental_c2() {
        phase("pe-c2-full-instrumentation");
    }
    let incremental = pe.incremental_c2() || (pe.debug && link.is_some());
    let direct_profile = pe.direct_profile(request.output());
    // The parser inserts "0" to veto final image caching when no path was supplied.
    let explicit = pe.msvc_cache_disabled || implicit_ltcg || (helper.is_some() && !pe.msvc_bc26);
    let option = request.common.cache.as_deref().filter(|p| *p != "0" || explicit);
    let mut object_cache = None;
    let mut discovery = bald_msvc_librarian::Discovery::default();
    let (mut manifest, mut command) = if direct {
        let mut graph =
            Manifest::new(machine, request.common.shared, request.gc_sections && !pe.msvc_ltcg_off, incremental);
        if link.is_none() {
            // Keep explicit /LTCGOUT objects usable for later debug links.
            let omit_types = !pe.debug && pe.msvc_ltcg_out.is_none();
            graph.automatic(!pe.no_default_libraries, omit_types);
            if let Some((profile, database)) = &direct_profile {
                ensure!(matches!(machine, X64 | X86 | ARM64 | 0xa641), "unsupported MSVC PGO machine");
                let path = std::path::absolute(database)?;
                {
                    let check = bald_c2_driver::profile::check_paths(&path);
                    check(request.output())?;
                    request.side_outputs().iter().try_for_each(|out| check(out))?;
                    paths.iter().try_for_each(|input| check(context.resolve(input).as_ref()))?;
                }
                if incremental && let Some(state) = &mut state {
                    state.profile = Some((profile.mode.tag(), path.clone()));
                }
                if !profile.mode.training() {
                    let inputs = request.common.inputs.iter().filter_map(|i| i.kind.file_path());
                    let merged = bald_c2_driver::profile::merge_for_link(
                        &path,
                        machine,
                        request.command_line,
                        inputs,
                        option.filter(|s| *s != "0").map(Path::new),
                    )?;
                    phase(if merged { "pe-c2-profile-merge" } else { "pe-c2-profile-reuse" });
                }
                graph.profile(profile.mode.tag(), &bald_c2_driver::profile::compiler_path(&path)?)?;
                if !incremental && !profile.mode.training() {
                    object_cache = Some(bald_c2_driver::profile::cache::Cache::new(request.output(), path, option));
                }
            }
            if direct_profile.is_none() && !incremental && !pe.msvc_ltcg_off {
                object_cache = Some(bald_c2_driver::profile::cache::Cache::open(request.output(), None, option));
            }
            if pe.debug && !incremental && !pe.msvc_ltcg_off {
                graph.full_debug();
            }
            graph.optional(&pe.include_optional, &pe.include_glob)?;
        }
        if request.common.entry.requested() {
            graph.root(request.common.entry.text().as_bytes())?;
        } else if !pe.entry.omitted() {
            if request.common.shared && link.is_none() {
                graph.startup(None);
            } else if request.common.shared {
                graph.root(if machine == X86 { b"_DllMainCRTStartup@12" } else { b"_DllMainCRTStartup" })?;
            } else if pe.driver_wdm {
                graph.root(b"_NtProcessStartup")?;
            } else if link.is_none() {
                graph.startup(pe.subsystem.map(|s| bald_pe_driver_types::is_gui_subsystem(Some(s))));
            }
        }
        if !pe.delay_load.is_empty() {
            graph.root(if machine == X86 { b"__delayLoadHelper2@8" } else { b"__delayLoadHelper2" })?;
        }
        for symbol in request.undefined {
            graph.directive(b"include", symbol.as_bytes())?;
        }
        for option in &pe.directives {
            if let Some((name, value)) = option.trim_start_matches(['/', '-']).split_once(':') {
                graph.directive(name.as_bytes(), value.as_bytes())?;
            }
        }
        for spec in &pe.exports {
            let export = bald_pe_export_request::parse_export(spec.as_bytes(), "/export")?;
            if let Some(target) = export.local_target() {
                graph.root(target)?;
            }
        }
        if let Some((_, def)) = definition {
            for target in def.exports.iter().filter_map(|e| e.local_target()) {
                graph.root(target)?;
            }
        }
        (Some(graph), None)
    } else {
        let mut cmd = bald_msvc_librarian::command(
            link.context("missing MSVC LINK path")?,
            work.path(),
            machine,
            request.common.shared,
        )?;
        if !pe.include_optional.is_empty() || !pe.include_glob.is_empty() {
            let mut inputs = datas.to_vec();
            let extra = if pe.no_default_libraries {
                Vec::new()
            } else {
                bald_msvc_librarian::defaults(datas, dirs, pe.directives.iter().map(String::as_str))?
            };
            inputs.extend(extra.iter().map(Vec::as_slice));
            discovery.known = bald_msvc_librarian::roots(
                &mut staging,
                &mut cmd,
                work.path(),
                &inputs,
                &pe.include_optional,
                &pe.include_glob,
            )?;
        }
        if let Some((data, _)) = definition {
            fs::write(work.path().join("exports.def"), data)?;
            cmd.arg("/def:exports.def");
        }
        if pe.no_default_libraries {
            cmd.arg("/nodefaultlib");
        } else {
            cmd.env("VSLANG", "1033").env_remove("LIB").arg("/verbose:lib");
            // The child runs in a private directory. Recreate the parent's
            // search order, including LIB as resolved by the PE driver.
            for dir in std::iter::once(Path::new(".")).chain(dirs.iter().map(PathBuf::as_path)) {
                let path = std::path::absolute(context.resolve(dir))?;
                #[cfg(unix)]
                let path = bald_c2_artifacts::wine::Drives::current()
                    .windows(&path)
                    .context("unmapped Wine library directory")?;
                let windows = path.to_str().context("non-UTF8 MSVC library directory")?;
                cmd.arg(format!("/libpath:{windows}"));
            }
        }
        // LINK rejects explicit /OPT:NOREF with incremental LTCG. Its /DEBUG
        // default keeps unreferenced functions available for the final link.
        if request.gc_sections {
            cmd.arg("/opt:ref");
        } else {
            cmd.args(["/debug:full", "/pdb:stage.pdb"]);
        }
        if request.common.shared {
            cmd.arg("/dll");
        }
        if pe.entry.omitted() {
            cmd.arg("/noentry");
        } else if request.common.entry.requested() {
            cmd.arg(format!("/entry:{}", request.common.entry.text()));
        }
        if let Some(subsystem) = pe.subsystem {
            cmd.arg(match subsystem.0 {
                1 => "/subsystem:native",
                7 => "/subsystem:posix",
                10 => "/subsystem:efi_application",
                11 => "/subsystem:efi_boot_service_driver",
                12 => "/subsystem:efi_runtime_driver",
                13 => "/subsystem:efi_rom",
                16 => "/subsystem:boot_application",
                2 => "/subsystem:windows",
                3 => "/subsystem:console",
                _ => bail!("unsupported --msvc-ltcg subsystem"),
            });
        }
        for name in &pe.exports {
            cmd.arg(format!("/export:{name}"));
        }
        for name in request.undefined {
            cmd.arg(format!("/include:{}", std::str::from_utf8(name.as_bytes())?));
        }
        cmd.args(&pe.directives);
        (None, Some(cmd))
    };
    let one_shot = context.storage().is_one_shot();
    let compiler_cache =
        Cache::new(request.output(), option, machine, one_shot).with_helper(helper.filter(|_| pe.msvc_bc26));
    if pe.msvc_bc26 {
        if let Some(key) = compiler_cache.identity() {
            if let Some(cache) = &mut object_cache {
                cache.bind_worker(Some(key));
            }
            if let Some(state) = &mut state {
                state.worker = Some(key);
            }
        } else {
            // Never reuse a pair with an unidentified external compiler.
            if let Some(cache) = &mut object_cache {
                cache.bind_worker(None);
            }
            if let Some(state) = &mut state {
                state.disable_restore = true;
            }
        }
    }
    let lazy = modes.iter().any(|mode| mode.lazy);
    let names = if lazy {
        ensure!(direct && link.is_none(), "/start-lib requires the automatic MSVC LTCG backend");
        let inputs = datas
            .iter()
            .zip(modes.iter())
            .filter_map(|(&data, mode)| (mode.lazy && bald_coff_archive::is_msvc_gl(data)).then_some(data));
        lazy_index(&compiler_cache, work.path(), inputs.collect())?
    } else {
        Vec::new()
    };
    let mut index = names.as_slice();
    // LINK needs every input. In-process C2 opens files during selection.
    // A companion requests staging only if one is actually needed.
    let mut files = String::new();
    let mut eager = false;
    for (i, ((data, mode), kind)) in datas.iter().zip(modes.iter()).zip(&kinds).enumerate() {
        let library = is_archive(data);
        if let Some(graph) = &mut manifest {
            if mode.lazy && !library {
                graph.lazy(i, data, &mut index)?;
                continue;
            }
            graph.input(i, data, mode.whole)?;
        }
        eager |= !mode.lazy && (!library || mode.whole) && !matches!(kind, Kind::Native);
        if direct {
            continue;
        }
        let name = format!("{i}.{}", if library { "lib" } else { "obj" });
        fs::write(work.path().join(&name), data)?;
        if library && mode.whole {
            files.push_str("/wholearchive:");
        }
        files.push_str(&name);
        files.push('\n');
    }
    ensure!(index.is_empty(), "trailing /GL symbol index records");
    let mut inlinees = None;
    let mut prepared = Prepared { direct, ..Prepared::default() };
    let (generated, mut selected, log, owners) = if let Some(graph) = manifest {
        let globs: Vec<_> = pe.include_glob.iter().map(|g| bald_symbol_pattern::Pattern::parse(g)).collect();
        let mut resolver = libraries::Search {
            par,
            context,
            dirs,
            machine,
            external: None,
            work: work.path(),
            thin: &mut thin,
            state: state.as_mut(),
            object_cache,
            compiler_cache: &compiler_cache,
            command: &pe.directives,
            directives: Vec::new(),
            index: Default::default(),
            optional: &pe.include_optional,
            globs: (!globs.is_empty()).then(|| bald_version_wildcards::rules::Rules::last(&globs)),
            inputs: (paths, datas, modes, cache),
            kinds: &mut kinds,
        };
        let mut manifest = graph.finish();
        if pe.msvc_ltcg_off {
            Mode::Select.apply(&mut manifest)?;
        } else if pe.msvc_ltcg_status && link.is_none() {
            Mode::Status.apply(&mut manifest)?;
        }
        let enabled = link.is_none() && (incremental || resolver.object_cache.is_some());
        let mut session = bald_c2_toolset::replay::Session::start(&mut resolver, &compiler_cache, enabled, &manifest);
        let key = session.key();
        if link.is_none()
            && incremental
            && let Some(state) = &mut session.resolver.state
        {
            inlinees =
                state.restore(work.path(), pe.debug || pe.msvc_ltcg_out.is_some(), key, compiler_cache.base())?;
            if state.staged() {
                phase("pe-c2-stage");
            }
        }
        let hit = session.hit(phase)?;
        if request.common.stats {
            eprintln!("bald: C2 generation_requests={}", usize::from(hit.is_none()));
        }
        let mut result = if let Some(hit) = hit {
            hit
        } else {
            bald_c2_driver::generate(work.path(), &manifest, helper, one_shot, &mut session, phase)?
        };
        let _ = session.save(request.output());
        if let Some(marker) = compiler_cache.index_phase() {
            phase(marker);
        }
        if let Some(cache) = resolver.object_cache {
            cache.finish_with_owners(&mut result.object, &mut result.owners)?;
        }
        let mut selected = promote(&result.selection, datas, &mut kinds)?;
        if pe.msvc_ltcg_off {
            ensure!(result.object.is_none(), "unexpected combined /LTCG:OFF output");
            ensure!(!eager || !selected.conversions.is_empty(), "no /GL inputs selected for /LTCG:OFF");
            let requests = selected.conversion_inputs(datas)?;
            prepared.generated = (!requests.is_empty()).then_some(MsvcCodegen::PerFile);
            let converted = compiler_cache.conversions(&requests, |requests| {
                bald_c2_driver::batches::run(par, requests, |modules| {
                    let dir = tempfile::Builder::new().prefix("convert-").tempdir_in(work.path())?;
                    let batch = Manifest::conversions(machine, modules)?;
                    let inputs = modules.iter().map(|&(_, bytes)| bytes);
                    let objects = bald_c2_driver::convert(dir.path(), batch, inputs, one_shot).with_context(|| {
                        let mut paths =
                            modules.iter().map(|&(i, _)| paths[i].display().to_string()).collect::<Vec<_>>();
                        paths.dedup();
                        format!("converting {}", paths.join(", "))
                    })?;
                    for object in &objects {
                        let at = if bald_coff_archive::is_bigobj(object) { 6 } else { 0 };
                        ensure!(object[at..].starts_with(&machine.to_le_bytes()), "invalid converted COFF");
                    }
                    Ok(objects)
                })
            })?;
            selected.convert(datas, converted)?;
            for (i, object) in selected.converted.drain(..) {
                datas[i] = context.storage().retain(object).as_slice();
                modes[i].lazy = false;
                kinds[i] = Kind::Native;
            }
            phase("pe-c2-convert");
        } else {
            ensure!(selected.conversions.is_empty(), "unexpected /GL conversion request");
        }
        for (slot, offsets) in std::mem::take(&mut selected.thin) {
            if let Some(members) = thin.forced(slot, datas[slot], offsets)? {
                selected.members.push((slot, members));
            }
        }
        (result.object, selected, Vec::new(), result.owners)
    } else {
        let cmd = command.as_mut().context("missing MSVC LINK command")?;
        let pending = |known: &std::collections::BTreeSet<String>| {
            !pe.include_glob.is_empty() || pe.include_optional.iter().any(|name| !known.contains(name))
        };
        let discover = !pe.no_default_libraries && pending(&discovery.known);
        let thin_search = !batch.is_empty();
        // Follow new default libraries before asking LINK to run codegen
        // and layout. The real pass still verifies the search for divergence.
        if thin_search || (cfg!(windows) && discover) {
            fs::write(work.path().join("inputs.rsp"), &files)?;
            batch.resolve(
                cmd,
                work.path(),
                &mut staging,
                |p| Ok(bald_input_load::mmap_input(par, context, p)?.to_vec()),
                |i, bytes| {
                    datas[i] = context.storage().retain(bytes).as_slice();
                    kinds[i] = classify(datas[i], &mut Some(machine))?;
                    Ok(())
                },
                (discover, |cmd, log| {
                    if discover {
                        let added = discovery.extend(
                            cmd,
                            bald_msvc_librarian::verify_search(log, dirs)?,
                            &pe.include_optional,
                            &pe.include_glob,
                        )?;
                        Ok(added && (thin_search || pending(&discovery.known)))
                    } else {
                        Ok(false)
                    }
                }),
            )?;
        }
        if request.common.stats {
            staging.report();
            eprintln!(
                "bald: LINK staged_files={} staged_bytes={}",
                datas.len(),
                datas.iter().map(|d| d.len()).sum::<usize>()
            );
        }
        let replay = if definition.is_none() && state.is_none() {
            state::staged::prepare(request, cmd, &files, datas)
        } else {
            None
        };
        let mut generations = 0;
        let (object, log) = loop {
            if let Some(bytes) = replay.as_ref().and_then(|r| r.object.read()) {
                phase("pe-link-object-replay");
                break (Some(bytes), Vec::new());
            }
            generations += 1;
            let result = bald_msvc_librarian::generate(cmd, work.path(), &files, paths, machine, eager)?;
            if pe.no_default_libraries {
                if let (Some(r), Some(bytes)) = (&replay, &result.0) {
                    let _ = r.object.save(request.output(), bytes);
                }
                break result;
            }
            #[cfg(unix)]
            let result = {
                let (object, mut log) = result;
                bald_msvc_librarian::normalize_wine_search(&mut log)?;
                (object, log)
            };
            let libraries = bald_msvc_librarian::verify_search(&result.1, dirs)?;
            if !discovery.extend(cmd, libraries, &pe.include_optional, &pe.include_glob)? {
                break result;
            }
        };
        if request.common.stats {
            eprintln!("bald: LINK codegen_passes={generations}");
        }
        (object, Selection::default(), log, Vec::new())
    };
    if request.common.stats {
        compiler_cache.report();
    }
    let cached = state.as_mut().and_then(|s| s.candidate.replay());
    let reused = cached.is_some();
    ensure!(!reused || generated.is_none(), "unexpected C2 output during MSVC LTCG reuse");
    let generated = cached.or(generated);
    ensure!(pe.msvc_profile.is_none() || generated.is_some(), "profile-guided MSVC LTCG selected no /GL code");
    if let Some(bytes) = &generated {
        let at = if bald_coff_archive::is_bigobj(bytes) { 6 } else { 0 };
        ensure!(bytes[at..].starts_with(&machine.to_le_bytes()), "invalid MSVC LTCG output");
    } else {
        ensure!(!eager || pe.msvc_ltcg_off, "MSVC LTCG did not produce generated.iobj");
    }
    for i in selected.objects {
        ensure!(modes[i].lazy, "C2 selected a non-lazy object");
        modes[i].lazy = false;
    }
    // Remove unindexed lazy IR supplied by default libraries even when C2 emitted no code.
    let unchanged = selected.members.is_empty() && selected.required.is_empty() && generated.is_none();
    if unchanged && !lazy && !pe.msvc_ltcg_off && kinds.iter().all(|k| matches!(k, Kind::Native)) {
        return Ok(Prepared::default());
    }
    let n = paths.len();
    for (i, members) in &mut selected.members {
        paths.push(paths[*i].clone());
        datas.push(context.storage().retain(std::mem::take(members)).as_slice());
        modes.push(InputMode { whole: true, ..modes[*i] });
        kinds.push(Kind::Native);
    }
    if pe.msvc_ltcg_off && !selected.members.is_empty() {
        bald_pe_msvc_inputs::archive::restore_order(n, &selected.members, |a, b| {
            paths.swap(a, b);
            datas.swap(a, b);
            modes.swap(a, b);
            kinds.swap(a, b);
        });
    }
    let mut slot = 0;
    for (i, kind) in kinds.into_iter().enumerate() {
        match kind {
            Kind::Omit => continue,
            Kind::Mixed(native) => datas[i] = context.storage().retain(native).as_slice(),
            Kind::Native => {}
        }
        paths.swap(slot, i);
        datas.swap(slot, i);
        modes.swap(slot, i);
        slot += 1;
    }
    paths.truncate(slot);
    datas.truncate(slot);
    modes.truncate(slot);
    if let Some((profile, db)) = direct_profile
        && profile.mode.training()
    {
        let inputs = request.common.inputs.iter().filter_map(|input| input.kind.file_path());
        let runtime =
            bald_c2_driver::profile::contribution(par, &db, machine, profile.memory, request.command_line, inputs)?;
        paths.push(request.output().with_extension("pgort.obj"));
        datas.push(context.storage().retain(runtime).as_slice());
        modes.push(InputMode::default());
    }
    prepared.optional = selected.optional;
    if direct && !pe.delay_load.is_empty() {
        let helper: &[u8] = if machine == X86 { b"___delayLoadHelper2@8" } else { b"__delayLoadHelper2" };
        prepared.optional.push(helper.to_vec());
    }
    prepared.required = selected.required;
    prepared.defaults = selected.import_roots;
    let Some(mut generated) = generated else { return Ok(prepared) };
    let database = match (reused, incremental) {
        (true, _) => state.as_mut().and_then(|s| s.debug_database.take()),
        (_, true) => bald_pe_msvc_inputs::pair::generated_database(work.path())?,
        _ => None,
    };
    if let Some(inlinees) = inlinees
        && work.path().join("previous.iobj").is_file()
    {
        inlinees.restore(&mut generated)?;
    }
    let previous = if !reused && let Some(state) = &state {
        state.publish(par, request, work.path(), database.as_deref(), &generated)?
    } else {
        None
    };
    if pe.debug {
        let groups = state.as_mut().and_then(|s| s.groups.take());
        if groups.is_some() {
            phase("pe-c2-debug-replay");
        }
        if request.common.stats {
            eprintln!(
                "bald: C2 ipdb_buffered={} debug_groups={}",
                database.as_ref().map_or(0, |v| v.len()),
                groups.as_ref().map_or(0, Vec::len)
            );
        }
        let record = state::debug::record(
            if incremental && direct { compiler_cache.base() } else { None },
            &generated,
            database.as_deref(),
        );
        let modules = bald_pe_msvc_ltcg::split_with(
            &mut generated,
            database.as_deref(),
            previous.as_deref(),
            &owners,
            groups,
            record,
        )?;
        for (index, module) in modules.into_iter().enumerate() {
            paths.push(request.output().with_extension(format!("ltcg-{index}.obj")));
            datas.push(context.storage().retain(module).as_slice());
            modes.push(InputMode::default());
        }
    }
    // LINK gives the C2 contribution priority over a matching native
    // pick-any COMDAT in either input order. Native-only order stays intact.
    let at = if direct { 0 } else { paths.len() };
    paths.insert(at, request.output().with_extension("iobj"));
    let bytes = context.storage().retain(generated).as_slice();
    prepared.generated = Some(MsvcCodegen::Combined(bytes));
    if direct
        && bytes.len() > u32::MAX as usize
        && let Some(parts) = bald_c2_coff::parts(bytes)?
    {
        ensure!(!pe.debug && !incremental && pe.msvc_ltcg_out.is_none(), "unexpected partitioned incremental object");
        for (index, part) in parts.into_iter().enumerate() {
            if index != 0 {
                paths.insert(index, request.output().with_extension(format!("ltcg-data-{index}.obj")));
            } else {
                prepared.generated = Some(MsvcCodegen::Combined(part));
            }
            datas.insert(index, part);
            modes.insert(index, InputMode::default());
        }
        return Ok(prepared);
    }
    datas.insert(at, bytes);
    modes.insert(at, InputMode::default());
    if !pe.no_default_libraries && !direct {
        prepared.defaults = bald_pe_msvc_inputs::defaults(&log)?;
    }
    Ok(prepared)
}
