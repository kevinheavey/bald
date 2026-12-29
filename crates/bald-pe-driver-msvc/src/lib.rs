//! Experimental MSVC /GL code generation for COFF inputs.
//! The backend emits one native object or one per /GL input with /LTCG:OFF. Only Bald
//! writes the requested image. Nothing names a tool based on input bytes.
mod libraries;
mod state;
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
    cache.index(&objects, |machine, one_shot| {
        let dir = tempfile::Builder::new().prefix("index-").tempdir_in(work)?;
        let requests = Manifest::stage_index(dir.path(), machine, &objects)?;
        bald_c2_driver::index(dir.path(), &requests, one_shot)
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
    let mut thin = thin::Catalog::default();
    let mut slot = 0;
    while slot < datas.len() {
        let i = slot;
        slot += 1;
        if !thin::is_thin(datas[i]) {
            continue;
        }
        ensure!(direct && pe.msvc_ltcg.is_none(), "thin archives require the automatic MSVC LTCG backend");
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
    let link = pe.msvc_ltcg.as_deref();
    ensure!(
        (direct && link.is_none()) || (pe.include_optional.is_empty() && pe.include_glob.is_empty()),
        "optional includes require the automatic MSVC LTCG backend"
    );
    let work = tempfile::Builder::new().prefix("bald-ltcg-").tempdir()?;
    let mut state = state::Outputs::new(request, machine, paths)?;
    if pe.msvc_incremental_codegen && !pe.incremental_c2() {
        phase("pe-c2-full-instrumentation");
    }
    let incremental = pe.incremental_c2() || (pe.debug && link.is_some());
    let direct_profile = pe.direct_profile(request.output());
    // The parser inserts "0" to veto final image caching when no path was supplied.
    let option = request.common.cache.as_deref().filter(|p| *p != "0" || pe.msvc_cache_disabled || implicit_ltcg);
    let mut profile_cache = None;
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
                let check = |other: &Path| bald_c2_driver::profile::check_path(&path, other);
                check(request.output())?;
                request.side_outputs().iter().try_for_each(|out| check(out))?;
                paths.iter().try_for_each(|input| check(context.resolve(input).as_ref()))?;
                if incremental && let Some(state) = &mut state {
                    state.profile = Some((profile.mode.tag(), path.clone()));
                }
                if !profile.mode.training() {
                    let inputs = request.common.inputs.iter().filter_map(|i| i.kind.file_path());
                    let merged = bald_c2_driver::profile::merge_for_link(&path, machine, request.command_line, inputs)?;
                    phase(if merged { "pe-c2-profile-merge" } else { "pe-c2-profile-reuse" });
                }
                graph.profile(profile.mode.tag(), &bald_c2_driver::profile::compiler_path(&path)?)?;
                if !incremental && !profile.mode.training() {
                    profile_cache = Some(bald_c2_driver::profile::cache::Cache::new(request.output(), path, option));
                }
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
        let link = link.context("missing MSVC LINK path")?;
        ensure!(link.is_absolute(), "MSVC LTCG requires an absolute backend path");
        let mut cmd = std::process::Command::new(link);
        cmd.current_dir(work.path()).env_remove("LINK").env_remove("_LINK_");
        cmd.args([
            "/nologo",
            match machine {
                X64 => "/machine:x64",
                X86 => "/machine:x86",
                ARM64 => "/machine:arm64",
                0xa641 => "/machine:arm64ec",
                _ => bail!("unsupported MSVC LTCG machine {machine:#x}"),
            },
            "/incremental:no",
            "/ltcg:incremental",
            "/ltcgout:generated.iobj",
            // Wine can spend longer writing the NUL device than a private file.
            // A regular basename also keeps DLL export intermediates off NUL.
            if request.common.shared { "/out:stage.dll" } else { "/out:stage.exe" },
            "/noimplib",
        ]);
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
                let path = path.to_str().context("non-UTF8 MSVC library directory")?;
                let windows = if cfg!(windows) { path.to_owned() } else { format!("Z:{}", path.replace('/', "\\")) };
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
    let compiler_cache = Cache::new(request.output(), option, machine, one_shot);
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
        eager |= (!library || mode.whole) && !matches!(kind, Kind::Native);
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
        let mut resolver = libraries::Search {
            par,
            context,
            dirs,
            machine,
            external: None,
            work: work.path(),
            thin: &mut thin,
            state: state.as_mut(),
            profile_cache,
            compiler_cache: &compiler_cache,
            command: &pe.directives,
            directives: Vec::new(),
            index: Default::default(),
            optional: &pe.include_optional,
            globs: pe.include_glob.iter().map(|g| bald_symbol_pattern::Pattern::parse(g)).collect(),
            inputs: (paths, datas, modes, cache),
            kinds: &mut kinds,
        };
        let mut manifest = graph.finish();
        if pe.msvc_ltcg_off {
            Mode::Select.apply(&mut manifest)?;
        } else if pe.msvc_ltcg_status && link.is_none() {
            Mode::Status.apply(&mut manifest)?;
        }
        let enabled = link.is_none() && (incremental || resolver.profile_cache.is_some());
        let mut session = bald_c2_toolset::replay::Session::start(&mut resolver, &compiler_cache, enabled, &manifest);
        let key = session.key();
        if link.is_none()
            && incremental
            && let Some(state) = &mut session.resolver.state
        {
            inlinees = state.restore(work.path(), pe.debug || pe.msvc_ltcg_out.is_some(), key)?;
            if state.staged() {
                phase("pe-c2-stage");
            }
        }
        let mut result = if let Some(hit) = session.hit(phase)? {
            hit
        } else {
            bald_c2_driver::generate(work.path(), &manifest, link, one_shot, &mut session, phase)?
        };
        session.save(request.output());
        if let Some(marker) = compiler_cache.index_phase() {
            phase(marker);
        }
        if let Some(cache) = resolver.profile_cache {
            cache.finish_with_owners(&mut result.object, &mut result.owners)?;
        }
        let mut selected = promote(&result.selection, datas, &mut kinds)?;
        if pe.msvc_ltcg_off {
            ensure!(result.object.is_none(), "unexpected combined /LTCG:OFF output");
            ensure!(!eager || !selected.conversions.is_empty(), "no /GL inputs selected for /LTCG:OFF");
            let requests = selected.conversion_inputs(datas)?;
            prepared.generated = (!requests.is_empty()).then_some(MsvcCodegen::PerFile);
            let converted = bald_c2_driver::batches::run(par, &requests, |modules| {
                let dir = tempfile::Builder::new().prefix("convert-").tempdir_in(work.path())?;
                let batch = Manifest::conversions(machine, modules)?;
                let inputs = modules.iter().map(|&(_, bytes)| bytes);
                let objects = bald_c2_driver::convert(dir.path(), batch, inputs, one_shot).with_context(|| {
                    let mut paths = modules.iter().map(|&(i, _)| paths[i].display().to_string()).collect::<Vec<_>>();
                    paths.dedup();
                    format!("converting {}", paths.join(", "))
                })?;
                for object in &objects {
                    let at = if bald_coff_archive::is_bigobj(object) { 6 } else { 0 };
                    ensure!(object[at..].starts_with(&machine.to_le_bytes()), "invalid converted COFF");
                }
                Ok(objects)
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
        fs::write(work.path().join("inputs.rsp"), &files)?;
        let cmd = command.as_mut().context("missing MSVC LINK command")?.arg("@inputs.rsp");
        let output =
            bald_process_lifetime::child::output(cmd).with_context(|| format!("starting {:?}", cmd.get_program()))?;
        let detail = || {
            let mut text =
                format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            for (staged, original) in files.lines().zip(paths.iter()) {
                let name = staged.trim_start_matches("/wholearchive:");
                if text.contains(name) {
                    text.push_str(&format!("\n{name} = {}", original.display()));
                }
            }
            text
        };
        ensure!(output.status.success(), "MSVC LTCG failed ({}): {}", output.status, detail());
        let object = match fs::read(work.path().join("generated.iobj")) {
            Ok(mut bytes) => {
                // LINK labels EC code ARM64. Restore its EC identity before building the hybrid code map.
                let at = if bald_coff_archive::is_bigobj(&bytes) { 6 } else { 0 };
                if machine == 0xa641 && bytes.get(at..at + 2) == Some(&ARM64.to_le_bytes()) {
                    bytes[at..at + 2].copy_from_slice(&machine.to_le_bytes());
                }
                Some(bytes)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !eager => None,
            Err(e) => return Err(e).with_context(|| format!("MSVC LTCG did not produce generated.iobj: {}", detail())),
        };
        (object, Selection::default(), output.stdout, Vec::new())
    };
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
        let modules = bald_pe_msvc_ltcg::split(&mut generated, database.as_deref(), previous.as_deref(), &owners)?;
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
    datas.insert(at, bytes);
    modes.insert(at, InputMode::default());
    if !pe.no_default_libraries && !direct {
        prepared.defaults = bald_pe_msvc_inputs::defaults(&log)?;
    }
    Ok(prepared)
}
