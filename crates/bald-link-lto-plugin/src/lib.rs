#![cfg_attr(windows, allow(dead_code))]
pub mod generated;
pub mod runtime;
use anyhow::{Result, bail};
use bald_elf_lto_own_cache::OwnCache;
use bald_error::implementation::{io_context as io_lit, io_context_message as io_msg};
use bald_gcc_lto_discovery::{default_lto_wrapper, default_plugin, select_llvm_plugin};
use bald_gcc_lto_route::{GccLtoWrapper, route_gcc_lto_options, route_gcc_lto_tunables, route_gcc_relocatable_options};
use bald_input_load::InputContext;
use bald_input_scan::is_slim_lto;
use bald_input_types::RawInput;
use bald_lto::{GeneratedInputs, InputFdPolicy, LtoPlugin};
use bald_lto_abi::{OnloadFailed, OutputKind};
use bald_lto_control::{Control, ControlKind as Kind, gcc_options, lld_controls};
use bald_lto_index::host::Host;
use std::ffi::c_int;
use std::path::{Path, PathBuf};
#[derive(Clone, Copy)]
pub struct PluginOptions<'a> {
    pub path: Option<&'a str>,
    pub previous: &'a [(String, Vec<String>)],
    pub arguments: &'a [String],
    pub output: &'a Path,
    pub kind: OutputKind,
    pub save_temps: bool,
    pub lld: bool,
    pub lld_driver_plugin: Option<&'a str>, // ld.lld mode: the driver's compiler plugin.
    pub script: bool,                       // A linker script's SECTIONS lay out the output.
    /// Whether plugin discovery may remember the installed compiler's
    /// answer: the link's cache setting (`--cache`, `BALD_CACHE`) is on.
    pub remember_discovery: bool,
    /// Where a process started for one request reports ([`bald_env::isolated`]).
    pub outcome: Option<&'a Path>,
}
pub struct PluginSetup<'link> {
    pub plugin: Host<'link>,
    pub index: Option<bald_lto_index::Plan<'link>>,
    own_cache: Option<OwnCache>,
    pub gcc: bool,
    pub resolution_file: Option<tempfile::NamedTempFile>,
    pub gcc_wrapper: Option<GccLtoWrapper>,
}
/// Finish an assembly-only link when no IR survived archive selection.
pub fn finish_empty_assembly(arguments: &[String], outcome: Option<&Path>) -> Result<()> {
    if arguments.iter().any(|option| Control::is(option, &[Kind::EmitAsm])) {
        anyhow::ensure!(
            !bald_execution::embedded(),
            "LTO assembly output requires LinkOptions::with_isolated_linker for embedded linking"
        );
        bald_env::isolated::complete(outcome)?;
        std::process::exit(0);
    }
    Ok(())
}
fn is_gcc_plugin(path: &str) -> bool {
    path.contains("lto_plugin") && Path::new(path).is_file()
}
/// Whether an explicit GNU plugin or an input without machine code requires a plugin.
pub fn requested(
    par: &bald_par::Par,
    input_context: &InputContext<'_>,
    raw: &[RawInput<'_>],
    config: PluginOptions<'_>,
) -> bool {
    let storage = input_context.storage();
    // `ld -r` alone keeps GCC's IR. Its own compiler, maybe a cross one, can read that later.
    let gcc_driver = config.lld_driver_plugin.is_some_and(is_gcc_plugin);
    let preserve_gcc = !gcc_driver && config.kind.is_relocatable() && config.previous.is_empty();
    config.path.is_some()
        || raw.iter().any(|unit| {
            matches!(unit, RawInput::Lto(unit)
                if (!preserve_gcc || bald_input_scan::is_bitcode(unit.data))
                    && is_slim_lto(par, storage, unit.name, unit.data))
        })
}
/// Configure and load the selected linker plugin, including the GCC wrapper
/// environment that compiler drivers normally supply on our behalf. `None`
/// when no plugin was named and every IR input also has machine code, or
/// the plugin found for it declined to load.
fn load_plugin<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    raw: &[RawInput<'link>],
    config: PluginOptions<'_>,
    wrap: &[String],
    session: std::rc::Rc<bald_par::Turn<'static>>,
) -> Result<Option<PluginSetup<'link>>> {
    // GCC supplies its plugin for final links even if every LTO input has
    // machine code. Use the IR in that case too. With -fno-lto GCC omits
    // the plugin, and -r can preserve both halves of a fat object.
    let driver = config.lld_driver_plugin.filter(|path| is_gcc_plugin(path));
    let optimize_fat = bald_lto::ENABLED && driver.is_some() && !config.kind.is_relocatable();
    if !optimize_fat && !requested(par, input_context, raw, config) {
        return Ok(None);
    }
    anyhow::ensure!(
        bald_lto::ENABLED,
        "this Bald was built without LTO support; reinstall with the default `lto` feature"
    );
    if bald_execution::embedded() {
        return Err(bald_error::unsupported(
            "GNU LTO plugins require LinkOptions::with_isolated_linker for embedded linking",
        ));
    }
    let llvm = raw.iter().any(|unit| matches!(unit, RawInput::Lto(unit) if bald_input_scan::is_bitcode(unit.data)));
    let (plugin_path, named) = if let Some(path) = config.path {
        (Some(path.to_owned()), true)
    } else if llvm {
        let bitcode = raw.iter().filter_map(|unit| match unit {
            RawInput::Lto(unit) => Some((unit.name, unit.data)),
            RawInput::Object(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
        });
        let minimum = config.arguments.iter().any(|option| Control::is(option, &[Kind::UnifiedLto])).then_some(20);
        let configured = bald_elf_lto_relink::llvm_plugin(input_context)?;
        let named = configured.is_some();
        (select_llvm_plugin(configured, bitcode, input_context.verbose(), minimum, config.remember_discovery)?, named)
    } else {
        // ld.lld mode: the GCC that wrote the IR, not whichever `gcc` is on PATH.
        (driver.map(str::to_owned).or_else(default_plugin), false)
    };
    let Some(plugin_path) = plugin_path else {
        bail!(
            "{}, or recompile with -ffat-lto-objects or without -flto",
            if llvm {
                "LTO input present but no linker plugin found (pass -plugin <LLVMgold.so>)"
            } else {
                "GCC LTO input holds no machine code and GCC's LTO plugin was not found (bald uses the compiler \
             driver's -plugin, else asks `gcc -print-file-name=liblto_plugin.so`); link through the GCC that compiled it"
            }
        );
    };
    LtoPlugin::prepare_runtime()?;
    let filename = || Path::new(&plugin_path).file_name().and_then(|file| file.to_str());
    let gcc = (config.path.is_some() || !llvm) && filename().is_some_and(|file| file.contains("lto_plugin"));
    let barriers = if !config.lld && !wrap.is_empty() && filename().is_some_and(|s| s.starts_with("LLVMgold")) {
        runtime::gnu_barriers(raw, wrap)
    } else {
        None
    };
    let wrap = barriers.as_deref().unwrap_or(wrap);
    let mut options = if gcc && config.lld {
        gcc_options(lld_controls(config.arguments))
    } else {
        Control::without(config.arguments, &[Kind::SaveTemps])
    };
    let mut resolution_file = None;
    let mut gcc_wrapper = None;
    if gcc {
        let wrapper_option = options.iter().position(|option| option.ends_with("lto-wrapper"));
        let explicit_wrapper = wrapper_option.map(|index| PathBuf::from(&options[index]));
        // ld.lld mode drops the driver's options; collect2 exports its lto-wrapper, which honours -B.
        let driver = config.lld_driver_plugin == Some(plugin_path.as_str());
        let exported = bald_env::get(bald_env::Var::CollectLtoWrapper).filter(|_| driver).map(PathBuf::from);
        let beside = Path::new(&plugin_path).parent().map(|directory| directory.join("lto-wrapper"));
        let real_wrapper = match explicit_wrapper {
            Some(path) => path.is_file().then_some(path),
            None => [exported, beside].into_iter().flatten().find(|path| path.is_file()).or_else(default_lto_wrapper),
        };
        let Some(real_wrapper) = real_wrapper else {
            bail!("GCC LTO plugin {plugin_path} has no usable lto-wrapper");
        };
        let wrapper = GccLtoWrapper::create(&real_wrapper).map_err(|error| {
            io_msg(error, format!("cannot create child environment proxy for {}", real_wrapper.display()))
        })?;
        let proxy = bald_input_file_name::of_path(wrapper.plugin_path()).into_owned();
        if let Some(index) = wrapper_option {
            options[index] = proxy;
        } else {
            options.insert(0, proxy);
        }
        gcc_wrapper = Some(wrapper);
        let have_resolution = options.iter().any(|option| option.starts_with("-fresolution="));
        if !have_resolution {
            let file = tempfile::Builder::new()
                .prefix("bald-lto-")
                .suffix(".res")
                .tempfile()
                .map_err(|error| io_lit(error, "cannot create GCC LTO resolution control file"))?;
            options.push(format!("-fresolution={}", bald_input_file_name::of_path(file.path())));
            resolution_file = Some(file);
        }
        if config.kind.is_relocatable() && !options.iter().any(|option| option == "-linker-output-known") {
            options.push("-linker-output-known".to_owned());
        }
    }
    if config.save_temps && !gcc {
        options.push("save-temps".to_owned()); // As ld.lld: LLVM's stages beside the output.
    }
    if config.lld && !gcc {
        // A SECTIONS script places LTO code as it would native code (LLD #64573); explicit options still win.
        // A partial link has no addresses to get wrong, and leaves its sections for the final link to choose from.
        let split = if config.script && !config.kind.is_relocatable() { "=0" } else { "" };
        options.splice(0..0, ["-function-sections", "-data-sections"].map(|option| format!("{option}{split}")));
        options.push(Control::SectionPolicy.to_string());
    }
    if filename().is_some_and(|file| file.starts_with("LLVMgold")) {
        // --verbose links on one thread, but asks nothing of the compiler.
        limit_jobs(&mut options, bald_execution::explicit_workers().filter(|_| !input_context.verbose()));
    }
    let mut own_cache = None;
    if bald_elf_lto_relink::thinlto_cache(input_context, &mut options, gcc_wrapper.as_mut())? {
        let bitcode = raw.iter().filter_map(|unit| match unit {
            RawInput::Lto(unit) => Some(unit.data.len() as u64),
            RawInput::Object(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
        });
        own_cache = OwnCache::open(&mut options, bitcode.sum(), session.clone());
    }
    if config.lld
        && !gcc
        && bald_lto_assembly::skipped::enabled(&options)
        && bald_lto_assembly::skipped::empty_object_suffix(&options)
    {
        // The host rewrites archive member names. With an empty OLD, LLVMgold
        // would also append NEW after their closing parenthesis; rewrite plain
        // objects in the host too and suppress that second pass.
        for mapping in options.iter().filter_map(|option| option.strip_prefix("thinlto-object-suffix-replace=")) {
            anyhow::ensure!(mapping.split(';').count() == 2, "invalid ThinLTO object suffix replacement");
        }
        options.retain(|option| !option.starts_with("thinlto-object-suffix-replace="));
    }
    // LLVMgold's emit-llvm writes the regular module before optimization;
    // lld's writes each task's module as code generation would see it.
    if config.lld && !gcc && options.iter().any(|option| option == "emit-llvm") {
        options.push(Control::EmitLlvm.to_string());
    }
    let output = direct_assembly_output(&mut options, raw, config);
    let mut index = if !gcc {
        bald_lto_index::Plan::take(&plugin_path, &mut options, config.output, config.kind, wrap, config.outcome)
    } else {
        options.retain(|s| !Control::is(s, &[Kind::EmitIndexFiles, Kind::NativePrefix]));
        None
    };
    let assembly_output = index.as_mut().map(|plan| plan.prepare_assembly()).transpose()?.flatten();
    let output = assembly_output.as_deref().unwrap_or(output.as_ref());
    let fd_policy = if gcc { InputFdPolicy::ReleaseAfterClaim } else { InputFdPolicy::RetainThroughFinish };
    let completes_on_exit =
        if !gcc && index.is_none() { bald_lto_index::reports_on_exit(&options, config.outcome) } else { None };
    let loaded = if index.as_ref().is_some_and(|plan| plan.compilation) {
        Host::isolated(
            &plugin_path,
            &options,
            &output.display().to_string(),
            config.kind,
            wrap,
            session,
            config.outcome,
        )
    } else {
        LtoPlugin::load(
            &plugin_path,
            &options,
            &output.display().to_string(),
            config.kind,
            fd_policy,
            wrap,
            Some(session),
        )
        .map(|plugin| Host::local(&plugin_path, plugin, completes_on_exit))
    };
    let mut plugin = match loaded {
        Ok(plugin) => plugin,
        // A plugin nobody named may decline the link, as GCC's does under
        // -fno-use-linker-plugin; GNU ld then links what machine code there is.
        Err(error) if !named && error.is::<OnloadFailed>() => return Ok(None),
        Err(error) => return Err(error),
    };
    if config.save_temps {
        plugin.preserve_temporaries_on_drop();
    }
    Ok(Some(PluginSetup { plugin, index, own_cache, gcc, resolution_file, gcc_wrapper }))
}
/// As ld.lld, `--threads=N` is the default of `--thinlto-jobs=N`.
fn limit_jobs(options: &mut Vec<String>, threads: Option<usize>) {
    if let Some(threads) = threads
        && !options.iter().any(|option| option.starts_with("jobs="))
    {
        options.push(format!("jobs={threads}"));
    }
}
/// Single-task assembly can use LLVMgold's direct exit path.
fn direct_assembly_output<'a>(
    options: &mut Vec<String>,
    raw: &[RawInput<'_>],
    config: PluginOptions<'a>,
) -> std::borrow::Cow<'a, Path> {
    bald_lto_assembly::direct_output(options, config.output, config.save_temps, config.outcome.is_some(), || {
        raw.iter().all(|input| match input {
            RawInput::Lto(unit) => bald_llvm_irsymtab::bitstream::is_thin(unit.data).is_ok_and(|thin| !thin),
            RawInput::Object(_) | RawInput::Member(_) | RawInput::Dso(_) => true,
        })
    })
}
pub struct BackendShape {
    pub claimed_units: usize,
    pub claimed_bytes: usize,
    pub has_regular: bool,
}
pub fn finish_plugin(
    par: &bald_par::Par,
    setup: &mut PluginSetup<'_>,
    resolutions: Vec<(usize, Vec<c_int>)>,
    output_kind: OutputKind,
    shape: BackendShape,
) -> Result<GeneratedInputs> {
    let BackendShape { claimed_units, claimed_bytes, has_regular } = shape;
    let final_executable = output_kind.is_final_executable();
    let mut options_routed = false;
    if let Some(wrapper) = &mut setup.gcc_wrapper {
        if output_kind.is_relocatable()
            && let Some(current) = wrapper.collect_gcc_options()
            && let Some(routed) = route_gcc_relocatable_options(current, has_regular)
        {
            wrapper
                .set_collect_gcc_options(routed)
                .map_err(|error| io_lit(error, "cannot configure GCC relocatable LTO wrapper"))?;
        }
        if final_executable && let Some(options) = wrapper.collect_gcc_options() {
            let cpus = std::thread::available_parallelism().map_or(1, usize::from);
            if let Some(routed) = route_gcc_lto_options(options, cpus, claimed_units, claimed_bytes) {
                options_routed = true;
                wrapper
                    .set_collect_gcc_options(routed)
                    .map_err(|error| io_lit(error, "cannot configure GCC LTO child options"))?;
            }
        }
        if final_executable
            && let Some(tunables) =
                route_gcc_lto_tunables(bald_env::get(bald_env::Var::GlibcTunables).as_deref(), claimed_bytes)
        {
            wrapper
                .set_glibc_tunables(tunables)
                .map_err(|error| io_lit(error, "cannot configure GCC LTO child allocator"))?;
        }
        wrapper
            .configure_ltrans_route(options_routed, final_executable, claimed_units, claimed_bytes)
            .map_err(|error| io_lit(error, "cannot configure GCC LTRANS child routing"))?;
    }
    match (setup.own_cache.take(), &setup.index) {
        (Some(cache), Some(plan)) => cache.finish(par, &mut setup.plugin, plan, resolutions),
        _ => setup.plugin.finish(resolutions),
    }
}
/// Plugin handles retained until every generated input has been consumed.
pub struct Plugins<'link>(pub Vec<Host<'link>>);
impl Plugins<'_> {
    pub fn cleanup(&mut self) -> Result<()> {
        for plugin in &mut self.0 {
            plugin.cleanup()?;
        }
        Ok(())
    }
}
pub fn load_plugins<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    raw: &[RawInput<'link>],
    config: PluginOptions<'_>,
    wrap: &[String],
) -> Result<Vec<PluginSetup<'link>>> {
    // GNU ld warns about a repeated plugin; its later options go to the first.
    let (mut config, mut seen, mut unique) = (config, Vec::new(), Vec::<(String, Vec<String>)>::new());
    if !config.previous.is_empty() {
        let last = config.path.map(|path| (path, config.arguments));
        for (path, arguments) in config.previous.iter().map(|(p, a)| (p.as_str(), a.as_slice())).chain(last) {
            let canonical = PathBuf::from(path).canonicalize().unwrap_or_else(|_| PathBuf::from(path));
            if let Some(first) = seen.iter().position(|seen| *seen == canonical) {
                input_context.warn(format_args!("duplicated plugin: {}", canonical.display()));
                unique[first].1.extend_from_slice(arguments);
            } else {
                seen.push(canonical);
                unique.push((path.to_owned(), arguments.to_vec()));
            }
        }
        let (last, previous) = unique.split_last().expect("at least one plugin");
        (config.path, config.arguments, config.previous) = (Some(last.0.as_str()), &last.1, previous);
    }
    let session = bald_dynamic_library::library::plugin_session();
    let mut plugins = Vec::new();
    for (path, arguments) in config.previous {
        if let Some(plugin) = load_plugin(
            par,
            input_context,
            raw,
            PluginOptions { path: Some(path), arguments, previous: &[], ..config },
            wrap,
            session.clone(),
        )? {
            plugins.push(plugin);
        }
    }
    if let Some(plugin) = load_plugin(par, input_context, raw, config, wrap, session)? {
        plugins.push(plugin);
    }
    Ok(plugins)
}
#[inline]
pub fn module_name(
    name: &str,
    archive_name_len: u32,
    offset: Option<std::num::NonZeroU64>,
    lld: bool,
) -> std::borrow::Cow<'_, str> {
    bald_input_archive::lto::module_name(name, archive_name_len, offset, lld)
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_thread_count_limits_thinlto_unless_a_job_count_does() {
        let jobs = |options: &[&str], threads| {
            let mut options: Vec<_> = options.iter().map(|option| option.to_string()).collect();
            super::limit_jobs(&mut options, threads);
            options
        };
        assert_eq!(jobs(&["O2"], Some(2)), ["O2", "jobs=2"]);
        assert_eq!(jobs(&["jobs=all", "O2"], Some(2)), ["jobs=all", "O2"]);
        assert_eq!(jobs(&["O2"], None), ["O2"]);
    }
}
