//! lld-link options that exist only for link.exe compatibility, which
//! lld-link 23 takes and does nothing with, the lld-link options Bald
//! recognises but refuses by name, and lld-link's `/OPT:` list.
use anyhow::{Result, bail, ensure};
use bald_args_common::IcfArg;
use bald_args_pe::{PeArgs, split_value};
use bald_args_state::IcfRequest;
use bald_args_state::ParseState;
use bald_error::implementation::message as msg;
use std::path::Path;

/// Which settings a `/OPT:` list named, which decide lld-link's defaults
/// for the others.
#[derive(Default)]
pub struct OptNamed {
    pub reference: bool,
    pub icf: bool,
}

/// Take lld-link's `/OPT:a,b,...` (`options` is the list), as lld-link 23
/// reads it.
pub fn opt(options: &str, state: &mut ParseState<'_>) -> Result<OptNamed> {
    let mut named = OptNamed::default();
    let mut after_icf = false;
    for option in options.split(',') {
        let lower = option.to_ascii_lowercase();
        let number = |value: &str| value.bytes().all(|b| b.is_ascii_digit()) && !value.is_empty();
        let after_icf = std::mem::replace(&mut after_icf, lower == "icf");
        match lower.as_str() {
            // link.exe still reads its older ICF,N too, which Tcl's build uses.
            _ if after_icf && number(&lower) => {}
            "ref" | "noref" => {
                state.elf_layout.args.gc_sections = lower == "ref";
                named.reference = true;
            }
            // lld-link reads ICF=N (link.exe's iteration count) as ICF.
            _ if lower == "icf" || lower.starts_with("icf=") => {
                state.common.icf = IcfRequest::Mode(IcfArg::All);
                named.icf = true;
            }
            "safeicf" | "noicf" => {
                state.common.icf = IcfRequest::Mode(if lower == "safeicf" { IcfArg::Safe } else { IcfArg::None });
                named.icf = true;
            }
            // Bald merges no string tails, which only shrinks .rdata;
            // lld-link ignores LBR.
            // The new pass manager's debug output is LLVM's, and changes no output.
            "lldtailmerge" | "nolldtailmerge" | "lbr" | "nolbr" | "ltodebugpassmanager" | "noltodebugpassmanager" => {}
            _ if lower.starts_with("lldlto=") => {
                // LLVM's getAsInteger(10): `03` is 3.
                let level: Option<u8> = decimal_level(&lower["lldlto=".len()..]);
                let Some(level) = level else {
                    bail!("/opt:lldlto: LTO optimization level must be 0, 1, 2 or 3");
                };
                let options = &mut state.common.args.llvm_options;
                options.retain(|option| !matches!(option.as_str(), "-O0" | "-O1" | "-O2" | "-O3"));
                options.push(format!("-O{level}"));
                state.elf_link.args.plugin_opts.push(format!("O{level}"));
            }
            _ if lower.starts_with("lldltocgo=") => {
                let text = &lower["lldltocgo=".len()..];
                let Some(level) = decimal_level(text) else {
                    bail!("/opt:lldltocgo: invalid codegen optimization level: {text}");
                };
                state.pe.lto_tuning.codegen_level = Some(level);
            }
            // lld's thread-pool strategy: `all` is every hardware thread,
            // and 0 or nothing its default, the link's thread count.
            _ if lower.starts_with("lldltojobs=") => {
                state.pe.lto_tuning.jobs = jobs(&lower["lldltojobs=".len()..], "/opt:lldltojobs")?;
            }
            _ if lower.starts_with("lldltopartitions=") => {
                let count = &lower["lldltopartitions=".len()..];
                let partitions =
                    (number(count)).then(|| count.parse::<u32>().ok()).flatten().filter(|count| *count != 0);
                let Some(partitions) = partitions else {
                    return Err(msg(format!("/opt:lldltopartitions: invalid partition count: {count}")));
                };
                state.pe.lto_tuning.partitions = Some(partitions as usize);
            }
            _ => {
                return Err(msg(format!(
                    "/OPT:{option} is not implemented for PE/COFF; supported values are REF, NOREF, \
                 ICF[=N], SAFEICF, NOICF, LLDLTO=N, LLDLTOCGO=N, LLDLTOJOBS=N, \
                 LLDLTOPARTITIONS=N, [NO]LLDTAILMERGE and [NO]LBR"
                )));
            }
        }
    }
    Ok(named)
}

/// An lld job count, as LLVM's get_threadpool_strategy reads it: `all` is
/// every hardware thread (`Some(0)`), and 0 or nothing the default.
fn jobs(text: &str, option: &str) -> Result<Option<usize>> {
    Ok(match text {
        "all" => Some(0),
        "" => None,
        _ => match text.bytes().all(|b| b.is_ascii_digit()).then(|| text.parse::<u32>()) {
            Some(Ok(0)) => None,
            Some(Ok(jobs)) => Some(jobs as usize),
            _ => return Err(msg(format!("{option}: invalid job count: {text}"))),
        },
    })
}

fn known_plugin_option(option: &str) -> bool {
    if option.starts_with('-') || option.starts_with('O') || bald_args_state::is_gcc_lto_wrapper(option) {
        return true;
    }
    let (name, value) = split_value(option, '=');
    match name {
        "emit-asm" | "emit-llvm" | "disable-verify" | "save-temps" | "thinlto" | "cs-profile-generate" => {
            value.is_none()
        }
        "mcpu" | "jobs" | "cache-dir" | "cache-policy" | "lto-partitions" | "lto-wrapper" | "cs-profile-path"
        | "dwo_dir" => value.is_some(),
        _ => false,
    }
}

/// Return true for plugin operands consumed by MinGW before forwarding ordinary LLVM options.
pub fn ignore_mingw_plugin_option(option: &str) -> Result<bool> {
    // MinGW accepts this GNU plugin operand without enabling COFF indexing.
    if option == "thinlto-index-only" || option.starts_with("thinlto-index-only=") {
        return Ok(true);
    }
    if !known_plugin_option(option) {
        anyhow::bail!("unknown plugin option '{option}'");
    }
    Ok(false)
}

/// Apply one MinGW linker option's expansion before it joins the GNU plugin arguments.
/// A raw plugin option of the same name does not request COFF index artifacts.
pub fn mingw_lto_linker_options(options: &[String], tuning: &mut bald_llvm_lto_types::Tuning) -> Result<()> {
    for option in bald_lto_control::native::options(options.iter().map(String::as_str)) {
        let key = option.name;
        match key {
            "thinlto-index-only"
            | "thinlto-emit-imports-files"
            | "thinlto-object-suffix-replace"
            | "thinlto-prefix-replace" => {
                lto_option(key, option.value, tuning)?;
            }
            "sample-profile" | "cs-profile-path" => {
                let value = option.value.unwrap_or("");
                let profile = tuning.profiles.get_or_insert_with(Default::default);
                if key == "sample-profile" {
                    profile.sample = Some(value.into());
                } else {
                    profile.cs_profile = Some(value.into());
                }
            }
            "cs-profile-generate" => {
                tuning.profiles.get_or_insert_with(Default::default).generate_cs = true;
            }
            _ => {}
        }
    }
    Ok(())
}

/// In a GNU-style link, ld.lld's LTO options, which reach Bald as the
/// LLVMgold `-plugin-opt=` spellings (`--thinlto-cache-dir=DIR` is
/// `cache-dir=DIR`), and which a PE link takes as ld.lld's MinGW driver
/// passes them to lld-link. Those for a GNU-style `-plugin` (`plugins`, the
/// last and the earlier ones) are GCC's.
/// `-mllvm` options are among `plugin_opts` too, and are in `llvm_options`
/// already. The cache directory is taken only in a PE emulation
/// (`pe_emulation`): a cache directory marks the link as PE/COFF before any
/// input is read, and ld.lld's ELF driver reads `--thinlto-cache-dir` too.
///
/// A PE link loads no `-plugin`: `warn` reports each named in a PE
/// emulation that is not a compiler's, by its name alone, since MinGW GCC
/// passes its own `liblto_plugin` on every link.
pub fn mingw_lto(
    plugins: (Option<&str>, &[(String, Vec<String>)]),
    pe_emulation: bool,
    plugin_opts: &[String],
    llvm_options: &[String],
    (pe, warn): (&mut PeArgs, impl Fn(&str)),
) -> Result<()> {
    if let Some(last) = plugins.0 {
        if pe_emulation {
            for path in plugins.1.iter().map(|(path, _)| path.as_str()).chain([last]) {
                if !bald_lto_abi::plugin::compiler_plugin(path) {
                    warn(&bald_lto_abi::plugin::undriven_plugin_warning(path, bald_lto_abi::plugin::Undriven::Pe));
                }
            }
        }
        return Ok(());
    }
    let mut from_mllvm = llvm_options.to_vec();
    let tuning = &mut pe.lto_tuning;
    let mut optimize = None;
    for option in plugin_opts {
        let level = option.strip_prefix('O').or_else(|| option.strip_prefix("-O"));
        if let Some(level) = level.filter(|level| matches!(*level, "0" | "1" | "2" | "3")) {
            optimize = Some(level.parse::<u8>()?);
        } else if let Some(text) = option.strip_prefix('O').filter(|_| pe_emulation) {
            // ld.lld's MinGW driver passes `O<n>` on as `/opt:lldlto=<n>`.
            let Some(level) = decimal_level(text) else { bail!("/opt:lldlto: invalid optimization level: {text}") };
            optimize = Some(level);
        } else if option.starts_with('-') {
            match from_mllvm.iter().position(|taken| taken == option) {
                Some(at) => _ = from_mllvm.remove(at),
                None => tuning.backend.push(option.clone()),
            }
        } else if let Some(cpu) = option.strip_prefix("mcpu=") {
            tuning.backend.push(format!("-mcpu={cpu}"));
        } else if let Some(count) = option.strip_prefix("jobs=") {
            tuning.jobs = jobs(count, "--thinlto-jobs")?;
        } else if let Some(directory) = option.strip_prefix("cache-dir=") {
            if pe_emulation {
                pe.lto_cache = Some(directory.into());
            }
        } else if let Some(policy) = option.strip_prefix("cache-policy=") {
            cache_policy(policy)?;
            tuning.cache_policy = Some(policy.to_owned());
        } else if let Some(count) = option.strip_prefix("lto-partitions=") {
            tuning.partitions = count.parse().ok().filter(|count| *count != 0);
        } else if option == "emit-asm"
            || bald_lto_control::Control::is(option, &[bald_lto_control::ControlKind::EmitAsm])
        {
            // ld.lld's MinGW driver passes `/lldemit:asm`. It has no
            // `--lto-emit-llvm`, which Bald takes as `/lldemit:llvm`.
            tuning.emit_asm = true;
        } else if option == "emit-llvm"
            || bald_lto_control::Control::is(option, &[bald_lto_control::ControlKind::EmitLlvm])
        {
            tuning.emit_llvm = true;
        } else if option == "disable-verify" {
            tuning.backend.push("-disable-llvm-verifier".into());
        } else if option == "cs-profile-generate" {
            // ld.lld's MinGW driver passes these, as clang emits them, as
            // `/lto-cs-profile-generate`, `/lto-cs-profile-file:` and `/dwodir:`.
            tuning.profiles.get_or_insert_with(Default::default).generate_cs = true;
        } else if let Some(path) = option.strip_prefix("cs-profile-path=") {
            tuning.profiles.get_or_insert_with(Default::default).cs_profile = Some(path.into());
        } else if let Some(directory) = option.strip_prefix("dwo_dir=") {
            tuning.dwo_dir = Some(directory.into());
        }
    }
    if let Some(level) = optimize {
        tuning.backend.push(format!("-O{level}"));
    }
    Ok(())
}

/// How a recognized MinGW option contributes to the COFF command.
#[derive(Debug, PartialEq, Eq)]
#[must_use]
pub enum MingwAction {
    /// No COFF word. For example, guard flags update the MinGW defaults.
    Handled,
    /// A COFF spelling generated by the driver.
    Translated(String),
    /// A verbatim word to append after all translations on a MinGW link.
    Xlink(String),
}

/// Identify the action while consuming the operand. The caller need not
/// recognize joined, separate or one-dash spellings a second time.
pub fn mingw_action<'a>(
    arg: &'a str,
    pe_gnu: bool,
    next: impl FnMut() -> Option<&'a str>,
    pe: &mut PeArgs,
) -> Result<Option<MingwAction>> {
    let name = match (arg.strip_prefix("--"), arg.strip_prefix('-')) {
        (Some(name), _) => name,
        (None, Some(name)) if pe_gnu => name,
        _ => return Ok(None),
    };
    let (name, joined) = split_value(name, '=');
    let action = mingw_word(name, joined, next, pe)?;
    if action.is_some() && pe.gnu_pe_option.is_none() {
        pe.gnu_pe_option = Some(format!("--{name}"));
    }
    Ok(action)
}

fn mingw_word<'a>(
    name: &str,
    joined: Option<&'a str>,
    mut next: impl FnMut() -> Option<&'a str>,
    pe: &mut PeArgs,
) -> Result<Option<MingwAction>> {
    let key = match (name, joined) {
        ("guard-cf" | "no-guard-cf", None) => {
            pe.mingw_guard.0 = Some(name == "guard-cf");
            return Ok(Some(MingwAction::Handled));
        }
        ("guard-longjmp" | "no-guard-longjmp", None) => {
            pe.mingw_guard.1 = Some(name == "guard-longjmp");
            return Ok(Some(MingwAction::Handled));
        }
        // Bare --functionpadmin selects the machine's default padding.
        ("functionpadmin", None) => return Ok(Some(MingwAction::Translated("/functionpadmin".into()))),
        ("Xlink" | "delayload" | "functionpadmin", _) => name,
        ("dependent-load-flag", _) => "dependentloadflag",
        ("undefined-glob", _) if pe.lld_mingw => "includeglob",
        _ => return Ok(None),
    };
    let operand = match joined {
        Some(value) => value,
        None => next().ok_or_else(|| msg(format!("--{name}: missing argument")))?,
    };
    Ok(Some(if key != "Xlink" {
        MingwAction::Translated(format!("/{key}:{operand}"))
    } else if operand.is_empty() {
        // lld-link skips the empty argument passed by --Xlink=.
        MingwAction::Handled
    } else {
        MingwAction::Xlink(operand.to_owned())
    }))
}

/// For callers that only need the generated words. Use [`mingw_action`]
/// when assembling a command, to preserve the position of `--Xlink`.
pub fn mingw_option<'a>(
    arg: &'a str,
    pe_gnu: bool,
    next: impl FnMut() -> Option<&'a str>,
    pe: &mut PeArgs,
) -> Result<Option<Vec<String>>> {
    Ok(mingw_action(arg, pe_gnu, next, pe)?.map(|action| match action {
        MingwAction::Handled => Vec::new(),
        MingwAction::Translated(word) | MingwAction::Xlink(word) => vec![word],
    }))
}

/// What only the whole command line decides for ld.lld's MinGW options:
/// `--guard-cf` is lld-link's `/guard:cf,longjmp` unless
/// `--no-guard-longjmp` says `nolongjmp`; `--guard-longjmp` alone warns.
pub fn mingw_guard(pe: &mut PeArgs, warn: impl FnOnce(&str)) {
    match pe.mingw_guard {
        (Some(true), longjmp) => {
            pe.guard_cf = true;
            pe.guard_longjmp = longjmp.unwrap_or(true);
        }
        (_, Some(true)) => warn("parameter --guard-longjmp only takes effect when used with --guard-cf"),
        _ => {}
    }
}

/// Check a ThinLTO cache pruning policy (`/lldltocachepolicy:`) as LLVM's
/// parseCachePruningPolicy reads it, so a bad one fails as in lld-link,
/// whether or not the link compiles bitcode.
pub fn cache_policy(policy: &str) -> Result<()> {
    if policy.is_empty() {
        return Ok(());
    }
    bald_lld_lto_options::cache_policy::check(policy.split(':'))
        .map_err(|error| msg(format!("/lldltocachepolicy: invalid cache policy: {error}")))
}

/// Whether lld-link 23 takes `/name` (`value` `None`) or `/name:value`, with
/// `name` in lower case, as a link.exe option it ignores. MSBuild passes
/// several of these on every link (`/ERRORREPORT:PROMPT`, `/TLBID:1`).
/// The `/CLR...` options only affect images with a CLR header, which Bald
/// never writes, so they are accepted and ignored too (LLD #35687). So are
/// those for .NET assemblies: link.exe does not even open the files that they
/// name if the image is none (libusb has `/ASSEMBLYRESOURCE:libusb-1.0.rc`). So is
/// `/WINMD:NO` (which MSBuild passes), asking for no metadata file (LLD #58445).
pub fn ignored(name: &str, value: Option<&str>) -> bool {
    match value {
        Some(value) if name == "winmd" => value.eq_ignore_ascii_case("no"),
        None => matches!(
            name,
            "ignoreidl"
                | "ltcg"
                | "assemblydebug"
                | "throwingnew"
                | "editandcontinue"
                | "fastfail"
                | "kernel"
                | "pdbcompress"
                | "emitpogophaseinfo"
                | "nocoffgrpinfo"
                | "noexp"
                | "novcfeature"
                | "clrunmanagedcodecheck"
                | "noassembly"
        ),
        Some(_) => matches!(
            name,
            "errorreport"
                | "idlout"
                | "ilk"
                | "ltcg"
                | "assemblydebug"
                | "maxilksize"
                | "tlbid"
                | "tlbout"
                | "guardsym"
                | "clrthreadattribute"
                | "clrimagetype"
                | "clrsupportlasterror"
                | "clrunmanagedcodecheck"
                | "assemblyresource"
                | "assemblylinkresource"
                | "assemblymodule"
                | "keyfile"
                | "keycontainer"
        ),
    }
}

/// lld-link options Bald recognises but cannot honour.
pub fn unsupported(name: &str) -> bool {
    matches!(
        name,
        "thinlto-distributor"
            | "thinlto-distributor-arg"
            | "thinlto-remote-compiler"
            | "thinlto-remote-compiler-arg"
            | "thinlto-remote-compiler-prepend-arg"
    )
}

/// Stop after ThinLTO indexing. A joined value names the list of modules.
fn request_index(list: Option<&Path>, tuning: &mut bald_llvm_lto_types::Tuning) {
    let thin = tuning.thin_lto.get_or_insert_with(Default::default);
    thin.index_only.request(list);
}

/// Distributed ThinLTO controls already implemented by the shared helper.
pub fn lto_option(name: &str, value: Option<&str>, tuning: &mut bald_llvm_lto_types::Tuning) -> Result<bool> {
    match name {
        "lto-sample-profile" | "lto-cs-profile-file" => {
            let value =
                value.filter(|value| !value.is_empty()).ok_or_else(|| msg(format!("/{name} requires a value")))?;
            let profile = tuning.profiles.get_or_insert_with(Default::default);
            if name == "lto-sample-profile" {
                profile.sample = Some(value.into());
            } else {
                profile.cs_profile = Some(value.into());
            }
        }
        "lto-cs-profile-generate" => {
            ensure!(value.is_none(), "unexpected value for /{name}");
            tuning.profiles.get_or_insert_with(Default::default).generate_cs = true;
        }
        "lto-obj-path" => {
            let value =
                value.filter(|value| !value.is_empty()).ok_or_else(|| msg(format!("/{name} requires a value")))?;
            tuning.thin_lto.get_or_insert_with(Default::default).native_object = Some(value.into());
        }
        "thinlto-index-only" => request_index(value.map(Path::new), tuning),
        "thinlto-emit-imports-files" => {
            ensure!(value.is_none(), "unexpected value for /{name}");
            tuning.thin_lto.get_or_insert_with(Default::default).emit_imports = true;
        }
        "thinlto-prefix-replace" | "thinlto-object-suffix-replace" => {
            let value =
                value.filter(|value| !value.is_empty()).ok_or_else(|| msg(format!("/{name} requires a value")))?;
            let count = value.split(';').count();
            ensure!(
                count == 2 || name == "thinlto-prefix-replace" && count == 3,
                "/{name} expects old;new{}",
                if name == "thinlto-prefix-replace" { "[;native]" } else { "" }
            );
            let thin = tuning.thin_lto.get_or_insert_with(Default::default);
            if name == "thinlto-prefix-replace" {
                thin.prefix_replace = Some(value.into());
            } else {
                thin.suffix_replace = Some(value.into());
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

/// lld-link selects one stage per occurrence, or every stage with the bare flag.
pub fn save_temps(value: Option<&str>, pe: &mut PeArgs) -> Result<()> {
    let temps = pe.lto_tuning.save_temps.get_or_insert_default();
    if let Some(stage) = value {
        let stage = bald_lto_control::SaveTempsStage::of(stage)
            .ok_or_else(|| anyhow::anyhow!("unknown /lldsavetemps value: {stage}"))?;
        if !temps.stages.contains(&stage) {
            temps.stages.push(stage);
        }
    } else {
        temps.stages = bald_lto_control::SaveTempsStage::ALL.to_vec();
    }
    Ok(())
}

fn decimal_level<T: TryFrom<u64>>(text: &str) -> Option<T> {
    bald_args_spelling::numbers::llvm_unsigned(text, 10).filter(|level| *level <= 3)?.try_into().ok()
}

/// Joined options whose empty argument is accepted by lld-link.
pub fn empty_joined(key: &str, state: &mut ParseState<'_>) -> bool {
    match key.to_ascii_lowercase().as_str() {
        "libpath" => state.input.lib_dirs.push(".".into()),
        "implib" => state.pe.out_implib = None,
        // lld-link records the PDB path itself when the alternate is empty.
        "pdbaltpath" => state.pe.pdb_alt_path = None,
        "pdbsourcepath" => state.pe.pdb_source_path = None,
        "manifestfile" => state.pe.manifest_file = None,
        "print-symbol-order" => state.pe.print_symbol_order = None,
        "lldltocache" => state.pe.lto_cache = None,
        "dwodir" => state.pe.lto_tuning.dwo_dir = None,
        "manifestuac" => state.pe.set_manifest_uac("").expect("empty UAC resets defaults"),
        "natvis" | "ignore" | "wholearchive" | "manifestdependency" | "discard-section" | "exclude-symbols"
        | "includeoptional" | "includeglob" | "lto-obj-path" | "pdbstream" | "defarm64native" | "wrap" => {}
        _ => return false,
    }
    true
}

/// Whether an explicit REF turns the incremental layout off, as in
/// link.exe. Not where `/DEBUG` and an explicit NOICF stand beside it: that
/// asks for a debug image without its unused code, which patches can keep
/// so (`bald_pe_incr_live`). REF alone is what release builds pass, and
/// what a build that wants no padding in its image is used to passing.
pub fn ref_forbids_patches(state: &ParseState<'_>, explicit_ref: bool, explicit_icf: bool) -> bool {
    let folds = state.common.icf.mode() != bald_args_common::IcfArg::None;
    explicit_ref && state.elf_layout.args.gc_sections && !(state.pe.debug_keep_sections && explicit_icf && !folds)
}

pub fn incremental_ref_warning(state: &ParseState<'_>, explicit_ref: bool, explicit_icf: bool) -> bool {
    state.pe.lld_link && state.elf_link.args.incremental && ref_forbids_patches(state, explicit_ref, explicit_icf)
}

/// An explicit /incremental is ignored, with lld-link's warning, beside
/// /profile, /order, an explicit ICF, or a REF that forbids patches. As in link.exe, the REF
/// that is the default without /debug does not turn it off.
pub fn lld_incremental_override(state: &mut ParseState<'_>, explicit_ref: bool, explicit_icf: bool) {
    if !state.elf_link.args.incremental {
        return;
    }
    let profile = state.pe.profile;
    let gc = ref_forbids_patches(state, explicit_ref, explicit_icf);
    let icf = explicit_icf && state.common.icf.mode() != bald_args_common::IcfArg::None;
    state.pe.incremental_ignored = if profile {
        Some("ignoring '/incremental' due to '/profile' specification")
    } else if !state.pe.order.is_empty() {
        Some("ignoring '/incremental' due to '/order' specification")
    } else if gc {
        Some("ignoring '/incremental' because REF is enabled; use '/opt:noref' to disable")
    } else if icf {
        Some("ignoring '/incremental' because ICF is enabled; use '/opt:noicf' to disable")
    } else {
        None
    };
    state.elf_link.args.incremental = state.pe.incremental_ignored.is_none();
}

/// Last-wins SDK path options use an empty joined value to cancel an earlier one.
pub fn joined_path(value: Option<&str>, arg: &str) -> Result<Option<String>> {
    let value = value.ok_or_else(|| msg(format!("{arg} requires a value")))?;
    Ok((!value.is_empty()).then(|| value.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::{cache_policy, ignored};

    #[test]
    fn cache_policies_read_as_llvm_reads_them() {
        for good in [
            "",
            "prune_interval=1h",
            "cache_size=10%:cache_size_bytes=40g:cache_size_files=100000",
            "prune_after=0x10s:cache_size_bytes=12",
        ] {
            cache_policy(good).unwrap();
        }
        for (bad, message) in [
            ("bogus=1", "Unknown key: 'bogus'"),
            ("cache_size=10", "'10' must be a percentage"),
            ("cache_size=101%", "must be between 0 and 100"),
            ("prune_interval=1d", "must end with one of"),
            ("prune_after=", "Duration must not be empty"),
            ("cache_size_files=x", "'x' not an integer"),
            (":cache_size=0%", "Unknown key: ''"),
            ("cache_size=0%:", "Unknown key: ''"),
        ] {
            let error = cache_policy(bad).unwrap_err().to_string();
            assert!(error.contains(message), "{bad}: {error}");
        }
    }

    #[test]
    fn link_exe_options_are_ignored_in_lld_link_forms_only() {
        assert!(ignored("errorreport", Some("prompt")));
        assert!(ignored("errorreport", Some("")));
        assert!(!ignored("errorreport", None));
        assert!(ignored("ltcg", None) && ignored("ltcg", Some("incremental")));
        assert!(ignored("noexp", None));
        assert!(!ignored("noexp", Some("x")));
        assert!(ignored("clrthreadattribute", Some("STA")));
        assert!(!ignored("nologo", None), "taken by the core options");
        assert!(ignored("winmd", Some("NO")));
        assert!(!ignored("winmd", None) && !ignored("winmd", Some("only")));
    }
}
