use anyhow::{Result, bail, ensure};
use bald_args_state::ParseState;

/// Take an LLVM LTO option every format shares: `-mllvm` (and lld-link's
/// `/mllvm:`), `--lto-O<n>`, `--lto-adapter` and ld.lld's LTO options as
/// LLVMgold plugin options.
/// Pass on the value of `-mllvm`, spelled `arg` here, to LLVM.
pub fn backend_option(arg: &str, option: &str, llvm: &mut Vec<String>, plugin: &mut Vec<String>) -> Result<()> {
    if option.is_empty() || option.as_bytes().contains(&0) {
        bail!("{arg}: empty or invalid LLVM option");
    }
    // LLVM's options start with `-`; lld rejects anything else, IR or not.
    if !option.starts_with('-') {
        bail!("{arg}: Unknown command line argument '{option}'");
    }
    llvm.push(option.to_owned());
    // ELF uses the linker-plugin interface; native Mach-O/PE LTO uses
    // common.llvm_options. Keep ELF aliases interleaved with -plugin-opt.
    plugin.push(option.to_owned());
    Ok(())
}

pub fn handle<'a>(
    arg: &str,
    argv: &mut impl Iterator<Item = &'a str>,
    state: &mut ParseState<'_>,
    pe_gnu: bool,
) -> Result<bool> {
    if state.common.mode.lld()
        && !state.macho.ld64_syntax
        && !pe_gnu
        && (arg.starts_with("--plugin-opt") || arg.starts_with("-plugin-opt"))
        && plugin_alias(arg, argv, state)?
    {
        return Ok(true);
    }
    // In a PE emulation ld.lld's `--lto-CGO<n>` is lld-link's
    // `/opt:lldltocgo=<n>`, the code-generation level.
    if pe_gnu && let Some(level) = arg.strip_prefix("--lto-CGO").or_else(|| arg.strip_prefix("-lto-CGO")) {
        // MinGW forwards only the joined suffix, even when it is empty.
        // Leave the next word for the scanner and any later override.
        let lld = state.common.mode.lld();
        let level = if lld {
            level
        } else if level.is_empty() {
            bald_args_values::required_value(argv, arg)?
        } else {
            level.strip_prefix('=').unwrap_or(level)
        };
        let codegen = bald_args_spelling::numbers::llvm_unsigned(level, 10).filter(|n| *n <= 3);
        ensure!(codegen.is_some() && (lld || level.len() == 1), "{arg}: invalid codegen optimization level: {level}");
        state.pe.lto_tuning.codegen_level = codegen.map(|n| n as u8);
        return Ok(true);
    }
    let worker = if arg == "--lto-adapter" {
        Some(bald_args_values::required_value(argv, arg)?)
    } else {
        arg.strip_prefix("--lto-adapter=")
    };
    if let Some(path) = worker {
        bald_lld_lto_options::set_adapter(&mut state.macho.lto_adapter, path)?;
        state.pe.lto_adapter = Some(path.into());
        return Ok(true);
    }
    let library = if arg == "--lto-library" {
        Some(bald_args_values::required_value(argv, arg)?)
    } else {
        arg.strip_prefix("--lto-library=")
    };
    if let Some(path) = library {
        ensure!(!path.is_empty(), "{arg}: library path is empty");
        state.macho.lto_library = Some(path.into());
        state.pe.lto_library = Some(path.into());
        return Ok(true);
    }
    let backend = if arg == "-mllvm" || arg == "--mllvm" {
        Some(bald_args_values::required_value(argv, arg)?)
    } else {
        arg.strip_prefix("-mllvm=").or_else(|| arg.strip_prefix("--mllvm=")).or_else(|| {
            // lld-link's `-mllvm:` too: no emulation is named `llvm:...`.
            arg.get(..7)
                .filter(|prefix| prefix.eq_ignore_ascii_case("/mllvm:") || prefix.eq_ignore_ascii_case("-mllvm:"))
                .map(|_| &arg[7..])
        })
    };
    if let Some(option) = backend {
        backend_option(arg, option, &mut state.common.args.llvm_options, &mut state.elf_link.args.plugin_opts)?;
        return Ok(true);
    }
    // LLD spells it with two dashes only: `-lto-O2` is `-l to-O2`, as in GNU ld.
    if let Some(level) = arg
        .strip_prefix("--lto-O")
        .or_else(|| arg.strip_prefix("-lto-O").filter(|_| !state.macho.ld64_syntax && pe_gnu))
    {
        // Joined only, as the drivers' option tables have it: a following
        // word stays an input. `--lto-O=N` is a GNU-mode extension.
        let lld = state.common.mode.lld() || state.macho.ld64_syntax;
        let level = if lld { level } else { level.strip_prefix('=').unwrap_or(level) };
        let level = bald_args_spelling::numbers::llvm_unsigned(level, 10).filter(|n| *n <= 3);
        ensure!(level.is_some(), "{arg}: LTO optimization level must be 0, 1, 2 or 3");
        let level = level.unwrap();
        state.common.args.llvm_options.retain(|option| !matches!(option.as_str(), "-O0" | "-O1" | "-O2" | "-O3"));
        state.common.args.llvm_options.push(format!("-O{level}"));
        state.elf_link.args.plugin_opts.push(format!("O{level}"));
        return Ok(true);
    }
    if let Some(level) = arg.strip_prefix("--lto-CGO") {
        if state.macho.ld64_syntax {
            ensure!(matches!(level, "0" | "1" | "2" | "3"), "invalid codegen optimization level for LTO: {level}");
            state.macho.lto_cgo = level.parse().ok();
        } else {
            let codegen = bald_args_spelling::numbers::llvm_unsigned(level, 10).filter(|n| *n <= 3);
            ensure!(codegen.is_some(), "invalid codegen optimization level for LTO: {level}");
            state.elf_link.lto_cgo = codegen.map(|n| n as u8);
        }
        return Ok(true);
    }
    let mut next = || bald_args_values::required_value(argv, arg).map(str::to_owned);
    if let Some(options) = bald_lld_lto_options::plugin_options(arg, &mut next)? {
        if pe_gnu {
            bald_args_pe_compat::mingw_lto_linker_options(&options, &mut state.pe.lto_tuning)?;
        } else {
            bald_lld_lto_options::check_suffix_replace(&options)?;
            if state.common.mode.lld() {
                bald_lld_lto_options::check_block_list(&options)?;
            }
        }
        // The default has no plugin spelling. Remove the setting it supersedes.
        if arg == "--no-lto-basic-block-address-map" {
            state.elf_link.args.plugin_opts.retain(|opt| opt != "-basic-block-address-map");
        } else if arg == "--lto" || arg.starts_with("--lto=") {
            state.elf_link.args.plugin_opts.retain(|opt| !opt.starts_with("bald-unified-lto="));
        }
        // Mach-O LTO reads them here, and refuses what it cannot do.
        (state.macho.lld_lto).push((arg.to_owned(), options.clone()));
        state.elf_link.args.plugin_opts.extend(options);
        return Ok(true);
    }
    Ok(false)
}

/// Check settings that depend on the final value of a different option.
pub fn validate_elf(state: &ParseState<'_>) -> Result<()> {
    // LLVMgold sets both levels from its last O<n>, defaulting to O2.
    // In particular, HIP's clang spells out both levels on device links.
    if let Some(level) = state.elf_link.lto_cgo {
        let options = &state.elf_link.args.plugin_opts;
        let opt = options
            .iter()
            .rev()
            .find_map(|s| match s.as_bytes() {
                [b'O', n @ b'0'..=b'3'] => Some(n - b'0'),
                _ => None,
            })
            .unwrap_or(2);
        ensure!(
            level == opt,
            "--lto-CGO{level} with --lto-O{opt} is not implemented: LLVMgold uses one level for both"
        );
    }
    // ELF LLD also uses the thread spelling as the default ThinLTO job count.
    // That reader is decimal even though --threads itself is base zero.
    // An explicit --thinlto-jobs overrides it regardless of argument order.
    if !state.common.mode.lld() || state.pe.machine.is_some() || state.macho.ld64_syntax {
        return Ok(());
    }
    bald_lld_lto_options::check_native_prefix(&state.elf_link.args.plugin_opts)?;
    let Some(value) = state
        .common
        .threads
        .thinlto_error(|| state.macho.lld_lto.iter().any(|(arg, _)| arg.split('=').next() == Some("--thinlto-jobs")))
    else {
        return Ok(());
    };
    anyhow::bail!("--thinlto-jobs: invalid job count: {value}")
}

/// ld.lld aliases name linker-owned artifacts rather than LLVMgold side effects.
#[cold]
fn plugin_alias<'a>(arg: &str, argv: &mut impl Iterator<Item = &'a str>, state: &mut ParseState<'_>) -> Result<bool> {
    let option = if matches!(arg, "--plugin-opt" | "-plugin-opt") {
        bald_args_values::required_value(argv, arg)?
    } else if let Some(value) = arg.strip_prefix("--plugin-opt=").or_else(|| arg.strip_prefix("-plugin-opt=")) {
        value
    } else {
        return Ok(false);
    };
    if let Some(path) = option.strip_prefix("time-trace=") {
        state.common.time_trace.set_name(path);
    } else if option == "save-temps" {
        // ld.lld's --save-temps, whose temporaries are named after the inputs.
        state.diagnostics.args.save_temps = true;
        state.elf_link.push_plugin_option(bald_lto_control::Control::SaveTemps("all").to_string(), true);
    } else if let Some(value) = option.strip_prefix("thinlto-prefix-replace=") {
        // ld.lld's --thinlto-prefix-replace, whose third field is the
        // native object prefix, not part of the index prefix.
        let lld = format!("--thinlto-prefix-replace={value}");
        let options = bald_lld_lto_options::plugin_options(&lld, &mut || unreachable!("a joined value"))?;
        for option in options.into_iter().flatten() {
            state.elf_link.push_plugin_option(option, true);
        }
    } else if let Some(level) = option.strip_prefix('O') {
        // ld.lld's --lto-O<n>, read as lld reads it (`O02` is 2), which
        // the gold plugin's own parser would refuse.
        let level = bald_args_spelling::numbers::llvm_unsigned(level, 10).filter(|n| *n <= 3);
        ensure!(level.is_some(), "{arg}: LTO optimization level must be 0, 1, 2 or 3");
        state.elf_link.push_plugin_option(format!("O{}", level.unwrap()), true);
    } else if let Some(count) = option.strip_prefix("lto-partitions=") {
        // ld.lld's --lto-partitions, checked and capped as that is.
        let count = bald_lld_lto_options::lto_partitions(count)?;
        state.elf_link.push_plugin_option(format!("lto-partitions={count}"), true);
    } else {
        let option = match option {
            "emit-asm" => bald_lto_control::Control::EmitAsm.to_string(),
            "thinlto-emit-index-files" => bald_lto_control::Control::EmitIndexFiles.to_string(),
            other => other.to_owned(),
        };
        bald_lld_lto_options::check_plugin_values(&option)?;
        state.elf_link.push_plugin_option(option, true);
    }
    Ok(true)
}
