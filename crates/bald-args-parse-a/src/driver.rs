use super::{CommonState, Input, InputKind, InputState, MachoArgs, PathBuf, Result, bail, check_input_format};
use bald_args_state::{ParseAction, PrintRequest};
use bald_args_threads::{Grammar, Threads};
pub(super) struct State<'state, 'arg> {
    pub input: &'state mut InputState<'arg>,
    pub formats: &'state mut Vec<(usize, bool)>,
    pub common: &'state mut CommonState<'arg>,
    pub macho: &'state mut MachoArgs,
    pub elf_link: &'state mut bald_args_state::ElfLinkState,
    pub elf_dynamic: &'state mut bald_args_state::ElfDynamicState,
}
pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut bald_args_spelling::JoinedValues<'_, 'arg, I>,
    mut state: State<'_, 'arg>,
) -> Result<ParseAction> {
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    let macho = state.common.cross_driver_options || state.macho.ld64_syntax;
    match arg {
        // LLD parses this tuning option on all targets. Bald has no MIPS
        // backend, but the operand still takes precedence over joined -m.
        s if state.common.llvm_grammar
            && (matches!(s, "-mips-got-size" | "--mips-got-size")
                || s.starts_with("-mips-got-size=")
                || s.starts_with("--mips-got-size=")) =>
        {
            let value = match s.split_once('=') {
                Some((_, value)) => value,
                None => next(s)?,
            };
            if bald_args_spelling::numbers::llvm_signed::<10>(value).is_none() {
                bail!("{s}: number expected, but got '{value}'");
            }
        }
        "-o" | "--output" => {
            let output = next("-o")?;
            let path = if output.is_empty() && state.common.mode.lld() { "a.out" } else { output };
            state.common.args.output = state.input.native_argv.output(path).map_err(anyhow::Error::msg)?;
            state.common.args.output_explicit = !state.common.mode.lld() || !output.is_empty();
        }
        "-e" | "--entry" => {
            let symbol = next("-e")?;
            if symbol.is_empty() && state.macho.ld64_syntax {
                bail!("undefined entry symbol: empty -e");
            }
            state.common.args.entry.set_cli(symbol, state.common.mode.lld());
        }
        s if s.starts_with("--thumb-entry=") || s == "--thumb-entry" => {
            let symbol = match s.strip_prefix("--thumb-entry=") {
                Some(symbol) => symbol,
                None => next(s)?,
            };
            state.common.args.entry.set_explicit(symbol);
            state.common.args.thumb_entry = true;
        }
        "-R" | "--just-symbols" => separate_symbols_or_rpath(arg, next(arg)?.to_string(), &mut state),
        value if value.starts_with("--just-symbols=") => {
            just_symbols_or_rpath(value["--just-symbols=".len()..].to_string(), false, &mut state);
        }
        "-L" | "--library-path" => {
            let dir = next("-L")?;
            let dir = state.input.native_argv.output(dir).map_err(anyhow::Error::msg)?;
            state.input.lib_dirs.push(dir);
        }
        "-F" => {
            let value = next("-F")?;
            state.macho.framework_dirs.push(PathBuf::from(value));
            state.elf_dynamic.push_filter(value, state.common.mode.lld());
        }
        "-framework" | "-weak_framework" if macho => {
            let kind = InputKind::Framework(next(arg)?.to_string());
            state.input.inputs.push(Input { weak: arg == "-weak_framework", ..state.input.input::<false>(kind) });
        }
        "-b" | "--format" => set_input_format(&mut state, next(arg)?)?,
        s if s.starts_with("--format=") => set_input_format(&mut state, &s[9..])?,
        s if s.starts_with("-b") && s.len() > 2 => set_input_format(&mut state, &s[2..])?,
        "-l" if state.macho.ld64_syntax => state.input.push(InputKind::Lib(String::new())),
        "-l" | "--library" => state.input.push(InputKind::Lib(next("-l")?.to_string())),
        // BALD_CACHE as an option, which wins over the variable.
        "--cache" => {
            bald_env::set_cache_option(&mut state.common.args.cache, next(arg)?).map_err(anyhow::Error::msg)?
        }
        s if s.starts_with("--cache=") => {
            let value = &s["--cache=".len()..];
            bald_env::set_cache_option(&mut state.common.args.cache, value).map_err(anyhow::Error::msg)?;
        }
        "-s" if state.macho.ld64_syntax => {
            state.macho.warnings.push("Option `-s' is obsolete. Please modernize your usage.".into())
        }
        "-s" | "--strip-all" => {
            state.common.args.strip_all = true;
            bald_args_values::retain_mode::<false>(state.common, state.elf_link);
        }
        // GNU ld and lld keep one strip mode: a later -S undoes -s. ld64
        // ignores its obsolete -s anyway.
        "-S" | "--strip-debug" => {
            state.common.args.strip_debug = true;
            bald_args_values::retain_mode::<false>(state.common, state.elf_link);
            state.common.args.strip_all &= state.macho.ld64_syntax;
        }
        "--no-fork" | "-no-fork" => state.common.args.fork = false,
        "--fork" | "-fork" => state.common.args.fork = true,
        // mold's --perf prints its per-pass timers; bald's per-phase timers
        // are --stats.
        "--stats" | "--perf" | "-perf" => state.common.args.stats = true,
        // mold's --quick-exit skips teardown; bald's fast exit discards the
        // link arenas and leaves without exit handlers. --no-quick-exit
        // returns through `exit`, so atexit handlers (profilers, coverage,
        // leak checkers) run.
        "--quick-exit" | "-quick-exit" => state.common.args.quick_exit = true,
        "--no-quick-exit" | "-no-quick-exit" => state.common.args.quick_exit = false,
        // Thread control, spelled as mold and lld spell it. Build systems
        // do pass these through; an unknown-flag bail on `--threads=N`
        // fails the link outright.
        "--no-threads" => {
            state.common.threads = Threads::count(1);
        }
        "--threads" if state.common.llvm_grammar => set_threads(state.common, next(arg)?)?,
        "--threads" => {
            if let Some(value) = argv.next_if_map(bald_args_spelling::scan::thread_count_operand) {
                set_threads(state.common, value)?;
            } else {
                // A bare GNU-style --threads requests automatic sizing, including for
                // gold and GNU ld command lines using LLD ELF semantics.
                state.common.threads = Threads::default();
            }
        }
        s if s.starts_with("--threads=") => set_threads(state.common, &s["--threads=".len()..])?,
        "--version" if state.common.mode.lld() => {
            state.common.deferred_print.get_or_insert(PrintRequest::Version);
        }
        "--version" => return Ok(ParseAction::Print(PrintRequest::Version)),
        // GNU ld's -v and -V print the version and go on to link; only a
        // command line without inputs stops there.
        "-v" | "-V" => state.common.print_version = true,
        "--help" if state.common.mode.lld() => {
            state.common.deferred_print = Some(PrintRequest::Help);
        }
        "--help" => {
            return Ok(ParseAction::Print(PrintRequest::Help));
        }
        // Not positional: ld64 loads every archive in full, wherever the
        // flag appears.
        "-all_load" if macho => state.macho.all_load = true,
        // A library whose absence at runtime is tolerated.
        "-weak_library" if macho => {
            let kind = InputKind::File(next("-weak_library")?.into());
            state.input.inputs.push(Input { weak: true, ..state.input.input::<false>(kind) });
        }
        s if macho && s.starts_with("-weak-l") => {
            let kind = InputKind::Lib(s["-weak-l".len()..].to_string());
            state.input.inputs.push(Input { weak: true, ..state.input.input::<false>(kind) });
        }
        // Deprecated in ld64, which links these as -l, a path and
        // -framework would, warning.
        "-lazy_library" if macho => {
            state.macho.warnings.push(format!("{arg} is deprecated, changing to regular link"));
            state.input.push(InputKind::File(next(arg)?.into()));
        }
        "-lazy_framework" if macho => {
            state.macho.warnings.push(format!("{arg} is deprecated, changing to regular link"));
            state.input.push(InputKind::Framework(next(arg)?.to_string()));
        }
        s if macho && s.starts_with("-lazy-l") && s.len() > 7 => {
            state.macho.warnings.push("-lazy-l is deprecated, changing to regular link".into());
            state.input.push(InputKind::Lib(s[7..].to_string()));
        }
        // Libraries the output keeps whatever -dead_strip_dylibs finds, or
        // re-exports: each an input like -l, -framework or a path, whose
        // index says which.
        // -hidden-l is -l for an archive whose globals become private
        // externs. An -upward_* dylib gets LC_LOAD_UPWARD_DYLIB.
        s if macho
            && (s.starts_with("-needed")
                || s.starts_with("-reexport")
                || s.starts_with("-hidden-l")
                || s.starts_with("-upward")) =>
        {
            let (list, rest) = if let Some(rest) = s.strip_prefix("-needed") {
                (Some(&mut state.macho.needed_inputs), rest)
            } else if let Some(rest) = s.strip_prefix("-reexport") {
                (Some(&mut state.macho.reexport_inputs), rest)
            } else if let Some(rest) = s.strip_prefix("-upward") {
                (Some(&mut state.macho.upward_inputs), rest)
            } else {
                (Some(&mut state.macho.hidden_inputs), &s["-hidden".len()..])
            };
            let kind = match rest {
                "_library" => InputKind::File(next(s)?.into()),
                "_framework" => InputKind::Framework(next(s)?.to_string()),
                lib if lib.starts_with("-l") => InputKind::Lib(lib[2..].to_string()),
                _ => return Ok(ParseAction::Unrecognized),
            };
            if let Some(list) = list {
                list.push(state.input.inputs.len());
            }
            state.input.push(kind);
        }
        // An archive, like -hidden-l, named by its path.
        "-load_hidden" if macho => {
            let kind = InputKind::File(next(arg)?.into());
            state.macho.hidden_inputs.push(state.input.inputs.len());
            state.input.push(kind);
        }
        // ld64's -ObjC: pull every archive member that defines an
        // Objective-C class or category, even if nothing references it.
        // A category adds methods to a class that already exists, so
        // nothing ever refers to the member by symbol and normal archive
        // extraction leaves it out — the program then fails at runtime
        // with an unrecognised selector.
        "-ObjC" if macho => state.macho.objc_load = true,
        "-filelist" if macho => {
            let (spec, first) = (next("-filelist")?, state.input.inputs.len());
            bald_args_macho::for_filelist(spec, |path| {
                // List-selected inputs fold into the relink argument identity.
                let (bytes, kind) = match path {
                    bald_args_macho::FilelistPath::Text(path) => {
                        (bald_args_values::fnv1a(path.as_bytes()), InputKind::File(path.into()))
                    }
                    bald_args_macho::FilelistPath::Native(path) => {
                        (bald_args_values::fnv1a(path.as_os_str().as_encoded_bytes()), InputKind::NativeFile(path))
                    }
                };
                state.common.aux_hash = state.common.aux_hash.rotate_left(17) ^ bytes;
                state.input.push(kind);
            })
            .map_err(|error| anyhow::anyhow!("-filelist {spec}: {error}"))?;
            state.macho.filelist_given = true;
            state.macho.filelist_inputs.push(first..state.input.inputs.len());
        }
        "-force_load" if macho => {
            let value = next("-force_load")?;
            let kind = match state.input.native_argv.operand(value).map_err(anyhow::Error::msg)? {
                Some(path) => InputKind::NativeFile(path),
                None => InputKind::File(value.into()),
            };
            state.input.inputs.push(Input { whole_archive: true, ..state.input.input::<false>(kind) });
        }
        _ => return Ok(ParseAction::Unrecognized),
    }
    Ok(ParseAction::Handled)
}
fn set_input_format(state: &mut State<'_, '_>, name: &str) -> Result<()> {
    state.input.binary_format = input_format_checked(name, state.common.mode.lld())?;
    state.formats.push((state.input.inputs.len(), state.input.binary_format));
    Ok(())
}
fn input_format_checked(name: &str, lld: bool) -> Result<bool> {
    if lld && !matches!(name, "elf" | "default" | "binary") {
        bail!("unknown input format: {name}");
    }
    check_input_format(if lld && name == "elf" { "default" } else { name })
}
fn set_threads(common: &mut CommonState<'_>, value: &str) -> Result<()> {
    let grammar = if common.mode.lld() {
        Grammar::ElfLld
    } else if common.llvm_grammar {
        Grammar::Decimal
    } else {
        Grammar::BaseZero
    };
    common.threads = Threads::parse::<{ bald_pool_policy::MAX_THREADS }>(value, grammar).ok_or_else(|| {
        anyhow::anyhow!("--threads: expected a count in 1..={}, got {value}", bald_pool_policy::MAX_THREADS)
    })?;
    Ok(())
}
// Gold checks files for -R even though it otherwise follows LLD.
#[inline(always)]
pub(super) fn separate_symbols_or_rpath(arg: &str, value: String, state: &mut State<'_, '_>) {
    let root = state.common.args.chroot.as_deref();
    let rpath = state.common.mode.lld()
        && arg == "-R"
        && (!state.common.gold || !bald_args_script::r_is_just_symbols(root, &value, &mut state.common.aux_hash));
    just_symbols_or_rpath(value, rpath, state);
}

#[cold]
fn just_symbols_or_rpath(value: String, rpath: bool, state: &mut State<'_, '_>) {
    let root = state.common.args.chroot.as_deref();
    let lld = state.common.mode.lld();
    if rpath || !lld && !bald_args_script::r_is_just_symbols(root, &value, &mut state.common.aux_hash) {
        state.common.args.rpath.push(value);
    } else if !lld && bald_args_script::r_is_archive(root, &value, &mut state.common.aux_hash) {
        let mut input = state.input.input::<true>(InputKind::File(value.into()));
        input.binary = false;
        state.input.inputs.push(input);
    } else {
        state.elf_link.args.just_symbols.push(value);
        state.elf_link.args.just_symbol_positions.push(state.input.inputs.len());
    }
}
