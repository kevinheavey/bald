use super::{
    CommonState, DebugCompress, ElfDynamicState, ElfLayoutState, ElfLinkState, InputKind, InputState, MachoArgs,
    PathBuf, Result, ScriptState, bail, load_dynamic_list, load_version_script, parse_hash_style,
    parse_section_address, push_defsym,
};
use bald_args_build_id::Request;
pub(super) struct State<'state, 'arg> {
    pub script_dirs: &'state dyn Fn() -> &'state [PathBuf],
    pub input: &'state mut InputState<'arg>,
    pub common: &'state mut CommonState<'arg>,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub elf_layout: &'state mut ElfLayoutState,
    pub elf_link: &'state mut ElfLinkState,
    pub macho: &'state mut MachoArgs,
    pub script: &'state mut ScriptState,
}

fn literal<'arg>(input: &mut InputState<'arg>, word: &'arg str, path: Option<PathBuf>) {
    let kind = match path {
        None => InputKind::File(word.into()),
        Some(path) => InputKind::NativeFile(path),
    };
    let file = input.input::<true>(kind);
    input.inputs.push(file);
}

// Both grammars consume the tail, including native transport slots.
// Only the native driver appends those words as literal file inputs.
fn separator<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    input: &mut InputState<'arg>,
    keep: bool,
) -> std::result::Result<bool, String> {
    if arg != "--" {
        return Ok(false);
    }
    loop {
        let Some(word) = argv.next() else { return Ok(true) };
        let path = input.native_argv.operand(word)?;
        if keep {
            literal(input, word, path);
        }
    }
}

pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arg: &str,
    argv: &mut I,
    mut state: State<'_, 'arg>,
) -> Result<bool> {
    if separator(arg, argv, state.input, state.common.cross_driver_options)
        .map_err(bald_error::implementation::message)?
    {
        return Ok(true);
    }
    let layout = &mut state.elf_layout.args;
    let dynamic = &mut state.elf_dynamic.args;
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    match arg {
        s if s.starts_with("--build-id=") => {
            state.elf_layout.build_id.apply(Request::Style(&s["--build-id=".len()..]), state.common.mode.lld());
        }
        s if s.starts_with("-plugin-opt=") => {
            state.elf_link.push_plugin_option(s["-plugin-opt=".len()..].to_string(), state.common.mode.lld());
        }
        s if s.starts_with("--hash-style=") || s.starts_with("-hash-style=") => {
            layout.hash_style = parse_hash_style(s.split_once('=').unwrap().1)?;
        }
        s if s.starts_with("--sysroot=") => state.elf_link.args.sysroot = Some(PathBuf::from(&s["--sysroot=".len()..])),
        s if s.starts_with("-dynamic-linker=") => {
            layout.dynamic_linker = s["-dynamic-linker=".len()..].to_string();
            layout.dynamic_linker_given = true;
        }
        s if state.common.gold_or_mold && s.starts_with("-output=") => {
            state.common.args.output = state.input.native_argv.output(&s[8..]).map_err(anyhow::Error::msg)?;
            state.common.args.output_explicit = true;
        }
        s if s.starts_with("-o") && s.len() > 2 => {
            state.common.args.output =
                state.input.native_argv.output(&s[2..]).map_err(bald_error::implementation::message)?;
            state.common.args.output_explicit = true;
        }
        s if s.starts_with("-e") && s.len() > 2 && !s.starts_with("--") => {
            state.common.args.entry.set_cli(&s[2..], state.common.mode.lld());
        }
        s if s.starts_with("--entry=") => {
            state.common.args.entry.set_cli(&s["--entry=".len()..], state.common.mode.lld());
        }
        s if s.starts_with("--version-script=") => load_version_script(
            &mut state.common.args.aux_files,
            (state.common.args.chroot.as_deref(), &state.input.lib_dirs),
            &s["--version-script=".len()..],
            (&mut state.elf_dynamic.version_text, state.common.mode.lld()),
            &mut state.common.aux_hash,
        )?,
        s if s.starts_with("--dynamic-list=") => {
            load_dynamic_list(
                &mut state.common.args.aux_files,
                (state.common.args.chroot.as_deref(), &state.input.lib_dirs),
                &s["--dynamic-list=".len()..],
                &mut dynamic.dynamic_list,
                &mut state.common.aux_hash,
                state.common.mode.lld(),
            )?;
            dynamic.dynamic_list_symbolic = true;
            state.elf_dynamic.dynamic_list_explicit = true;
        }
        s if s.starts_with("--export-dynamic-symbol-list=") => {
            load_dynamic_list(
                &mut state.common.args.aux_files,
                (state.common.args.chroot.as_deref(), &state.input.lib_dirs),
                &s["--export-dynamic-symbol-list=".len()..],
                &mut dynamic.dynamic_list,
                &mut state.common.aux_hash,
                state.common.mode.lld(),
            )?;
            state.elf_dynamic.dynamic_list_explicit = true;
        }
        s if s.starts_with("--export-dynamic-symbol=") => {
            dynamic
                .dynamic_list
                .get_or_insert_with(Default::default)
                .add_str_for(&s["--export-dynamic-symbol=".len()..], state.common.mode.lld())?;
            state.elf_dynamic.dynamic_list_explicit = true;
        }
        s if s.starts_with("--wrap=") => dynamic.wrap.push(s["--wrap=".len()..].to_string()),
        s if s.starts_with("--undefined=") => dynamic.undefined.push(s["--undefined=".len()..].into()),
        s if s.starts_with("--require-defined=") => {
            let name = s["--require-defined=".len()..].to_string();
            dynamic.require_defined.push(name.clone());
            dynamic.undefined.push(name.into());
        }
        s if s.starts_with("--exclude-libs=") => {
            dynamic.exclude_libs.extend(s["--exclude-libs=".len()..].split([',', ':']).map(str::to_string));
        }
        s if s.starts_with("-init=") => state.common.args.init = Some(s["-init=".len()..].to_string()),
        s if s.starts_with("-fini=") => state.elf_link.args.fini = Some(s["-fini=".len()..].to_string()),
        s if s.starts_with("--defsym=") => push_defsym(
            state.elf_dynamic,
            &s["--defsym=".len()..],
            state.common.mode.lld(),
            state.input.inputs.len(),
            state.input.group(),
            diagnostics,
        )?,
        s if s == "--compress-debug-sections" || s.starts_with("--compress-debug-sections=") => {
            let value = s.strip_prefix("--compress-debug-sections=").map_or_else(|| next(s), Ok)?;
            // GNU ld compares the mode ignoring case.
            let lowered = (!state.common.mode.lld()).then(|| value.to_ascii_lowercase());
            layout.compress_debug = match lowered.as_deref().unwrap_or(value) {
                "zlib" => DebugCompress::Zlib,
                // gold and GNU ld spell gABI zlib `zlib-gabi`, and the GNU-style
                // --help lists it; only the ld.lld name rejects it, as LLD does.
                "zlib-gabi" if !state.common.llvm_grammar => DebugCompress::Zlib,
                "zlib-gnu" if !state.common.mode.lld() => {
                    diagnostics.warn(format_args!("--compress-debug-sections=zlib-gnu: writing zlib-gabi sections"));
                    DebugCompress::Zlib
                }
                "zstd" => DebugCompress::Zstd,
                "none" => DebugCompress::None,
                _ => bail!("unsupported --compress-debug-sections mode: {value}"),
            };
        }
        s if s == "--sort-section" || s.starts_with("--sort-section=") => {
            let value = match s.strip_prefix("--sort-section=") {
                Some(value) => value,
                None => next(s)?,
            };
            layout.section_order = match value {
                "name" => bald_args_elf::SectionOrder::SortByName,
                "alignment" => bald_args_elf::SectionOrder::SortByAlignment,
                // ld.lld's getSortSection: empty is the default policy.
                "" if state.common.mode.lld() => {
                    if matches!(
                        layout.section_order,
                        bald_args_elf::SectionOrder::SortByName | bald_args_elf::SectionOrder::SortByAlignment
                    ) {
                        bald_args_elf::SectionOrder::Input
                    } else {
                        layout.section_order.clone()
                    }
                }
                other => bail!("--sort-section: expected name or alignment, got `{other}'"),
            };
        }
        s if s.starts_with("-rpath=") => state.common.args.rpath.push(s["-rpath=".len()..].to_string()),
        s if s.starts_with("--rpath=") => state.common.args.rpath.push(s["--rpath=".len()..].to_string()),
        s if s.starts_with("-rpath-link=") || s.starts_with("--rpath-link=") => {
            dynamic.rpath_link.push(s.split_once('=').unwrap().1.to_string());
        }
        s if s.starts_with("-soname=") => state.common.args.soname = Some(s["-soname=".len()..].to_string()),
        // Under the ld.lld name LLD's grammar holds, which refuses it; the
        // GNU-style names take it as --image-base (gold PR 13162).
        s if state.common.llvm_grammar && (s == "-Ttext-segment" || s.starts_with("-Ttext-segment=")) => {
            bail!("-Ttext-segment is not supported. Use --image-base if you intend to set the base address");
        }
        "-Ttext-segment" => {
            state.common.args.image_base = Some(
                parse_section_address(next("-Ttext-segment")?, state.common.mode.lld())
                    .map_err(|_| anyhow::anyhow!("invalid address for -Ttext-segment"))?,
            )
        }
        s if s.starts_with("-Ttext-segment=") => {
            state.common.args.image_base = Some(
                parse_section_address(&s["-Ttext-segment=".len()..], state.common.mode.lld())
                    .map_err(|_| anyhow::anyhow!("invalid address for -Ttext-segment"))?,
            )
        }
        // GNU ld's addresses for the read-only data segment and the x86-64
        // large-data segment. Matched before `-T<script>`, which would
        // otherwise read them as a script named `rodata-segment=...`.
        "-Trodata-segment" | "-Tldata-segment" if !state.common.mode.lld() || state.common.gold_or_mold => {
            let addr =
                parse_section_address(next(arg)?, false).map_err(|_| anyhow::anyhow!("invalid address for {arg}"))?;
            segment_address(state.elf_layout, arg, addr);
        }
        s if (!state.common.mode.lld() || state.common.gold_or_mold)
            && (s.starts_with("-Trodata-segment=") || s.starts_with("-Tldata-segment=")) =>
        {
            let (name, value) = s.split_once('=').unwrap();
            let addr =
                parse_section_address(value, false).map_err(|_| anyhow::anyhow!("invalid address for {name}"))?;
            segment_address(state.elf_layout, name, addr);
        }
        // -T <script> / --script <script>: a linker script. Everything
        // it says that bald can honor is applied; anything it cannot is
        // an error naming the construct, never a silent partial apply.
        // -dT/--default-script is read only after every option.
        "-T" | "--script" | "-dT" | "--dT" | "--default-script" => {
            apply_script(&mut state, next(arg)?, matches!(arg, "-dT" | "--dT" | "--default-script"))?
        }
        s if s.starts_with("-dT=") || s.starts_with("--dT=") => {
            apply_script(&mut state, s.split_once('=').unwrap().1, true)?;
        }
        s if s.starts_with("--script=")
            || s.starts_with("--default-script=")
            || (s.starts_with("-T") && s.len() > 2) =>
        {
            // `-T` joins its value without `=`: `-Tdir/a=b.ld` names the
            // script `dir/a=b.ld`, as getopt reads it.
            let path = (s.strip_prefix("--script="))
                .or_else(|| s.strip_prefix("--default-script="))
                .unwrap_or(&s["-T".len()..]);
            apply_script(&mut state, path, s.starts_with("--default-script="))?;
        }
        s if s.starts_with("--soname=") => state.common.args.soname = Some(s["--soname=".len()..].to_string()),
        s if s.starts_with("-h") && s.len() > 2 => state.common.args.soname = Some(s[2..].to_string()),
        s if s.starts_with("-F") => {
            state.macho.framework_dirs.push(PathBuf::from(&s[2..]));
            state.elf_dynamic.push_filter(&s[2..], state.common.mode.lld());
        }
        s if s.starts_with("-L") => state.input.lib_dirs.push(PathBuf::from(&s[2..])),
        s if s.starts_with("-l") => state.input.push(InputKind::Lib(s[2..].to_string())),
        s if s.starts_with("-f") && s.len() > 2 && (!state.common.mode.lld() || state.common.gold_or_mold) => {
            dynamic.auxiliary.push(s[2..].to_string())
        }
        s if s.starts_with("-u") && s.len() > 2 => dynamic.undefined.push(s[2..].into()),
        s if s.starts_with("-R") && s.len() > 2 => {
            let root = state.common.args.chroot.as_deref();
            if (!state.common.mode.lld() || state.common.gold)
                && bald_args_script::r_is_just_symbols(root, &s[2..], &mut state.common.aux_hash)
            {
                state.elf_link.args.just_symbols.push(s[2..].to_string());
                state.elf_link.args.just_symbol_positions.push(state.input.inputs.len());
            } else {
                state.common.args.rpath.push(s[2..].to_string());
            }
        }
        "-aarchive" => state.input.link_static = true,
        "-ashared" | "-adefault" => state.input.link_static = false,
        s if s.starts_with('-') => return Err(bald_args_common::UnknownFlag(s.to_owned()).into()),
        _ => {
            let input = state.input.input::<true>(InputKind::File(arg.to_owned().into()));
            state.input.inputs.push(input);
        }
    }
    Ok(true)
}
/// `default`: `-dT`, which ld reads only after the whole command line.
fn apply_script(state: &mut State<'_, '_>, path: &str, default: bool) -> Result<()> {
    // A command script (and its INCLUDEs) sees later LLD directories. Keep
    // them local to the read: the normal parser still records every -L once.
    let dirs = if default { &[] } else { (state.script_dirs)() };
    let prefix = dirs.len();
    if prefix != 0 {
        state.input.lib_dirs.splice(..0, dirs.iter().cloned());
    }
    let result = bald_args_script_command::apply(
        bald_args_script_command::State {
            input: state.input,
            common: state.common,
            elf_dynamic: state.elf_dynamic,
            elf_link: state.elf_link,
            script: state.script,
        },
        path,
        default,
    );
    if prefix != 0 {
        state.input.lib_dirs.drain(..prefix);
    }
    result
}
fn segment_address(layout: &mut ElfLayoutState, option: &str, addr: u64) {
    if option == "-Trodata-segment" {
        layout.args.control.rodata_segment = Some(addr);
    } else {
        layout.args.control.ldata_segment = Some(addr);
    }
}
