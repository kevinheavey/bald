use super::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputScope, MachoArgs,
    OptimizationState, PathBuf, PeArgs, Result, parse_package_metadata, push_defsym, read_symbol_list,
};
use anyhow::bail;
use bald_args_brackets::Bracket;
use bald_args_common::GcReport;
use bald_args_state::{ParseAction, PrintRequest};
use bald_error::implementation::{literal, message as msg};
pub(super) struct State<'state, 'arg> {
    pub input: InputScope<'state, 'arg>,
    pub input_position: usize,
    pub input_group: u32,
    pub common: &'state mut CommonState<'arg>,
    pub diagnostics: &'state mut DiagnosticsState,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub elf_layout: &'state mut ElfLayoutState,
    pub elf_link: &'state mut ElfLinkState,
    pub macho: &'state mut MachoArgs,
    pub optimization: &'state mut OptimizationState,
    pub pe: &'state mut PeArgs,
}
pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arg: &str,
    argv: &mut I,
    mut state: State<'_, 'arg>,
) -> Result<ParseAction> {
    let layout = &mut state.elf_layout.args;
    let dynamic = &mut state.elf_dynamic.args;
    let linking = &mut state.elf_link.args;
    let optimization = &mut state.optimization.args;
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    match arg {
        "--version-exports-section" => dynamic.version_exports_section = Some(next(arg)?.to_owned()),
        s if s.starts_with("--version-exports-section=") => {
            dynamic.version_exports_section = Some(s["--version-exports-section=".len()..].to_owned());
        }

        "-Bgroup" => {
            state.elf_link.z.flags.dt_flags_1 |= bald_elf_types::DF_1_GROUP;
            state.elf_link.z.unresolved.set_mode(bald_args_elf::Unresolved::ReportAll);
        }
        "-O" => {
            state.macho.optimize = opt_level(next("-O")?, state.common.mode.lld() || state.common.llvm_grammar)?;
            optimization.merge_sections = state.macho.optimize != 0;
        }
        s if s.starts_with("-O") && s.len() > 2 => {
            state.macho.optimize = opt_level(&s[2..], state.common.mode.lld() || state.common.llvm_grammar)?;
            optimization.merge_sections = state.macho.optimize != 0;
        }
        "--no-accept-unknown-input-arch" | "--accept-unknown-input-arch" => {}
        "--enable-non-contiguous-regions-warnings" => {
            return Err(literal(
                "--enable-non-contiguous-regions-warnings is not implemented: Bald does not implement non-contiguous MEMORY-region placement",
            ));
        }
        "--disable-multiple-abs-defs" => {}
        "--warn-section-align" => diagnostics
            .warn(format_args!("--warn-section-align is ignored: bald does not report sections moved for alignment")),
        "--traditional-format" => diagnostics.warn(format_args!(
            "--traditional-format is ignored: bald writes its usual .eh_frame_hdr and merged tables"
        )),
        "--warn-multiple-gp" | "--warn-alternate-em" => {}
        "--target-help" => return Ok(ParseAction::Print(PrintRequest::TargetHelp)),
        "--verbose" => linking.verbose = true,
        // GNU ld's lexsup.c alias of --verbose, in every emulation.
        "--dll-verbose" if !state.common.mode.lld() => linking.verbose = true,
        s if s.starts_with("--verbose=") => {
            // lexsup.c: strtoul of the level, refusing anything left over.
            let level = &s["--verbose=".len()..];
            if !state.common.mode.lld() && bald_args_spelling::numbers::gnu_unsigned(level).is_none() {
                bail!("invalid number `{level}'");
            }
            linking.verbose = true;
        }
        "--gc-keep-exported" => linking.gc_keep_exported = true,
        "--no-warn-search-mismatch" => state.diagnostics.args.no_warn_search_mismatch = true,
        "--ignore-unresolved-symbol" => linking.ignore_unresolved.push(next(arg)?.to_string()),
        s if s.starts_with("--ignore-unresolved-symbol=") => {
            linking.ignore_unresolved.push(s["--ignore-unresolved-symbol=".len()..].to_string())
        }
        "--default-symver" => state.elf_link.default_symver = true,
        "-d" if state.common.mode.lld() && !state.common.gold_or_mold => state.macho.define_commons = true,
        "-d" | "-dc" | "-dp" | "--dc" | "--dp" | "--define-common" => {
            if state.common.mode.lld() && !state.common.gold_or_mold {
                return Err(msg(format!("unknown argument: {arg}")));
            }
            linking.force_common = true
        }
        "--no-define-common" => {
            if state.common.mode.lld() && !state.common.gold_or_mold {
                return Err(msg(format!("unknown argument: {arg}")));
            }
            linking.no_define_common = true;
        }
        "-I" => {
            layout.dynamic_linker = next("-I")?.to_string();
            layout.dynamic_linker_given = true;
        }
        s if s.starts_with("-I") && s.len() > 2 => {
            layout.dynamic_linker = s[2..].to_string();
            layout.dynamic_linker_given = true;
        }
        "--print-output-format" => state.common.information.print_output_format = true,
        "--print-sysroot" => {
            return Ok(ParseAction::Print(PrintRequest::Sysroot(linking.sysroot.clone().unwrap_or_default())));
        }
        "--print-gc-sections" => linking.gc_report = GcReport::DefaultStream,
        s if s.starts_with("--print-gc-sections=") && state.common.mode.lld() => {
            let file = &s["--print-gc-sections=".len()..];
            linking.gc_report = GcReport::from_operand(file);
        }
        "--no-print-gc-sections" => linking.gc_report = GcReport::Disabled,
        "--start-stop" => state.elf_link.z.flags.symbols.start_stop_all = true,
        s if s == "--retain-symbols-file" || s.starts_with("--retain-symbols-file=") => {
            let path = if s == "--retain-symbols-file" { next(arg)? } else { &s["--retain-symbols-file=".len()..] };
            linking.retain_symbols = Some(read_symbol_list(
                &mut state.common.args.aux_files,
                state.common.args.chroot.as_deref(),
                path,
                &mut state.common.aux_hash,
                !state.common.mode.lld(),
            )?);
            bald_args_values::retain_mode::<true>(state.common, state.elf_link);
        }
        s if s.starts_with("--package-metadata=") => {
            let json = &s["--package-metadata=".len()..];
            layout.package_metadata = parse_package_metadata(json, state.common.mode.lld(), diagnostics)?;
        }
        "--package-metadata" if !state.common.mode.lld() => layout.package_metadata = None,
        "--ld-generated-unwind-info" | "--no-ld-generated-unwind-info" => {
            layout.no_ld_generated_unwind_info = arg == "--no-ld-generated-unwind-info";
        }
        "--eh-frame-hdr" | "--no-eh-frame-hdr" => {
            layout.eh_frame_hdr = arg == "--eh-frame-hdr";
            state.elf_layout.eh_frame_hdr_explicit = true;
        }
        "-nostdlib" => {
            state.pe.no_default_libraries = true;
            state.common.information.no_standard_libraries = true;
        }
        "--start-group" | "-(" | "--end-group" | "-)" => {
            use Bracket::{EndGroup, StartGroup};
            let bracket = if matches!(arg, "--start-group" | "-(") { StartGroup } else { EndGroup };
            state.input.bracket(bracket).map_err(|error| msg(format!("{arg}: {error}")))?;
        }
        // GNU ld and lld keep one discard mode, so either undoes an earlier -x; ld64's -X does nothing.
        "-X" | "--discard-locals" | "-discard-locals" => {
            state.common.args.temporaries = bald_args_common::Temporaries::None;
            state.common.args.discard_locals &= state.macho.ld64_syntax;
        }
        "--discard-none" => {
            state.common.args.temporaries = bald_args_common::Temporaries::All;
            state.common.args.discard_locals = false;
        }
        // -x keeps static globals, discards ordinary locals; every backend reads it once the format is known.
        "-x" | "--discard-all" | "-discard-all" => state.common.args.discard_locals = true,
        "-m" => emulation(&mut state, next("-m")?),
        s if s.starts_with("-m") && s.len() > 2 => {
            if state.common.llvm_grammar || !bald_driver_options::scan::gnu_cpu_hint(s) {
                emulation(&mut state, &s[2..]);
            }
        }
        "-z" => z_option(diagnostics, next("-z")?, &mut state)?,
        s if s.starts_with("-z") && s.len() > 2 => z_option(diagnostics, &s[2..], &mut state)?,
        "--pack-dyn-relocs" => pack_dyn_relocs(&mut state, next(arg)?)?,
        s if s.starts_with("--pack-dyn-relocs=") => pack_dyn_relocs(&mut state, &s["--pack-dyn-relocs=".len()..])?,
        "-u" | "--undefined" => dynamic.undefined.push(next(arg)?.into()),
        "--require-defined" => {
            let name = next(arg)?.to_string();
            dynamic.require_defined.push(name.clone());
            dynamic.undefined.push(name.into());
        }
        "--exclude-libs" => {
            let v = next(arg)?;
            dynamic.exclude_libs.extend(v.split([',', ':']).map(str::to_string));
        }
        "-init" | "--init" => state.common.args.init = Some(next(arg)?.to_string()),
        "-fini" | "--fini" => linking.fini = Some(next(arg)?.to_string()),
        "--incremental" => state.elf_link.set_incremental(true),
        "--no-incremental" => state.elf_link.set_incremental(false),
        "-Map" | "--Map" => state.common.select_map_file(state.diagnostics, next(arg)?),
        s if s.starts_with("-Map=") => state.common.select_map_file(state.diagnostics, &s["-Map=".len()..]),
        "-M" | "--print-map" => {
            state.common.args.map_file = None;
            state.diagnostics.args.print_map = true;
        }
        // ld64 and GNU ld spell "name each input as it is read" -t; GNU ld adds extracted members under -t -t.
        "-t" | "--trace" => state.common.args.trace = state.common.args.trace.saturating_add(1),
        "-why_load" | "-whyload" => state.macho.why_load = true,
        "--allow-multiple-definition" => state.elf_link.z.multiple_definitions.set_long_option::<true>(),
        "--defsym" => push_defsym(
            state.elf_dynamic,
            next(arg)?,
            state.common.mode.lld(),
            state.input_position,
            state.input_group,
            diagnostics,
        )?,
        "-plugin" => {
            let (path, lld) = (next("-plugin")?, state.common.mode.lld());
            // ld.lld mode runs its own LTO; only a compiler's plugin (drivers pass one always) drops silently.
            if lld && !bald_lto_abi::plugin::compiler_plugin(path) {
                diagnostics.warn(format_args!(
                    "{}",
                    bald_lto_abi::plugin::undriven_plugin_warning(path, bald_lto_abi::plugin::Undriven::LdLld)
                ));
            } else if lld {
                state.elf_link.args.lld_driver_plugin = Some(path.to_string());
            }
            state.elf_link.set_plugin(path.to_string(), lld);
        }
        "--sysroot" => linking.sysroot = Some(PathBuf::from(next(arg)?)),
        "-dynamic-linker" | "--dynamic-linker" => {
            layout.dynamic_linker = next(arg)?.to_string();
            layout.dynamic_linker_given = true;
        }
        "--relax" => optimization.relax = true,
        "--no-relax" => optimization.relax = false,
        "--relax-gp" => optimization.relax_gp = true,
        "--no-relax-gp" => optimization.relax_gp = false,
        "--as-needed" => state.input.set_as_needed::<true>(),
        "--no-as-needed" => state.input.set_as_needed::<false>(),
        "--whole-archive" => state.input.set_whole_archive::<true>(),
        "--no-whole-archive" => state.input.set_whole_archive::<false>(),
        "--push-state" => state.input.push_state(),
        "--pop-state" => {
            if !state.input.pop_state() {
                return Err(literal("--pop-state has no matching --push-state"));
            }
        }
        s if s == "--fix-cortex-a53-843419" || s.starts_with("--fix-cortex-a53-843419=") => {
            optimization.fix_cortex_a53_843419 = true;
            optimization.fix_cortex_a53_843419_adr = match s.split_once('=') {
                None | Some((_, "full" | "adr")) => true,
                Some((_, "adrp")) => false,
                Some((_, other)) => {
                    bail!("--fix-cortex-a53-843419: expected full, adr or adrp, got `{other}'")
                }
            };
        }
        "--target1-rel" => optimization.arm.target1_rel = true,
        "--target1-abs" => optimization.arm.target1_rel = false,
        s if s == "--target2" || s.starts_with("--target2=") => {
            let value = match s.strip_prefix("--target2=") {
                Some(value) => value,
                None => next(s)?,
            };
            optimization.arm.target2 = Some(match value {
                "rel" => bald_args_elf::ArmTarget2::Rel,
                "abs" => bald_args_elf::ArmTarget2::Abs,
                "got-rel" => bald_args_elf::ArmTarget2::GotRel,
                other => bail!("--target2: expected rel, abs or got-rel, got `{other}'"),
            })
        }
        "--fix-v4bx" => optimization.arm.fix_v4bx = bald_args_elf::FixV4bx::Rewrite,
        "--fix-v4bx-interworking" => optimization.arm.fix_v4bx = bald_args_elf::FixV4bx::Interworking,
        "--long-plt" => optimization.arm.long_plt = true,
        "--pic-veneer" => optimization.arm.pic_veneer = true,
        "--no-long-plt" => optimization.arm.long_plt = false,
        "--fix-arm1176" => optimization.arm.fix_arm1176 = true,
        "--fix-cortex-a8" => optimization.arm.fix_cortex_a8 = Some(true),
        "--cmse-implib" => linking.cmse_implib = true,
        "--in-implib" => linking.in_implib = Some(next(arg)?.into()),
        s if s.starts_with("--in-implib=") => linking.in_implib = Some(s[12..].into()),
        s if s.starts_with("--vfp11-denorm-fix=") => {
            use bald_aarch64_errata_types::Vfp11Fix;
            optimization.arm.vfp11 = match &s[19..] {
                "none" => Vfp11Fix::None,
                "scalar" => Vfp11Fix::Scalar,
                "vector" => Vfp11Fix::Vector,
                other => return Err(msg(format!("unrecognized VFP11 fix type '{other}'"))),
            };
        }
        s if s == "--fix-stm32l4xx-629360" || s.starts_with("--fix-stm32l4xx-629360=") => {
            use bald_aarch64_errata_types::Stm32l4xxFix;
            optimization.arm.stm32l4xx = match s.strip_prefix("--fix-stm32l4xx-629360=") {
                Some("none") => Stm32l4xxFix::None,
                None | Some("default") => Stm32l4xxFix::Default,
                Some("all") => Stm32l4xxFix::All,
                Some(other) => bail!("unrecognized STM32L4XX fix type '{other}'"),
            };
        }
        "--no-fix-cortex-a8" => optimization.arm.fix_cortex_a8 = Some(false),
        "--no-fix-arm1176" => optimization.arm.fix_arm1176 = false,
        "--merge-exidx-entries" => optimization.arm.merge_exidx = true,
        "--no-merge-exidx-entries" => optimization.arm.merge_exidx = false,
        "--use-blx" => {}
        "--no-fix-cortex-a53-843419" => optimization.fix_cortex_a53_843419 = false,
        "--fix-cortex-a53-835769" => optimization.fix_cortex_a53_835769 = true,
        "--no-fix-cortex-a53-835769" => optimization.fix_cortex_a53_835769 = false,
        "-EL" => optimization.big_endian = Some(false),
        "-EB" => optimization.big_endian = Some(true),
        "--be8" => optimization.arm_be8 = Some(true),
        "--be32" => optimization.arm_be8 = Some(false),
        _ => return Ok(ParseAction::Unrecognized),
    }
    Ok(ParseAction::Handled)
}
fn pack_dyn_relocs(state: &mut State<'_, '_>, mode: &str) -> Result<()> {
    state
        .elf_link
        .z
        .packing_format
        .set(mode, state.common.mode.lld())
        .map_err(|other| msg(format!("unsupported --pack-dyn-relocs mode: {other}")))
}
/// A `-O` level: lld accepts 0 through 3 (larger values act as 3).
fn opt_level(level: &str, lld: bool) -> Result<u8> {
    let number = if lld {
        bald_args_spelling::numbers::llvm_signed::<10>(level).map(|n| n as u64)
    } else {
        Some(bald_args_spelling::numbers::strtoul(level).0.unwrap_or(0))
    };
    number.map(|level| level.min(3) as u8).ok_or_else(|| msg(format!("-O: expected a number, got {level:?}")))
}
fn emulation(state: &mut State<'_, '_>, emulation: &str) {
    // GNU ld's ldemul_choose_mode drops a leading "gld".
    let emulation =
        if state.common.mode.lld() { emulation } else { emulation.strip_prefix("gld").unwrap_or(emulation) };
    let selected = match bald_args_values::emulation(emulation) {
        Ok(selected) => {
            let target = selected.target;
            if state.common.mode.lld() && target.is_some() == state.pe.lld_mingw {
                state.optimization.emulation_error = Some(format!("unknown emulation: {emulation}"));
                return;
            }
            if !state.common.mode.lld() && target.is_some() {
                state.pe.machine = None;
            }
            state.optimization.args.emulation = target;
            state.optimization.args.osabi = selected.osabi;
            state.optimization.emulation_error = None;
            selected
        }
        Err(error) => {
            state.optimization.emulation_error = Some(error.to_string());
            return;
        }
    };
    state.common.generic_ppc = emulation == "elf32ppc";
    state.optimization.args.arm.bare_metal = selected.bare_metal;
    if let Some(machine) = selected.pe_machine {
        state.pe.machine = Some(machine);
    }
}
fn z_option(diagnostics: &bald_args_diagnostics::Diagnostics, value: &str, state: &mut State<'_, '_>) -> Result<()> {
    let (link, lld) = (&mut *state.elf_link, state.common.mode.lld());
    if lld {
        match value {
            "lrodata-after-bss" | "nolrodata-after-bss" => {
                state.elf_layout.args.control.lrodata_after_bss = value == "lrodata-after-bss";
                return Ok(());
            }
            "nopac-plt" => {
                link.z.flags.cet.pac_plt = false;
                link.args.target_options.retain(|&option| option != bald_args_targets::TargetOption::PacPlt);
                return Ok(());
            }
            _ => {}
        }
    }
    // Keywords gold 1.16 or mold 2.30 act on that ld.lld ignores.
    let gold_or_mold_z = match value {
        "nodump" | "loadfltr" | "execstack-if-needed" | "textoff" => true,
        "unique" | "nounique" => state.common.gold,
        "ibt" | "rewrite-endbr" => !state.common.gold,
        _ => false,
    };
    if state.common.gold_or_mold && gold_or_mold_z {
        return bald_args_values::handle_z(diagnostics, value, &mut link.z, false);
    }
    if lld && state.optimization.args.memtag.z_keyword(value)? {
        return Ok(());
    }
    if (lld && bald_args_values::lld_ignores_z(value)) || (!lld && matches!(value, "nognustack" | "force-ibt")) {
        if lld {
            diagnostics.warn(format_args!("unknown -z value: {value}"));
        } else {
            link.ignored_z.push(value.to_owned());
        }
        return Ok(());
    }
    use bald_args_targets::{Family, TargetOption as Target};
    if let Some(name) = bald_args_targets::option(value)
        && (!lld || name == Target::CetReport || !matches!(name.family(), Family::X86 | Family::X86_64))
        && (lld
            || !matches!(
                name,
                Target::PauthReport
                    | Target::Zicfilp
                    | Target::Zicfiss
                    | Target::ZicfissReport
                    | Target::ZicfilpUnlabeledReport
                    | Target::ZicfilpFuncSigReport
            ))
    {
        link.args.target_options.retain(|&item| item != name);
        if !lld
            || !matches!(value, "gcs=implicit" | "zicfilp=implicit" | "zicfiss=implicit") && !value.ends_with("=none")
        {
            link.args.target_options.push(name);
        }
    }
    // GNU ld 2.44 has no zicfilp keyword; handle_z warns it is ignored.
    if lld && value.starts_with("zicfilp=") {
        link.z.flags.cet.zicfilp_never = value == "zicfilp=never";
        if !matches!(value, "zicfilp=never" | "zicfilp=implicit" | "zicfilp=unlabeled" | "zicfilp=func-sig") {
            return Err(msg(format!("unknown -z {value} value")));
        }
        return Ok(());
    }
    if lld {
        match value {
            // lld takes MIPS PLT hazard barriers anywhere and lays out alike with section prefixes.
            "hazardplt" | "keep-data-section-prefix" | "nokeep-data-section-prefix" => return Ok(()),
            // OpenBSD's section-less markers, which lld writes for any target.
            "nobtcfi" | "wxneeded" => {
                *if value == "nobtcfi" { &mut link.z.flags.nobtcfi } else { &mut link.z.flags.wxneeded } = true;
                return Ok(());
            }
            // lld changes the output for this; bald has no such output.
            "ifunc-noplt" => return Err(msg(format!("-z {value} is not implemented"))),
            // lld matches report and policy keywords by the whole name before `=`.
            "cet-report" | "zicfilp" | "zicfiss" => return Err(msg(format!("unknown -z {value}= value: "))),
            _ if bald_args_targets::option(value).is_none()
                && ["bti-report", "gcs-report", "zicfi"].iter().any(|prefix| value.starts_with(prefix)) =>
            {
                diagnostics.warn(format_args!("unknown -z value: {value}"));
                return Ok(());
            }
            _ => {}
        }
    }
    bald_args_values::handle_z_with_warning(value, &mut link.z, lld, |value| {
        if lld {
            diagnostics.warn(format_args!("unknown -z value: {value}"));
        } else {
            link.ignored_z.push(value.to_owned());
        }
    })?;
    // GNU ld's one text-relocation policy: `-z text`/`-z notext` replace an earlier `--warn-textrel`.
    if !lld && !state.common.gold_or_mold && matches!(value, "text" | "notext" | "textoff") {
        state.diagnostics.args.warn_textrel = None;
    }
    Ok(())
}
