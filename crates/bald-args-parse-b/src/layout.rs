use super::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, OptimizationState, Result,
    apply_section_start, parse_hash_style, parse_unresolved,
};
use bald_args_elf::ElfOnlyOption;
use bald_error::implementation::{literal, message};
pub(super) struct State<'state, 'arg> {
    pub input_position: usize,
    pub common: &'state mut CommonState<'arg>,
    pub diagnostics: &'state mut DiagnosticsState,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub elf_layout: &'state mut ElfLayoutState,
    pub elf_link: &'state mut ElfLinkState,
    pub optimization: &'state mut OptimizationState,
    /// ld.lld's MinGW driver, which reads `--error-limit` into an int.
    pub lld_mingw: bool,
}
pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arg: &str,
    argv: &mut I,
    state: State<'_, '_>,
) -> Result<bool> {
    let layout = &mut state.elf_layout.args;
    let linking = &mut state.elf_link.args;
    let optimization = &mut state.optimization.args;
    let position = if state.common.mode.lld() { 0 } else { state.input_position };
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    match arg {
        s if s.starts_with("--unique=") => {
            if state.common.mode.lld() {
                return Err(message(format!("unknown argument: {s}")));
            }
            layout.unique = Some(s["--unique=".len()..].to_string())
        }
        "--section-order" => {
            layout.control.section_order = bald_layout_control::parse_section_order(next(arg)?)?;
            layout.content.explicit_elf_option = Some(ElfOnlyOption::SectionOrder);
        }
        "--section-align" => {
            layout.control.section_align.push(bald_layout_control::parse_section_align(next(arg)?)?);
            layout.content.explicit_elf_option = Some(ElfOnlyOption::SectionAlign);
        }
        "--physical-image-base" => {
            layout.control.physical_image_base =
                Some(bald_layout_control::parse_number("--physical-image-base", next(arg)?)?);
            layout.content.explicit_elf_option = Some(ElfOnlyOption::PhysicalImageBase);
        }
        "--filler" => {
            layout.control.filler = Some(bald_layout_control::parse_filler(next(arg)?)?);
            layout.content.explicit_elf_option = Some(ElfOnlyOption::Filler);
        }
        "--unique" => optimization.unique_orphans = true,
        "--lto" => {
            return Err(literal(
                "--lto is not implemented: silently discarding an LTO code-generation policy can change the program",
            ));
        }
        "--plugin-opt" | "-plugin-opt" => {
            state.elf_link.push_plugin_option(next(arg)?.to_string(), state.common.mode.lld())
        }
        "--hash-size" => {
            let text = next(arg)?;
            if !state.common.mode.lld() && !bald_args_spelling::numbers::strtoul(text).0.is_some_and(|n| n != 0) {
                return Err(literal("--hash-size needs a numeric argument"));
            }
        }
        "--max-cache-size" => max_cache_size(next(arg)?)?,
        s if s.starts_with("--max-cache-size=") => max_cache_size(&s["--max-cache-size=".len()..])?,
        "--remap-inputs-file" => {
            let path = next(arg)?;
            bald_args_script_files::read_positioned_remap_file(
                &mut state.common.args.aux_files,
                state.common.args.chroot.as_deref(),
                path,
                &mut optimization.remap_inputs,
                &mut state.common.aux_hash,
                (position, state.common.mode.lld()),
            )?;
        }
        s if s.starts_with("--no-lto-") => {
            return Err(message(format!(
                "{s} is not implemented: silently discarding an LTO policy can change the program"
            )));
        }
        "--hash-style" => layout.hash_style = parse_hash_style(next(arg)?)?,
        "--section-start" => apply_section_start(state.elf_layout, next(arg)?, state.common.mode.lld())?,
        "--unresolved-symbols" => state.elf_link.z.unresolved.set_mode(parse_unresolved(next(arg)?)?),
        "--undefined-glob" => state.elf_dynamic.args.undefined_glob.push(next(arg)?.to_string()),
        s if s.starts_with("--undefined-glob=") => {
            state.elf_dynamic.args.undefined_glob.push(s["--undefined-glob=".len()..].to_string())
        }
        "--error-limit" => {
            bald_args_values::set_error_limit(next(arg)?, state.lld_mingw, state.diagnostics, diagnostics)?
        }
        s if s.starts_with("--error-limit=") => bald_args_values::set_error_limit(
            &s["--error-limit=".len()..],
            state.lld_mingw,
            state.diagnostics,
            diagnostics,
        )?,
        "--no-allow-multiple-definition" => state.elf_link.z.multiple_definitions.set_long_option::<false>(),
        "--no-nmagic" => bald_args_values::magic_mode::<false, false>(state.elf_layout, state.common.mode.lld()),
        "--dependent-libraries" => linking.dependent_libraries = true,
        "--no-dependent-libraries" => linking.dependent_libraries = false,
        "--gnu-unique" => linking.gnu_unique = true,
        "--no-warn-mismatch" => state.elf_link.z.flags.no_warn_mismatch = true,
        "--no-gnu-unique" => linking.gnu_unique = false,
        "--use-android-relr-tags" => optimization.android_relr_tags = true,
        "--no-use-android-relr-tags" => optimization.android_relr_tags = false,
        s if optimization.memtag.long_option(s, || next(s))? => {}
        "--execute-only" => optimization.execute_only = true,
        "--no-execute-only" => optimization.execute_only = false,
        "--save-temps" | "-plugin-save-temps" | "--plugin-save-temps" => {
            state.diagnostics.args.save_temps = true;
            linking.plugin_opts.push(bald_lto_control::Control::SaveTemps("all").to_string());
        }
        s if state.common.mode.lld() && s.starts_with("--save-temps=") => {
            let stage = &s["--save-temps=".len()..];
            bald_args_values::check_save_temps_stage(stage)?;
            state.diagnostics.args.save_temps = true;
            linking.plugin_opts.push(bald_lto_control::Control::SaveTemps(stage).to_string());
        }
        _ => return Ok(false),
    }
    Ok(true)
}
/// GNU ld only checks the size: strtoul must consume all of it.
fn max_cache_size(value: &str) -> Result<()> {
    if bald_args_spelling::numbers::gnu_unsigned(value).is_none() {
        return Err(message(format!("invalid cache memory size: {value}")));
    }
    Ok(())
}
