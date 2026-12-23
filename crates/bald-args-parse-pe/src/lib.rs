//! GNU ld and lld PE options shared by the GNU-style drivers.
use anyhow::{Result, bail};
use bald_args_pe::PeArgs;
use bald_args_pe::explicit::{HEAP_RESERVE, STACK_RESERVE};
use bald_args_pe_values::mingw::{VersionComponent, alignment, size_pair};
use bald_args_state::pe_sizes::{SizeErrors, SizeField};
use std::path::PathBuf;
pub fn handle<'arg, I: Iterator<Item = &'arg str>>(
    (arg, spelling): (&str, &str),
    argv: &mut I,
    lld: bool,
    gnu_pe_i386: Option<bool>,
    pe: &mut PeArgs,
    size_errors: &mut SizeErrors,
) -> Result<bool> {
    let handled = handle_option(arg, argv, lld, pe, size_errors)?;
    if handled
        && !lld
        && let Err(option) = pe.gnu_emulation_options.check_or_record(arg, spelling, gnu_pe_i386)
    {
        bail!("unrecognized option: {option}");
    }
    // GNU ld's ELF emulations also take lexsup.c's generic --force-exe-suffix.
    if handled
        && pe.gnu_pe_option.is_none()
        && !arg.starts_with("--lto-")
        && !arg.starts_with("--out-implib")
        && arg != "--force-exe-suffix"
    {
        pe.gnu_pe_option = Some(arg.split('=').next().unwrap_or(arg).to_owned());
    }
    Ok(handled)
}
fn handle_option<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    lld: bool,
    pe: &mut PeArgs,
    size_errors: &mut SizeErrors,
) -> Result<bool> {
    if lld {
        match arg {
            "--enable-auto-image-base" | "--disable-auto-image-base" => return Ok(true),
            _ if arg.starts_with("--enable-auto-image-base=") => bail!("unknown argument: {arg}"),
            "--high-entropy-va" => {
                pe.header.high_entropy_va = true;
                return Ok(true);
            }
            // LLVM MinGW forwards /DYNAMICBASE:NO only for a final disable.
            // A final enable leaves the COFF default, which follows /FIXED.
            "--dynamicbase" => {
                pe.dynamic_base = None;
                return Ok(true);
            }
            "--disable-dynamicbase" | "--no-dynamicbase" => {
                pe.dynamic_base = Some(false);
                return Ok(true);
            }
            "--disable-reloc-section" | "--enable-reloc-section" => {
                pe.fixed = arg == "--disable-reloc-section";
                return Ok(true);
            }
            _ => {}
        }
    }
    if bald_args_pe_gnu::header_switch(arg, pe) {
        return Ok(true);
    }
    let (option, joined) = arg.split_once('=').map_or((arg, None), |(name, value)| (name, Some(value)));
    let mut operand = || joined.map_or_else(|| bald_args_values::required_value(argv, option), Ok);
    if let Some(component) = VersionComponent::parse(option) {
        pe.header.gnu_explicit |= component.explicit();
        component.apply(pe, operand()?, lld)?;
        return Ok(true);
    }
    match option {
        "--stack" | "--heap" => {
            let stack = option == "--stack";
            pe.header.gnu_explicit |= if stack { STACK_RESERVE } else { HEAP_RESERVE };
            let value = operand()?;
            let parsed = size_pair(value, option, lld);
            if lld {
                let field = if stack { SizeField::Stack } else { SizeField::Heap };
                size_errors.set_llvm(pe, field, parsed);
            } else {
                let (reserve, commit) = parsed?;
                let fields = if stack {
                    (&mut pe.header.stack_reserve, &mut pe.header.stack_commit)
                } else {
                    (&mut pe.header.heap_reserve, &mut pe.header.heap_commit)
                };
                *fields.0 = reserve;
                if let Some(value) = commit {
                    *fields.1 = value;
                }
            }
        }
        "--file-alignment" => pe.header.file_alignment = alignment(operand()?, option, lld)?,
        "--section-alignment" => {
            pe.note_section_alignment();
            pe.header.section_alignment = alignment(operand()?, option, lld)?;
        }
        // An empty name: the output's, with `.pdb` (resolved at the end).
        "--pdb" => pe.pdb = Some(PathBuf::from(operand()?)),
        "--base-file" => pe.base_file = Some(PathBuf::from(operand()?)),
        "--out-implib" => pe.out_implib = Some(operand()?).filter(|name| !lld || !name.is_empty()).map(Into::into),
        "--output-def" => {
            if joined == Some("") {
                bail!("--output-def: missing output path");
            }
            pe.output_def = Some(PathBuf::from(operand()?));
        }
        "--exclude-symbols" | "--exclude-modules-for-implib" => {
            let fields = exclusion_names(operand()?, pe);
            let names = if option == "--exclude-symbols" { &mut pe.excluded_symbols } else { &mut pe.excluded_modules };
            names.extend(fields.map(str::to_owned));
        }
        "--export" => {
            let value = operand()?;
            if value.is_empty() || value.starts_with('\0') {
                bail!("--export: missing export specification");
            }
            pe.exports.push(value.to_string());
        }
        "--dll-search-prefix" => pe.dll_search_prefix = Some(operand()?.to_owned()),
        // GNU documents --base_file but rejects it; so does bald.
        "--base_file" => bail!("{arg} is not an option: GNU ld documents it, but takes --base-file"),
        // All remaining switches require an exact spelling.
        _ if joined.is_some() => return Ok(false),
        "--appcontainer" if lld => pe.header.app_container = true,
        "--export-all-symbols" => pe.export_all_symbols = true,
        "--kill-at" => pe.stdcall.kill_at = true,
        "--warn-duplicate-exports" => pe.stdcall.warn_duplicates = true,
        "--leading-underscore" => pe.leading_underscore = Some(true),
        "--no-leading-underscore" => pe.leading_underscore = Some(false),
        // GNU's automatic default depends on whether debug sections survive.
        "--enable-long-section-names" | "--disable-long-section-names" => {
            pe.short_section_names = Some(arg == "--disable-long-section-names");
        }
        "--add-stdcall-alias" => pe.stdcall.add_alias = true,
        "--enable-stdcall-fixup" => {
            pe.stdcall.fixup = true;
            pe.stdcall.fixup_warnings = false;
        }
        "--disable-stdcall-fixup" => pe.stdcall.fixup = false,
        "--exclude-all-symbols" => {
            pe.export_all_symbols &= lld;
            pe.exclude_all_symbols = true;
        }
        "--large-address-aware" => pe.large_address_aware = Some(true),
        "--disable-large-address-aware" => pe.large_address_aware = Some(false),
        "--force-exe-suffix" => pe.force_exe_suffix = true,
        "--enable-auto-import" => pe.auto_import = Some(true),
        "--disable-auto-import" => pe.auto_import = Some(false),
        // Only MinGW-w64's version 2 list format is written.
        "--enable-runtime-pseudo-reloc" | "--enable-runtime-pseudo-reloc-v2" => {
            (pe.disable_runtime_pseudo_reloc, pe.runtime_pseudo_reloc_v1) = (false, false);
        }
        // Refused once parsing ends unless a later choice overrides it.
        "--enable-runtime-pseudo-reloc-v1" => pe.runtime_pseudo_reloc_v1 = true,
        "--enable-auto-image-base" => pe.auto_image_base = true,
        "--disable-auto-image-base" => pe.auto_image_base = false,
        "--disable-runtime-pseudo-reloc" => {
            (pe.disable_runtime_pseudo_reloc, pe.runtime_pseudo_reloc_v1) = (true, false)
        }
        // Accepted and ignored.
        "--use-nul-prefixed-import-tables" => {}
        // --compat-implib needs GNU long-format import members, not weak aliases.
        "--support-old-code" => pe.support_old_code = true,
        "--enable-extra-pe-debug" | "--enable-extra-pep-debug" => {}
        "--compat-implib" => pe.compat_implib = true,
        "--thumb-entry" => {
            bail!("{arg} is not implemented by bald's PE/COFF backend")
        }
        _ => return Ok(false),
    }
    Ok(true)
}
/// The names of an exclusion list, without empty fields.
fn exclusion_names<'a>(value: &'a str, pe: &PeArgs) -> impl Iterator<Item = &'a str> + use<'a> {
    let separators = exclusion_separators(pe.lld_mingw);
    let mut rest = value;
    std::iter::from_fn(move || {
        let (name, tail) = next_exclusion(rest, separators)?;
        rest = tail;
        Some(name)
    })
}

/// Only the named LLD driver drops ':', even with LLD defaults.
fn exclusion_separators(lld: bool) -> &'static [char] {
    if lld { &[','] } else { &[',', ':'] }
}

/// The first name of a list, and what follows its separator.
fn next_exclusion<'a>(list: &'a str, separators: &[char]) -> Option<(&'a str, &'a str)> {
    let list = list.trim_start_matches(separators);
    if list.is_empty() {
        return None;
    }
    Some(list.split_once(separators).unwrap_or((list, "")))
}
