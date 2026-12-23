//! lld-link's MinGW-only options, which lld's MinGW driver passes for GNU
//! ld's (`--kill-at` becomes `-kill-at`, `--wrap=sym` `-wrap:sym`). Each
//! sets what the GNU spelling sets. With a dash they are taken once the
//! command line is an lld-link one (bald runs as `lld-link`, or
//! `-lldmingw` came first), so `-lld-allow-duplicate-weak` is not
//! `-l ld-allow-duplicate-weak`.
use anyhow::{Result, bail};
use bald_args_pe::{PeArgs, split_value};
use bald_args_state::ParseState;

pub fn handle(arg: &str, state: &mut ParseState<'_>, program_is_lld_link: bool) -> Result<bool> {
    take(arg, &mut state.pe, &mut state.elf_dynamic.args.wrap, program_is_lld_link)
}

fn take(arg: &str, pe: &mut PeArgs, wrapped: &mut Vec<String>, program_is_lld_link: bool) -> Result<bool> {
    let slash = arg.starts_with('/');
    let dash = arg.starts_with('-') && !arg.starts_with("--");
    if !slash && !(dash && (program_is_lld_link || pe.lld_mingw)) {
        return Ok(false);
    }
    let (key, value) = split_value(&arg[1..], ':');
    match key.to_ascii_lowercase().as_str() {
        "auto-import" => pe.auto_import = Some(flag(arg, key, value)?),
        "runtime-pseudo-reloc" => pe.disable_runtime_pseudo_reloc = !flag(arg, key, value)?,
        // As GNU ld's --enable-stdcall-fixup, an explicit one is silent.
        "stdcall-fixup" => {
            pe.stdcall.fixup = flag(arg, key, value)?;
            pe.stdcall.fixup_warnings &= !pe.stdcall.fixup;
        }
        "kill-at" => {
            no_value(arg, value)?;
            pe.stdcall.kill_at = true;
        }
        "output-def" => {
            pe.output_def = Some(required(arg, value)?.into());
            pe.lld_output_def = true;
        }
        "export-all-symbols" => {
            no_value(arg, value)?;
            pe.export_all_symbols = true;
        }
        // Only the implicit export of everything: lld-link's
        // `-export-all-symbols` still exports all.
        "exclude-all-symbols" => {
            no_value(arg, value)?;
            pe.exclude_all_symbols = true;
        }
        // Keep the first of duplicate weak definitions (MinGW's default)
        // rather than report them.
        "lld-allow-duplicate-weak" => pe.allow_duplicate_weak = Some(flag(arg, key, value)?),
        "wrap" => wrapped.push(required(arg, value)?.to_owned()),
        _ => return Ok(false),
    }
    Ok(true)
}

/// `/FLAG` or `/FLAG:NO`, as lld-link's boolean options take them.
fn flag(arg: &str, key: &str, value: Option<&str>) -> Result<bool> {
    match value {
        None => Ok(true),
        Some(value) if value.eq_ignore_ascii_case("no") => Ok(false),
        Some(_) => bail!("{arg}: expected {} or {}:NO", &arg[..1 + key.len()], &arg[..1 + key.len()]),
    }
}

fn no_value(arg: &str, value: Option<&str>) -> Result<()> {
    if value.is_some() {
        bail!("unexpected value for {arg}");
    }
    Ok(())
}

fn required<'a>(arg: &str, value: Option<&'a str>) -> Result<&'a str> {
    match value {
        Some(value) if !value.is_empty() => Ok(value),
        _ => bail!("{arg} requires a value"),
    }
}
