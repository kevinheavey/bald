//! lld-link's options that set a field of the image's headers. They only touch `PeArgs`, the requested base and the
//! errors of `/stack` and `/heap`, so that proofs can read them without the state of every format.
use anyhow::Result;
use bald_args_pe::PeArgs;
use bald_args_pe_values::{numbers, size_pair, subsystem, switch, version_pair};
use bald_args_state::pe_sizes::{SizeErrors, SizeField};
use bald_error::implementation::message as msg;

/// Take `arg`, which is `/name` or `/name:value` with `name` in lower case. False if it is another option.
pub fn option(
    (arg, name, value): (&str, &str, Option<&str>),
    pe: &mut PeArgs,
    base: &mut Option<u64>,
    errors: &mut SizeErrors,
) -> Result<bool> {
    match name {
        "machine" => pe.machine = Some(machine(required(arg, value)?)?),
        "subsystem" => {
            let (name, version) = subsystem(required(arg, value)?)?;
            pe.subsystem = name;
            pe.header.subsystem_version = version.unwrap_or((6, 0));
        }
        "osversion" => pe.header.os_version = version_pair(required(arg, value)?)?,
        "version" => pe.header.image_version = version_pair(required(arg, value)?)?,
        "base" => *base = Some(numbers::<false>(required(arg, value)?)?.0),
        "stack" => errors.set_llvm(pe, SizeField::Stack, size_pair(given(arg, value)?)),
        "heap" => errors.set_llvm(pe, SizeField::Heap, size_pair(given(arg, value)?)),
        "align" => {
            pe.note_section_alignment();
            pe.header.section_alignment = u32::try_from(numbers::<false>(required(arg, value)?)?.0)?;
        }
        "filealign" => pe.header.file_alignment = u32::try_from(numbers::<false>(required(arg, value)?)?.0)?,
        "noseh" => {
            if value.is_some() {
                return Err(msg(format!("unexpected value for {arg}")));
            }
            pe.no_seh = true;
        }
        _ => return switch(name, value, pe),
    }
    Ok(true)
}

/// Take a `/name[:no]` switch for a bit of the DLL characteristics. False if it is another option.
pub fn choice((arg, name, value): (&str, &str, Option<&str>), pe: &mut PeArgs) -> Result<bool> {
    if name == "tsaware" {
        pe.terminal_server_aware = Some(flag(arg, value)?);
    } else if let Some(choice) = pe.header.choice(name) {
        *choice = flag(arg, value)?;
    } else {
        return Ok(false);
    }
    Ok(true)
}

/// `/FLAG` or `/FLAG:NO`, as lld-link's boolean options take them.
pub fn flag(arg: &str, value: Option<&str>) -> Result<bool> {
    let Some(value) = value else { return Ok(true) };
    if value.eq_ignore_ascii_case("no") {
        return Ok(false);
    }
    let name = arg.split_once(':').map_or(arg, |(name, _)| name);
    Err(msg(format!("{arg}: expected {name} or {name}:NO")))
}

fn given<'a>(arg: &str, value: Option<&'a str>) -> Result<&'a str> {
    value.ok_or_else(|| msg(format!("{arg} requires a value")))
}

fn required<'a>(arg: &str, value: Option<&'a str>) -> Result<&'a str> {
    match value {
        Some(value) if !value.is_empty() => Ok(value),
        _ => Err(msg(format!("{arg} requires a value"))),
    }
}

fn machine(name: &str) -> Result<u16> {
    Ok(match name.to_ascii_lowercase().as_str() {
        "x64" | "amd64" => 0x8664,
        "arm64" => 0xaa64,
        "arm64ec" => 0xa641,
        "x86" | "i386" => 0x14c,
        other => return Err(msg(format!("unsupported PE machine: {other}"))),
    })
}
