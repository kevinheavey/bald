pub mod mingw;
use anyhow::{Result, bail};
use bald_args_pe::PeArgs;

/// A subsystem, `None` for DEFAULT, which leaves it to inference; and its version.
pub type Subsystem = (Option<bald_args_pe::Subsystem>, Option<(u16, u16)>);

/// `/SUBSYSTEM:name[,major[.minor]]`.
pub fn subsystem(value: &str) -> Result<Subsystem> {
    let (name, version) = value.split_once(',').map_or((value, None), |(a, b)| (a, Some(b)));
    let lower = name.to_ascii_lowercase();
    if !matches!(
        lower.as_str(),
        "boot_application"
            | "console"
            | "default"
            | "efi_application"
            | "efi_boot_service_driver"
            | "efi_rom"
            | "efi_runtime_driver"
            | "native"
            | "posix"
            | "windows"
            | "xbox"
    ) {
        bail!("unknown subsystem: {name}");
    }
    let subsystem = bald_args_pe::Subsystem::named(&lower);
    Ok((subsystem, version.filter(|text| !text.is_empty()).map(version_pair).transpose()?))
}

/// `/STACK` and `/HEAP`: `reserve[,commit]`.
pub fn size_pair(value: &str) -> Result<(u64, Option<u64>)> {
    numbers::<true>(value)
}

/// lld-link's parseNumbers ignores the comma tail when only one number is
/// requested, and leaves a missing or empty second number at its default.
pub fn numbers<const WITH_COMMIT: bool>(value: &str) -> Result<(u64, Option<u64>)> {
    let (reserve, commit) = value.split_once(',').unwrap_or((value, ""));
    Ok((number(reserve)?, if WITH_COMMIT && !commit.is_empty() { Some(number(commit)?) } else { None }))
}

/// `YES` (or nothing) and `NO`.
pub fn boolean(value: Option<&str>) -> Result<bool> {
    match value.unwrap_or("yes").to_ascii_lowercase().as_str() {
        "yes" => Ok(true),
        "no" => Ok(false),
        value => bail!("expected YES or NO, got {value}"),
    }
}

/// Take a `/NAME[:YES|:NO]` switch, which replaces one choice.
pub fn switch(name: &str, value: Option<&str>, pe: &mut PeArgs) -> Result<bool> {
    match name {
        "largeaddressaware" => pe.large_address_aware = Some(boolean(value)?),
        "cetcompat" => pe.cet_compat = boolean(value)?,
        "fixed" => pe.fixed = boolean(value)?,
        "safeseh" => pe.safe_seh = Some(boolean(value)?),
        "nxcompat" => pe.header.nx_compat = boolean(value)?,
        "dynamicbase" => pe.dynamic_base = Some(boolean(value)?),
        _ => return Ok(false),
    }
    Ok(true)
}

/// A number as lld-link reads one (LLVM's `getAsInteger(0)`): `0x` hex,
/// `0b` binary, `0o` or a leading `0` octal, else decimal.
pub fn number(value: &str) -> Result<u64> {
    bald_args_spelling::numbers::llvm_unsigned(value, 0).ok_or_else(|| anyhow::anyhow!("invalid number: {value}"))
}

/// `major[.minor]`.
pub fn version_pair(value: &str) -> Result<(u16, u16)> {
    let (major, minor) = version_parts(value)?;
    Ok((major, minor.unwrap_or(0)))
}

#[inline]
fn version_parts(value: &str) -> Result<(u16, Option<u16>)> {
    let Some((major, minor)) = value.split_once('.') else {
        return Ok((version_component(value)?, None));
    };
    Ok((version_component(major)?, Some(version_component(if minor.is_empty() { "0" } else { minor })?)))
}

/// A decimal u32 narrowed to the version field, as LLVM's PE readers do.
fn version_component(value: &str) -> Result<u16> {
    bald_args_spelling::numbers::decimal_version(value)
        .ok_or_else(|| anyhow::anyhow!("invalid version component: {value}"))
}

/// Apply `/DEBUG[:values]` as lld-link does: each comma-separated value in
/// turn, NONE resetting the rest. `warn` hears about FASTLINK, which means
/// FULL.
pub fn debug(pe: &mut PeArgs, values: Option<&str>, mut warn: impl FnMut(&str)) -> Result<()> {
    let values = values.unwrap_or("full").to_ascii_lowercase();
    for value in values.split(',') {
        let value = if value == "fastlink" {
            warn("/debug:fastlink unsupported; using /debug:full");
            "full"
        } else {
            value
        };
        match value {
            "none" => {
                pe.debug_directory = false;
                pe.debug = false;
                pe.debug_dwarf = false;
                pe.debug_symtab = false;
                pe.debug_keep_sections = false;
            }
            "full" | "ghash" | "noghash" => {
                pe.debug_directory = true;
                pe.debug = true;
                pe.debug_dwarf = true;
                pe.debug_keep_sections = true;
            }
            "dwarf" => {
                pe.debug_dwarf_given = true;
                pe.debug_directory = true;
                pe.debug_dwarf = true;
                pe.debug_symtab = true;
                pe.debug_keep_sections = true;
            }
            "nodwarf" => pe.debug_dwarf = false,
            "symtab" => {
                pe.debug_symtab = true;
                pe.debug_keep_sections = true;
            }
            "nosymtab" => pe.debug_symtab = false,
            other => bail!("/debug: unknown option: {other}"),
        }
    }
    Ok(())
}

/// Trim LLVM ASCII list whitespace without changing symbol bytes.
pub fn trim_order_record(mut line: &[u8]) -> &[u8] {
    while line.first().is_some_and(|byte| byte.is_ascii_whitespace() || *byte == 0x0b) {
        line = &line[1..];
    }
    while line.last().is_some_and(|byte| byte.is_ascii_whitespace() || *byte == 0x0b) {
        line = &line[..line.len() - 1];
    }
    line
}

/// Set /FUNCTIONPADMIN only after a complete, in-range count. An empty
/// argument defers the choice to the output machine.
#[inline(always)]
pub fn set_function_padding<'a>(
    slot: &mut bald_args_pe::FunctionPadding,
    value: Option<&'a str>,
) -> Result<(), &'a str> {
    use bald_args_pe::FunctionPadding;
    *slot = match value {
        None | Some("") => FunctionPadding::MachineDefault,
        Some(text) => match bald_args_spelling::numbers::llvm_unsigned(text, 0).and_then(|n| u32::try_from(n).ok()) {
            Some(n) => FunctionPadding::Bytes(n),
            None => return Err(text),
        },
    };
    Ok(())
}
