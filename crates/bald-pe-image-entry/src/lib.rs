//! A GNU PE link's entry when its entry symbol is undefined: an address the
//! option named as a number, else the start of `.text`.
use anyhow::{Result, bail};
use bald_pe_write_prepare::Prepared;

/// GNU ld's entry for an executable whose entry symbol is undefined: the start of `.text`, with a warning when `-e` named the symbol. Otherwise (`entry_fallback` unset, lld-link) it is an error.
pub fn fallback_entry(
    prepared: &Prepared<'_>,
    opts: &bald_pe_write_plan::PeOptions,
    warnings: &mut Vec<bald_pe_warning::Warning>,
) -> Result<u64> {
    let Some(warn) = opts.entry_fallback else {
        bail!("undefined entry symbol `{}`", opts.image.entry);
    };
    if let Some(rva) = numeric_entry(opts) {
        return Ok(rva);
    }
    let text = (prepared.outsecs.iter()).find(|section| section.name == b".text");
    let rva = text.map_or(0, |section| section.rva);
    if warn {
        let i386 = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
        warnings.push(
            format!(
                "cannot find entry symbol {}; defaulting to {:0width$x}",
                opts.image.entry,
                opts.image.base + rva,
                width = if i386 { 8 } else { 16 }
            )
            .into(),
        );
    }
    Ok(rva)
}

/// GNU ld's entry for a DLL whose entry symbol is undefined: an address the
/// option named as a number, else 0 ("not setting start address"), with a
/// warning when `-e` named the symbol. lld's MinGW driver writes 0 silently.
pub fn dll_entry(opts: &bald_pe_write_plan::PeOptions, warnings: &mut Vec<bald_pe_warning::Warning>) -> u64 {
    numeric_entry(opts).unwrap_or_else(|| {
        if opts.entry_fallback == Some(true) {
            warnings.push(format!("cannot find entry symbol {}; not setting start address", opts.image.entry).into());
        }
        0
    })
}

/// GNU ld's entry named by a number rather than a symbol (`-e 0x140001010`): that address's RVA, wrapping in 32 bits, or 0 for address 0.
pub fn numeric_entry(opts: &bald_pe_write_plan::PeOptions) -> Option<u64> {
    opts.entry_fallback?;
    let i386 = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    // An i386 entry name takes the C underscore before it is looked up.
    let text = match opts.image.entry.strip_prefix('_') {
        Some(text) if i386 => text,
        _ => opts.image.entry.as_str(),
    };
    let address = if text.is_empty() { 0 } else { parse_c_number(text)? };
    Some(if address == 0 { 0 } else { u64::from(address.wrapping_sub(opts.image.base) as u32) })
}

/// A whole C integer literal: `0x` hexadecimal, `0` octal or decimal.
fn parse_c_number(text: &str) -> Option<u64> {
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if text.len() > 1
        && let Some(octal) = text.strip_prefix('0')
    {
        u64::from_str_radix(octal, 8).ok()
    } else {
        text.parse().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::numeric_entry;

    #[test]
    fn gnu_numeric_entries_are_addresses() {
        let mut opts = bald_pe_write_plan::PeOptions { entry_fallback: Some(true), ..Default::default() };
        let entry = |opts: &mut bald_pe_write_plan::PeOptions, text: &str| {
            opts.image.entry = text.to_owned();
            numeric_entry(opts)
        };
        assert_eq!(entry(&mut opts, "0x140001010"), Some(0x1010));
        assert_eq!(entry(&mut opts, "0x10"), Some(0xc000_0010));
        assert_eq!(entry(&mut opts, "0"), Some(0));
        assert_eq!(entry(&mut opts, ""), Some(0));
        opts.image.machine = bald_coff_types::IMAGE_FILE_MACHINE_I386;
        assert_eq!(entry(&mut opts, "_"), Some(0));
        assert_eq!(entry(&mut opts, "main"), None);
        opts.entry_fallback = None;
        assert_eq!(entry(&mut opts, "0x140001010"), None);
    }
}
