//! Merging the inputs' ELF header flags, and naming the input that cannot be.
use anyhow::{Result, bail};

pub fn ppc32(inputs: impl Iterator<Item = u32>) -> Result<u32> {
    const RELOC: u32 = 0x10000;
    const LIB: u32 = 0x8000;
    const EMB: u32 = 0x8000_0000;
    let mut flags = None;
    for next in inputs {
        let Some(old) = flags else {
            flags = Some(next);
            continue;
        };
        if (next & RELOC != 0 && old & (RELOC | LIB) == 0) || (old & RELOC != 0 && next & (RELOC | LIB) == 0) {
            bail!("cannot mix -mrelocatable PowerPC objects with modules compiled normally");
        }
        if (next ^ old) & !(RELOC | LIB | EMB) != 0 {
            bail!("PowerPC objects use different e_flags fields");
        }
        let mut merged = old | (next & EMB);
        if next & LIB == 0 {
            merged &= !LIB;
        }
        if merged & LIB == 0 && next & (RELOC | LIB) != 0 && old & (RELOC | LIB) != 0 {
            merged |= RELOC;
        }
        flags = Some(merged);
    }
    Ok(flags.unwrap_or(0))
}

pub fn ppc64<'a>(inputs: impl Iterator<Item = (&'a str, u32)>, expected: u32, lld: bool, big: bool) -> Result<u32> {
    const GNU_ELFV1: &str = " in LLD mode; start with --flavor ld.bfd or run as ld.bfd for an ELFv1 link";
    let mut output = if lld { expected } else { 0 };
    for (name, flags) in inputs {
        if flags > 2 {
            bail!("{name}: unrecognized ppc64 e_flags: {flags}");
        }
        if flags != 0 {
            if output != 0 && flags != output {
                let hint = if lld && flags == 1 && big { GNU_ELFV1 } else { "" };
                bail!("{name}: ppc64 ELFv{flags} ABI is incompatible with ELFv{output}{hint}");
            }
            output = flags;
        }
    }
    Ok(output)
}

/// Add to a refusal to merge the inputs' header flags the first input that
/// `refused` rejects along with those before it.
pub fn name_incompatible<'a>(
    merged: Result<u32, impl std::fmt::Display>,
    inputs: impl Iterator<Item = (&'a str, u32)>,
    refused: impl Fn(&[u32]) -> bool,
) -> Result<u32> {
    merged.or_else(|error| {
        let (names, flags): (Vec<_>, Vec<_>) = inputs.unzip();
        match (0..flags.len()).find(|&last| refused(&flags[..=last])) {
            Some(last) => bail!("{}: {error}", names[last]),
            None => bail!("{error}"),
        }
    })
}
