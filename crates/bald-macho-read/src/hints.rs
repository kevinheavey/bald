use super::{array_bounds, read_at};
use anyhow::{Result, bail};
use bald_macho_types::{
    LOH_ARM64_ADRP_ADD, LOH_ARM64_ADRP_ADD_LDR, LOH_ARM64_ADRP_ADD_STR, LOH_ARM64_ADRP_ADRP, LOH_ARM64_ADRP_LDR,
    LOH_ARM64_ADRP_LDR_GOT, LOH_ARM64_ADRP_LDR_GOT_LDR, LOH_ARM64_ADRP_LDR_GOT_STR, LinkeditDataCommand,
};
#[derive(Clone, Copy, Debug)]
pub struct MachoLoh {
    pub kind: u8,
    pub args: [u64; 3],
}

pub fn decode(data: &[u8], command: &[u8], optimization_hints: &mut Vec<MachoLoh>) -> Result<()> {
    let command: LinkeditDataCommand = read_at(command, 0, "LC_LINKER_OPTIMIZATION_HINT")?;
    let start = command.dataoff as usize;
    let end = array_bounds::<1>(data, start, command.datasize as usize, "linker optimization hints")?;
    let mut pos = start;
    let read_uleb = |pos: &mut usize| -> Result<u64> {
        use bald_binary_read::leb128::Leb128Error;

        bald_binary_read::leb128::read_uleb128(&data[..end], pos).map_err(|error| {
            match error {
                Leb128Error::Truncated => {
                    anyhow::anyhow!("truncated ULEB in linker optimization hints")
                }
                // Running into the command's end is truncation.
                Leb128Error::TooLong if *pos == end => {
                    anyhow::anyhow!("truncated ULEB in linker optimization hints")
                }
                Leb128Error::Overflow | Leb128Error::TooLong => {
                    anyhow::anyhow!("overflowing ULEB in linker optimization hints")
                }
            }
        })
    };
    while pos < end {
        let kind = read_uleb(&mut pos)?;
        if kind == 0 {
            break;
        }
        let count = read_uleb(&mut pos)?;
        if count > 64 {
            bail!("too many arguments in linker optimization hint");
        }
        let count = count as usize;
        let mut args = [0u64; 3];
        for index in 0..count {
            let value = read_uleb(&mut pos)?;
            if index < args.len() {
                args[index] = value;
            }
        }
        let Ok(kind) = u8::try_from(kind) else {
            continue;
        };
        let expected = match kind {
            LOH_ARM64_ADRP_ADRP | LOH_ARM64_ADRP_LDR | LOH_ARM64_ADRP_ADD | LOH_ARM64_ADRP_LDR_GOT => 2,
            LOH_ARM64_ADRP_ADD_LDR
            | LOH_ARM64_ADRP_LDR_GOT_LDR
            | LOH_ARM64_ADRP_ADD_STR
            | LOH_ARM64_ADRP_LDR_GOT_STR => 3,
            _ => 0,
        };
        if expected != 0 && count == expected {
            optimization_hints.push(MachoLoh { kind, args });
        }
    }
    Ok(())
}
