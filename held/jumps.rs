//! The jumps to imported functions, through their import slots.

use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_pe_fast_reloc::thunk::{write_i386, write_import_thunk};
use bald_pe_image_layout::symbols::ImportAddresses;
use bald_pe_write_plan::{IMAGE_REL_BASED_HIGHLOW, OutSec, output_range};
use bald_pe_write_prepare::Prepared;
use bstr::BString;
use std::ops::Range;

/// How a machine's jumps name their slots.
#[derive(Clone, Copy)]
pub(crate) enum Machine {
    Amd64,
    Arm64,
    /// By address, for an image at `base`.
    I386 {
        base: u64,
    },
}

/// Where a jump goes in the file and in memory, and the address of its slot.
type Jump = (Range<usize>, u64, u64);

/// Write the jump of each name in `thunk_syms` to its place in the output
/// section `text`. The result has the base relocations that they need.
pub(crate) fn write(
    file: &mut [u8],
    machine: Machine,
    prepared: &Prepared<'_>,
    text: &OutSec,
    addresses: &ImportAddresses,
) -> Result<Vec<(u64, u16)>> {
    let file_len = file.len();
    let names = prepared.thunk_syms.iter().enumerate();
    let jumps = names.map(|(index, name)| place(file_len, machine, index, name, prepared, text, addresses));
    write_all(file, machine, jumps)
}

// Apart from `write`, since Aeneas repeats all fields of `Prepared` in a loop
// of a function that reads them.
fn write_all(file: &mut [u8], machine: Machine, jumps: impl Iterator<Item = Result<Jump>>) -> Result<Vec<(u64, u16)>> {
    let mut base_relocations = Vec::new();
    for jump in jumps {
        let (range, rva, slot) = jump?;
        if put(&mut file[range], machine, rva, slot)? {
            base_relocations.push((rva + 2, IMAGE_REL_BASED_HIGHLOW));
        }
    }
    Ok(base_relocations)
}

fn place(
    file_len: usize,
    machine: Machine,
    index: usize,
    name: &BString,
    prepared: &Prepared<'_>,
    text: &OutSec,
    addresses: &ImportAddresses,
) -> Result<Jump> {
    let offset = prepared
        .thunk_offset(index)
        .and_then(|offset| prepared.thunk_base.checked_add(offset))
        .context("PE import-thunk offset overflows u64")?;
    let at = text.file_off.checked_add(offset).context("PE import-thunk file offset overflows u64")?;
    let size: u8 = match machine {
        Machine::Arm64 => 12,
        Machine::Amd64 | Machine::I386 { .. } => 6,
    };
    anyhow::ensure!(
        offset.checked_add(u64::from(size)).is_some_and(|end| end <= text.size),
        "import thunk is outside its section"
    );
    let range = output_range(file_len, at, usize::from(size), "import thunk")?;
    let rva = text.rva.checked_add(offset).context("PE import-thunk RVA overflows u64")?;
    let slot = addresses.slots.get(name).with_context(|| format!("PE import thunk `{name}` has no IAT slot"))?;
    Ok((range, rva, *slot))
}

/// Write one jump. The result is whether the loader has to move the address
/// in it with the image.
fn put(code: &mut [u8], machine: Machine, rva: u64, slot: u64) -> Result<bool> {
    match machine {
        Machine::I386 { base } => {
            // jmp dword [slot]
            let slot = u32::try_from(base + slot)
                .map_err(|error| int_context(error, "a 32-bit import slot's address exceeds u32"))?;
            write_i386(code, slot)?;
            Ok(true)
        }
        Machine::Amd64 => {
            write_import_thunk(code, false, rva, slot)?;
            Ok(false)
        }
        Machine::Arm64 => {
            write_import_thunk(code, true, rva, slot)?;
            Ok(false)
        }
    }
}
