//! Convert explicitly binary inputs only after ordinary inputs select a machine.
use anyhow::Result;
use bald_input_load::InputContext;
use bald_pe_driver_inputs::InputMode;
use std::path::PathBuf;

pub fn prepare<'a>(
    paths: &[PathBuf],
    datas: &mut [&'a [u8]],
    modes: &[InputMode],
    machine: Option<u16>,
    context: &InputContext<'a>,
) -> Result<()> {
    if machine == Some(bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC) {
        for data in datas.iter_mut() {
            *data = library(machine, data, context);
        }
    }
    if !modes.iter().any(|mode| mode.binary) {
        return Ok(());
    }
    let machine = machine
        .or_else(|| {
            datas.iter().zip(modes).find_map(|(data, mode)| {
                (!mode.binary).then(|| bald_pe_library_machine::coff_data_machine(data)).flatten()
            })
        })
        .unwrap_or(bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
    for ((path, data), mode) in paths.iter().zip(datas).zip(modes) {
        if mode.binary {
            *data = context.storage().retain(bald_pe_binary_input::object(machine, path, data)?).as_slice();
        }
    }
    Ok(())
}

/// The bytes a link for `machine` reads of library `data`: an ARM64EC link
/// reads a library's EC symbol index (`bald_pe_arm64ec_archive`).
#[inline]
pub fn library<'a>(machine: Option<u16>, data: &'a [u8], context: &InputContext<'a>) -> &'a [u8] {
    bald_pe_arm64ec_archive::for_link(machine, data, |bytes| context.storage().retain(bytes).as_slice())
}
