use bald_args_types::Args;
use bald_input_format::{DetectFlags, Detection, InputFormat, InputRemap, detect_with_remap};

pub(super) fn detect<'a>(
    parsed: &Args<'_>,
    inputs: &'a [bald_args_common::Input<'_>],
    remap: Option<InputRemap<'_>>,
    infer_wasm: bool,
) -> (Detection<'a>, Option<bald_elf_types::Arch>, bool) {
    // /MACHINE is an explicit PE target whose libraries may need /LIBPATH.
    if parsed.pe.forces_coff_input() {
        (Detection::Recognized(InputFormat::Coff), None, false)
    } else {
        let result = bald_par::temp_root(|par| {
            detect_with_remap(
                par,
                parsed.common.chroot.as_deref(),
                inputs,
                &parsed.pe.definitions,
                remap,
                DetectFlags { lld: parsed.elf.linking.ld_lld, open_target: infer_wasm },
            )
        });
        if infer_wasm
            && matches!(result.0, Detection::Unknown { path: None })
            && parsed.common.chroot.is_none()
            && remap.is_none()
            && !parsed.pe.lld_link
            && !parsed.macho.ld64_syntax
            && parsed.elf.optimization.emulation.is_none()
            && bald_par::temp_root(|par| bald_input_format::wasm_library_inputs(par, inputs, &parsed.common.lib_dirs))
        {
            return (Detection::Recognized(InputFormat::Wasm), None, false);
        }
        result
    }
}
