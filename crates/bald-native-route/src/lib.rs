//! Which backend a link's parsed command line takes: its inputs' format, and
//! whether an ELF link runs LTO code generation in this process.
use bald_args_types::Args;
use bald_input_format::{DetectFlags, Detection, Files, InputFormat, InputRemap, detect_with_remap};

pub fn detect<'a>(
    par: &bald_par::Par,
    parsed: &Args<'_>,
    inputs: &'a [bald_args_common::Input<'_>],
    remap: Option<InputRemap<'_>>,
    infer_wasm: bool,
    memory: Option<&bald_link_memory::Inputs<'_>>,
) -> (Detection<'a>, Option<bald_elf_types::Arch>, bool) {
    // /MACHINE is an explicit PE target whose libraries may need /LIBPATH.
    if parsed.pe.forces_coff_input() {
        (Detection::Recognized(InputFormat::Coff), None, false)
    } else {
        let result = detect_with_remap(
            par,
            Files { root: parsed.common.chroot.as_deref(), memory },
            inputs,
            &parsed.pe.definitions,
            remap,
            DetectFlags { lld: parsed.elf.linking.ld_lld, open_target: infer_wasm },
        );
        if infer_wasm
            && matches!(result.0, Detection::Unknown { path: None })
            && parsed.common.chroot.is_none()
            && remap.is_none()
            && !parsed.pe.lld_link
            && !parsed.macho.ld64_syntax
            && parsed.elf.optimization.emulation.is_none()
            && bald_input_format::wasm_library_inputs(par, inputs, &parsed.common.lib_dirs)
        {
            return (Detection::Recognized(InputFormat::Wasm), None, false);
        }
        result
    }
}

/// HIP passes the device target in `-plugin-opt=mcpu=gfx…`. Check the
/// last CPU as LLVMgold does, without reopening the bitcode input.
pub fn amdgpu_lto(parsed: &Args<'_>) -> bool {
    parsed
        .elf
        .linking
        .plugin_opts
        .iter()
        .rev()
        .find_map(|opt| opt.strip_prefix("mcpu="))
        .and_then(|cpu| cpu.strip_prefix("gfx"))
        .is_some_and(|id| id.as_bytes().first().is_some_and(u8::is_ascii_digit))
}

/// Whether a one-shot ELF link will run LTO code generation: an LLVM plugin
/// with options that still generate code, or bitcode among its first inputs.
#[cfg(target_os = "linux")]
pub fn lto_process_hint(parsed: &Args<'_>, target: Option<InputFormat>, bitcode_input: bool) -> bool {
    if target.is_some_and(|format| format != InputFormat::Elf)
        || parsed.pe.lld_link
        || parsed.macho.ld64_syntax
        || parsed.macho.arch.is_some()
    {
        return false;
    }
    use bald_lto_control::ControlKind as Kind;
    let codegen = |options: &[String]| {
        !options.iter().any(|option| {
            option.starts_with("thinlto-index-only")
                || option == "emit-asm"
                || bald_lto_control::Control::is(option, &[Kind::EmitIndexFiles, Kind::EmitAsm, Kind::EmitLlvm])
        })
    };
    if !codegen(&parsed.elf.linking.plugin_opts) {
        return false;
    }

    let nongcc = |path: &str| {
        !std::path::Path::new(path).file_name().is_some_and(|name| name.to_string_lossy().contains("lto_plugin"))
    };
    // HIP and other clang drivers name raw LLVM bitcode inputs .o.
    bitcode_input
        || parsed.elf.linking.plugin.as_deref().is_some_and(nongcc)
        || parsed.elf.linking.plugins.iter().any(|(path, options)| nongcc(path) && codegen(options))
        || parsed.common.inputs.iter().take(16).any(|input| {
            let path = match &input.kind {
                bald_args_common::InputKind::File(path) => std::path::Path::new(path.as_ref()),
                bald_args_common::InputKind::NativeFile(path) => path.as_path(),
                bald_args_common::InputKind::ScriptFile(_)
                | bald_args_common::InputKind::Lib(_)
                | bald_args_common::InputKind::Framework(_) => return false,
            };
            path.extension().is_some_and(|extension| extension == "bc")
        })
}
