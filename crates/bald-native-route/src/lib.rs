//! Which backend a link's parsed command line takes: its inputs' format, and
//! whether an ELF link runs LTO code generation in this process.
use bald_args_types::Args;
use bald_input_format::{DetectFlags, Detection, ElfHints, InputFormat, InputRemap, detect_for_link};

/// Driver-specific formats take precedence over inferring the format from input files.
pub fn driver_target(parsed: &Args<'_>, named_gnu_driver: bool) -> Option<InputFormat> {
    if parsed.macho.ld64_syntax {
        Some(InputFormat::Macho)
    } else if parsed.pe.lld_link || parsed.driver.is_pe() {
        Some(InputFormat::Coff)
    } else {
        named_gnu_driver.then_some(InputFormat::Elf)
    }
}

/// Probe the input format and collect sizing hints in the same header read.
pub fn detect_with_hints<'a>(
    par: &bald_par::Par,
    parsed: &Args<'_>,
    inputs: &'a [bald_args_common::Input<'_>],
    remap: Option<InputRemap<'_>>,
    infer_wasm: bool,
) -> (Detection<'a>, ElfHints) {
    // /MACHINE is an explicit PE target whose libraries may need /LIBPATH.
    if parsed.pe.forces_coff_input() {
        (Detection::Recognized(InputFormat::Coff), ElfHints::default())
    } else {
        let result = detect_for_link(
            par,
            parsed.common.chroot.as_deref(),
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
            return (Detection::Recognized(InputFormat::Wasm), ElfHints::default());
        }
        result
    }
}

/// A small, self-contained object has too little parallel work to repay
/// starting several workers. Symbol-heavy links can already benefit
/// from parallelism at 128 KiB, so cap the shortcut at 64 KiB.
pub fn small_static_object(args: &Args<'_>, target: Option<InputFormat>, elf: ElfHints) -> bool {
    cfg!(all(target_os = "linux", target_arch = "x86_64"))
        && matches!(target, None | Some(InputFormat::Elf))
        && elf.arch == Some(bald_elf_types::Arch::X86_64)
        && elf.single_object_bytes.is_some_and(|bytes| bytes <= 64 << 10)
        && args.elf.linking.static_mode
        && !args.common.relocatable
        && !args.elf.output_kind.is_shared()
        && args.elf.linking.plugin.is_none()
        && args.elf.linking.plugins.is_empty()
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

/// Choose before opening any outputs or merging counts. Only a version
/// mismatch in a recognizable PGD can opt into the configured vendor link.
/// Missing, corrupt and same-version databases keep direct diagnostics.
pub fn profile_link<'a>(parsed: &'a Args<'_>) -> Option<&'a std::path::Path> {
    use bald_file_ranges::{FileRanges, Ranges};
    use bald_pdb_msf::msf::Reader;
    let pe = &parsed.pe;
    pe.msvc_profile.as_ref()?;
    if !pe.msvc_c2 {
        return pe.msvc_ltcg.as_deref();
    }
    let link = pe.msvc_pgd_link.as_deref()?;
    let (options, db) = pe.direct_profile(&parsed.common.output)?;
    if options.mode.training() {
        return None;
    }
    let file = FileRanges::open(&db).ok()?;
    let reader = Reader::from_ranges(&file).ok()?;
    let runs = reader.stream_runs(6)?;
    let &(offset, len) = runs.first()?;
    if len < 8 {
        return None;
    }
    let head = file.array::<8>(offset)?;
    let version = u32::from_le_bytes(head[4..].try_into().ok()?);
    (&head[..4] == b"POGO" && version != 0 && version != bald_msvc_profile::PGD_VERSION).then_some(link)
}

/// A PGO link updates a persistent .pgd and names it in the instrumented
/// program. Do not stage the image or reuse the incremental object cache.
pub fn msvc_profile(
    link: &std::path::Path,
    parsed: &Args<'_>,
    target: Option<InputFormat>,
    argv: &[&str],
) -> Result<(), String> {
    if target != Some(InputFormat::Coff) {
        return Err("MSVC PGO requires a PE link".into());
    }
    let mut command = std::process::Command::new(link);
    command.env_remove("LINK").env_remove("_LINK_");
    // The driver has already expanded response files. Preserve spelling,
    // argument order and the original working directory for LINK.
    let args = match argv {
        ["--flavor" | "-flavor", _, rest @ ..] => rest,
        [first, rest @ ..] if first.starts_with("--flavor=") => rest,
        _ => argv,
    };
    let status = bald_msvc_librarian::profile(&mut command, args, &parsed.pe.include_optional, &parsed.pe.include_glob)
        .map_err(|error| format!("running {}: {error:#}", link.display()))?;
    if !status.success() {
        return Err(format!("profile-guided MSVC link failed ({status})"));
    }
    Ok(())
}
