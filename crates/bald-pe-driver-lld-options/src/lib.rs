//! What lld-link derives from a PE link's options: function padding, header
//! characteristics and the PDB's linker environment block.
use anyhow::{Result, bail};
use bald_args_pe::PeArgs;
use bald_coff::CoffObject;

enum FunctionPadding {
    Disabled,
    MachineDefault,
    Bytes(u32),
}

impl FunctionPadding {
    fn from_args(args: &PeArgs) -> Self {
        // PeArgs uses MAX for the bare switch, including an empty argument.
        // Preserve that encoding here only. An explicit MAX still aliases it.
        match args.function_pad_min {
            None => Self::Disabled,
            Some(u32::MAX) => Self::MachineDefault,
            Some(bytes) => Self::Bytes(bytes),
        }
    }

    fn bytes(self, machine: u16) -> Result<u32> {
        match self {
            Self::Disabled => Ok(0),
            Self::MachineDefault => match machine {
                bald_coff_types::IMAGE_FILE_MACHINE_ARM64 => {
                    bail!("/functionpadmin: invalid argument for this machine")
                }
                bald_coff_types::IMAGE_FILE_MACHINE_I386 => Ok(5),
                _ => Ok(6),
            },
            Self::Bytes(bytes) => Ok(bytes),
        }
    }
}

/// Apply the requested hot-patch padding to eligible input objects.
pub fn function_padding(objects: &mut [CoffObject<'_>], pe_args: &PeArgs, machine: u16) -> Result<u32> {
    let padding = FunctionPadding::from_args(pe_args).bytes(machine)?;
    if !pe_args.ex_dll_characteristics.accepts_function_padding(padding) {
        bail!("/hotpatchcompatible: requires at least 6 bytes of /functionpadmin");
    }
    if padding != 0 {
        // MSVC treats x64 functions as hot-patchable even in objects without
        // CodeView. x86 still needs the compiler's /hotpatch record.
        let x64 = pe_args.native_msvc && machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
        for object in objects.iter_mut().filter(|object| x64 || hot_patchable(object)) {
            object.hotpatch_padding = padding;
        }
    }
    Ok(padding)
}

/// Whether the object's CodeView compile record says it was built for hot
/// patching (`/hotpatch`, clang's `-fms-hotpatch`).
fn hot_patchable(object: &CoffObject<'_>) -> bool {
    const HOT_PATCH: u32 = 1 << 14;
    object.compile_flags().is_some_and(|flags| flags & HOT_PATCH != 0)
}

/// The COFF Characteristics bits the options add.
pub fn file_characteristics(pe_args: &PeArgs) -> u16 {
    let mut bits = 0;
    if pe_args.driver_uponly {
        bits |= 0x4000; // IMAGE_FILE_UP_SYSTEM_ONLY
    }
    if pe_args.swaprun_cd {
        bits |= 0x0400; // IMAGE_FILE_REMOVABLE_RUN_FROM_SWAP
    }
    if pe_args.swaprun_net {
        bits |= 0x0800; // IMAGE_FILE_NET_RUN_FROM_SWAP
    }
    bits
}

/// The optional header's DllCharacteristics bits the options add.
pub fn dll_characteristics(pe_args: &PeArgs, dll: bool, ld_lld: bool) -> u16 {
    let mut bits = 0;
    if pe_args.header.app_container {
        bits |= 0x1000; // APPCONTAINER
    }
    if pe_args.driver_wdm {
        bits |= 0x2000; // WDM_DRIVER
    }
    if !pe_args.header.allow_bind {
        bits |= 0x0800; // NO_BIND
    }
    if !pe_args.header.allow_isolation {
        bits |= 0x0200; // NO_ISOLATION
    }
    if pe_args.header.integrity_check {
        bits |= 0x0080; // FORCE_INTEGRITY
    }
    if (!dll || !(pe_args.lld_link || ld_lld)) && pe_args.terminal_server_aware.unwrap_or(pe_args.lld_link || ld_lld) {
        bits |= 0x8000; // TERMINAL_SERVER_AWARE
    }
    if !pe_args.lld_link && !ld_lld && pe_args.no_seh {
        bits |= 0x0400; // NO_SEH
    }
    bits
}

/// lld-link's `* Linker *` environment block: the working directory (or
/// `/PDBSOURCEPATH`), the program and PDB paths made absolute under it as
/// pdbMakeAbsolute() makes them, and the options, quoted.
pub fn pdb_environment(
    pdb: &std::path::Path,
    source_path: Option<&std::path::Path>,
    inputs: &[bald_args_common::Input<'_>],
    driver: bald_driver_options::Driver,
) -> [String; 4] {
    let cwd =
        std::env::current_dir().map_or_else(|_| String::new(), |cwd| bald_input_file_name::of_path(&cwd).into_owned());
    let base = source_path.map_or_else(|| cwd.clone(), |path| bald_input_file_name::of_path(path).into_owned());
    let exe = std::env::args_os()
        .next()
        .map(|path| bald_input_file_name::encode(path.as_encoded_bytes()).into_owned())
        .unwrap_or_default();
    // Response files expanded and inputs left out, as link.exe does; so
    // are Bald's own process controls, which say nothing about the link.
    let inputs: rustc_hash::FxHashSet<&str> = inputs.iter().filter_map(|input| input.kind.file_path()).collect();
    let option = |arg: &&str| {
        const PROCESS: [&str; 6] = ["--no-fork", "--fork", "--stats", "--perf", "--threads", "--cache"];
        !inputs.contains(arg)
            && !PROCESS
                .iter()
                .any(|control| arg.strip_prefix(control).is_some_and(|rest| rest.is_empty() || rest.starts_with('=')))
    };
    let command = bald_response::Arguments::load()
        .map(|arguments| {
            let mut plugin_value = false;
            let args = arguments.iter().filter(|arg| {
                if std::mem::take(&mut plugin_value) {
                    return false;
                }
                if matches!(*arg, "-plugin" | "--plugin" | "-plugin-opt" | "--plugin-opt") {
                    plugin_value = true;
                    return false;
                }
                !["-plugin=", "--plugin=", "-plugin-opt=", "--plugin-opt="].iter().any(|prefix| arg.starts_with(prefix))
            });
            bald_pe_write_types::pdb_command_line(args, option, driver)
        })
        .unwrap_or_default();
    [
        base.clone(),
        bald_pe_write_types::pdb_absolute_path(&base, &exe),
        bald_pe_write_types::pdb_absolute_path(&base, &bald_input_file_name::of_path(pdb)),
        command,
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386};

    #[test]
    fn only_the_default_depends_on_the_machine() {
        for (machine, default) in
            [(IMAGE_FILE_MACHINE_I386, Some(5)), (IMAGE_FILE_MACHINE_AMD64, Some(6)), (IMAGE_FILE_MACHINE_ARM64, None)]
        {
            // The policy has no reserved byte count, even though PeArgs does.
            assert_eq!(FunctionPadding::Bytes(u32::MAX).bytes(machine).unwrap(), u32::MAX);
            for (function_pad_min, expected) in [
                (None, Some(0)),
                (Some(u32::MAX), default),
                (Some(0), Some(0)),
                (Some(5), Some(5)),
                (Some(6), Some(6)),
                (Some(u32::MAX - 1), Some(u32::MAX - 1)),
            ] {
                let args = PeArgs { function_pad_min, ..PeArgs::default() };
                let result = function_padding(&mut [], &args, machine);
                if let Some(bytes) = expected {
                    assert_eq!(result.unwrap(), bytes);
                } else {
                    assert_eq!(result.unwrap_err().to_string(), "/functionpadmin: invalid argument for this machine");
                }
            }
        }
    }
}
