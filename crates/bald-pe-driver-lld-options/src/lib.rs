//! What lld-link derives from a PE link's options: function padding, header
//! characteristics and the PDB's linker environment block.
use anyhow::{Result, bail};
use bald_args_pe::{FunctionPadding, PeArgs};
use bald_coff::CoffObject;

/// Apply the requested hot-patch padding to eligible input objects.
pub fn function_padding(objects: &mut [CoffObject<'_>], pe_args: &PeArgs, machine: u16) -> Result<u32> {
    let padding = requested_padding(pe_args, machine)?;
    if padding != 0 {
        pad_objects(objects, padding, all_hot_patchable(pe_args, machine));
    }
    Ok(padding)
}

/// MSVC treats x64 functions as hot-patchable even in objects without
/// CodeView. x86 still needs the compiler's /hotpatch record.
fn all_hot_patchable(pe_args: &PeArgs, machine: u16) -> bool {
    pe_args.native_msvc && machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64
}

fn pad_objects(objects: &mut [CoffObject<'_>], padding: u32, all: bool) {
    for object in objects {
        if all || hot_patchable(object) {
            object.hotpatch_padding = padding;
        }
    }
}

fn requested_padding(pe_args: &PeArgs, machine: u16) -> Result<u32> {
    let padding = match pe_args.function_pad_min {
        FunctionPadding::Disabled => 0,
        FunctionPadding::MachineDefault if bald_coff_types::is_any_arm64(machine) => {
            bail!("/functionpadmin: invalid argument for this machine")
        }
        FunctionPadding::MachineDefault if machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 => 5,
        FunctionPadding::MachineDefault => 6,
        FunctionPadding::Bytes(bytes) => bytes,
    };
    if !pe_args.ex_dll_characteristics.accepts_function_padding(padding) {
        bail!("/hotpatchcompatible: requires at least 6 bytes of /functionpadmin");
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
/// pdbMakeAbsolute() makes them, and the options, quoted. `arguments` are the
/// expanded ones, if they are known.
pub fn pdb_environment(
    pdb: &std::path::Path,
    source_path: Option<&std::path::Path>,
    inputs: &[bald_args_common::Input<'_>],
    arguments: Option<&[&str]>,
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
    let line = |arguments: &mut dyn Iterator<Item = &str>| {
        let mut plugin_value = false;
        let args = arguments.filter(|arg| {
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
    };
    let command = match arguments {
        Some(arguments) => line(&mut arguments.iter().copied()),
        None => bald_response::Arguments::load().map(|all| line(&mut all.iter())).unwrap_or_default(),
    };
    [
        base.clone(),
        bald_pe_write_types::pdb_absolute_path(&base, &exe),
        bald_pe_write_types::pdb_absolute_path(&base, &bald_input_file_name::of_path(pdb)),
        command,
    ]
}

#[cfg(test)]
fn record(machine: u16, flags: u32) -> [u8; 100] {
    let mut data = [0u8; 100];
    data[..2].copy_from_slice(&machine.to_le_bytes());
    data[2] = 1;
    data[20..28].copy_from_slice(b".debug$S");
    data[36] = 40;
    data[40] = 60;
    // C13 signature followed by one S_COMPILE3 record.
    data[60] = 4;
    data[64] = 0xf1;
    data[68] = 28;
    data[72] = 26;
    data[74] = 0x3c;
    data[75] = 0x11;
    data[76..80].copy_from_slice(&flags.to_le_bytes());
    data
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_coff_types::{
        IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_ARM64EC, IMAGE_FILE_MACHINE_ARM64X,
        IMAGE_FILE_MACHINE_I386,
    };

    #[test]
    fn only_marked_objects_receive_explicit_padding() {
        let (unmarked, marked) = (record(IMAGE_FILE_MACHINE_I386, 0), record(IMAGE_FILE_MACHINE_I386, 1 << 14));
        let mut objects = [
            CoffObject::parse("a.obj", &unmarked).unwrap(),
            CoffObject::parse("b.obj", &marked).unwrap(),
            CoffObject::parse("c.obj", &marked).unwrap(),
        ];
        objects[0].hotpatch_padding = 11;
        let args = PeArgs { function_pad_min: FunctionPadding::Bytes(u32::MAX), ..PeArgs::default() };
        function_padding(&mut objects, &args, IMAGE_FILE_MACHINE_I386).unwrap();
        assert_eq!(objects.map(|o| o.hotpatch_padding), [11, u32::MAX, u32::MAX]);
    }

    #[test]
    fn only_the_hot_patch_bit_of_the_compile_flags_marks_an_object() {
        for bit in 0..32 {
            let data = record(IMAGE_FILE_MACHINE_I386, 1 << bit);
            let mut objects = [CoffObject::parse("a.obj", &data).unwrap()];
            assert_eq!(objects[0].compile_flags(), Some(1 << bit));
            let args = PeArgs { function_pad_min: FunctionPadding::Bytes(7), ..PeArgs::default() };
            function_padding(&mut objects, &args, IMAGE_FILE_MACHINE_I386).unwrap();
            assert_eq!(objects[0].hotpatch_padding, if bit == 14 { 7 } else { 0 }, "bit {bit}");
        }
    }

    #[test]
    fn only_the_default_depends_on_the_machine() {
        for (machine, default) in [
            (IMAGE_FILE_MACHINE_I386, Some(5)),
            (IMAGE_FILE_MACHINE_AMD64, Some(6)),
            (IMAGE_FILE_MACHINE_ARM64, None),
            (IMAGE_FILE_MACHINE_ARM64EC, None),
            (IMAGE_FILE_MACHINE_ARM64X, None),
        ] {
            for (function_pad_min, expected) in [
                (FunctionPadding::Disabled, Some(0)),
                (FunctionPadding::MachineDefault, default),
                (FunctionPadding::Bytes(0), Some(0)),
                (FunctionPadding::Bytes(5), Some(5)),
                (FunctionPadding::Bytes(6), Some(6)),
                (FunctionPadding::Bytes(u32::MAX - 1), Some(u32::MAX - 1)),
                (FunctionPadding::Bytes(u32::MAX), Some(u32::MAX)),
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
