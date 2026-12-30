//! Options that change one setting, or add to one list. They read no file.
use anyhow::{Result, anyhow, bail};
use bald_args_macho::{MachoArgs, TargetArch, option_policy};
use bald_args_macho_numbers::{parse_deployment_version, parse_macho_platform};
use bald_args_state::CommonState;
use bald_args_values::required_value;
use bald_error::implementation::{anyhow_context as context_literal, anyhow_context_message as context};
use bald_symbol_pattern::bytes::BytePattern;
use std::path::PathBuf;

/// Go past the arguments of an option.
fn leave_out<'arg, I: Iterator<Item = &'arg str>>(count: usize, arg: &str, argv: &mut I) -> Result<()> {
    for _ in 0..count {
        required_value(argv, arg)?;
    }
    Ok(())
}

pub fn take<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    common: &mut CommonState<'_>,
    macho: &mut MachoArgs,
) -> Result<bool> {
    if bald_args_macho_switches::take(arg, argv, macho, &mut common.icf, &mut common.deferred_print)? {
        if matches!(arg, "--call-graph-profile-sort" | "--no-call-graph-profile-sort") {
            common.orders.explicit_call_graph = !macho.no_call_graph_profile_sort;
        }
        return Ok(true);
    }
    match arg {
        // ld64 replaces the current output kind with these options.
        "-dylib" => output(common, macho, "-dylib"),
        "--dylib" => output(common, macho, "--dylib"),
        "-bundle" => output(common, macho, "-bundle"),
        "-execute" => output(common, macho, "-execute"),
        "-install_name" | "--install_name" | "-dylib_install_name" | "-dylinker_install_name" => {
            common.args.soname = Some(required_value(argv, arg)?.to_owned());
        }
        // Select the Mach-O target and the slice of universal inputs.
        "-arch" => {
            let name = required_value(argv, arg)?;
            let Some(arch) = TargetArch::parse(name) else {
                bail!("missing or unsupported -arch {name}");
            };
            macho.arch = Some(arch);
            macho.ld64_syntax = true;
        }
        "-platform_version" => {
            macho.ld64_syntax = true;
            // clang's Mach-O driver passes: -platform_version <plat> <min> <sdk>
            let platform = parse_macho_platform(required_value(argv, arg)?)?;
            let minos = parse_deployment_version(required_value(argv, arg)?)
                .map_err(|e| context_literal(e, "-platform_version minimum"))?;
            let sdk = parse_deployment_version(required_value(argv, arg)?)
                .map_err(|e| context_literal(e, "-platform_version SDK"))?;
            macho.set_platform_version((platform, minos, sdk))?;
        }
        "-syslibroot" => macho.syslibroot.push(PathBuf::from(required_value(argv, arg)?)),
        // Driver defaults that bald already follows. Imports are bound at
        // load time, none lazily. ld64.lld consumes `-lto_library` without
        // loading it.
        "-dynamic" | "-bind_at_load" => {}
        "-lto_library" => {
            required_value(argv, arg)?;
        }
        "-add_ast_path" => macho.ast_paths.push(required_value(argv, arg)?.to_owned()),
        // -alias <symbol> <alias>: a second external name for the same
        // address.
        "-alias" => {
            let real = required_value(argv, arg)?;
            let alias = required_value(argv, arg)?;
            macho.aliases.push((real.to_owned(), alias.to_owned()));
        }
        "-rpath" | "--rpath" => common.args.rpath.push(required_value(argv, arg)?.to_owned()),
        // One name at a time, the same lists as the `_list` files.
        "-exported_symbol" => {
            let name = required_value(argv, arg)?;
            if macho.no_exported_symbols {
                bail!("cannot use both -exported_symbol* and -no_exported_symbols");
            }
            add_pattern(&mut macho.exported_symbols, name.as_bytes())?;
        }
        "-unexported_symbol" => add_pattern(&mut macho.unexported_symbols, required_value(argv, arg)?.as_bytes())?,
        // Only version 2 exists on 64-bit targets; nothing to choose.
        "-objc_abi_version" => {
            let version = required_value(argv, arg)?;
            if version != "2" {
                bail!("-objc_abi_version {version}: only version 2 exists for 64-bit targets");
            }
        }
        // Room reserved after the load commands, so install_name_tool can
        // rewrite an install name to a longer path in place.
        "-headerpad" => macho.headerpad = Some(hex_size(arg, required_value(argv, arg)?)?),
        "-stack_size" => macho.stack_size = Some(hex_size(arg, required_value(argv, arg)?)?),
        "-U" => macho.dynamic_lookup.push(required_value(argv, arg)?.to_owned()),
        "-bundle_loader" => macho.bundle_loader = Some(PathBuf::from(required_value(argv, arg)?)),
        // Names this image for a dylib's -allowable_client list, which Bald,
        // like lld, does not enforce.
        "-client_name" => macho.client_name = Some(required_value(argv, arg)?.to_owned()),
        "-function_starts" => macho.no_function_starts = Some(false),
        "-data_in_code_info" => macho.no_data_in_code = Some(false),
        // Obsolete in ld64; in lld it undoes -all_load.
        "-noall_load" => macho.all_load = false,
        "-Z" => macho.no_default_search = true,
        "-export_dynamic" => macho.export_dynamic = true,
        "-no_implicit_dylibs" => macho.no_implicit_dylibs = true,
        "-force_load_swift_libs" => macho.force_load_swift_libs = true,
        _ => {
            if let Some(platform) = version_min_platform(arg) {
                // The pre-LC_BUILD_VERSION spellings of the deployment target,
                // which clang's Darwin driver passes when it does not know the
                // linker takes -platform_version, as on non-Apple hosts. With no
                // -sdk_version given, ld64 records the minimum as the SDK too.
                macho.ld64_syntax = true;
                let minos =
                    parse_deployment_version(required_value(argv, arg)?).map_err(|e| context(e, arg.to_owned()))?;
                macho.set_legacy_version(platform, minos)?;
                return Ok(true);
            }
            if let Some((count, why)) = option_policy::ignored(arg) {
                leave_out(count, arg, argv)?;
                macho.warnings.push(format!("option {arg} is ignored by bald: {why}"));
                return Ok(true);
            }
            return Ok(macho.negatable_refusals.take(arg, macho.ld64_syntax) || optimize(arg, common, macho));
        }
    }
    Ok(true)
}

fn output(common: &mut CommonState<'_>, macho: &mut MachoArgs, option: &'static str) {
    let program = option == "-execute";
    macho.output_option = Some(option);
    common.mode.set_macho_output(!program);
    macho.bundle = option == "-bundle";
    macho.static_executable &= program;
}

/// clang 21 passes its own level on (`-Os`, `-Oz`, `-Ofast`, `-Og`). Apple's
/// ld takes any spelling, and every one but `-O0` deduplicates.
fn optimize(arg: &str, common: &CommonState<'_>, macho: &mut MachoArgs) -> bool {
    let Some(level) = arg.strip_prefix("-O") else { return false };
    if let [digit @ b'0'..=b'9'] = level.as_bytes() {
        macho.optimize = *digit - b'0';
        return true;
    }
    // A bare `-O` has no value there, but ld64.lld reads one, which the shared handler does.
    if level.is_empty() && common.lld_macho || arg == "-ObjC" || !macho.uses_macho_options() {
        return false;
    }
    macho.optimize = 1;
    true
}

pub(crate) fn add_pattern(list: &mut Option<Vec<BytePattern>>, name: &[u8]) -> Result<()> {
    let pattern = parse_pattern(name.to_vec())?;
    list.get_or_insert_default().push(pattern);
    Ok(())
}

fn parse_pattern(bytes: Vec<u8>) -> Result<BytePattern> {
    BytePattern::parse(bytes).map_err(|error| anyhow!("invalid symbol-name pattern: {error}"))
}

/// The `LC_BUILD_VERSION` platform a `-<platform>_version_min` option
/// names, with ld64's older aliases.
fn version_min_platform(option: &str) -> Option<u32> {
    Some(match option {
        "-macos_version_min" | "-macosx_version_min" => 1,
        "-ios_version_min" | "-iphoneos_version_min" => 2,
        "-tvos_version_min" => 3,
        "-watchos_version_min" => 4,
        "-bridgeos_version_min" => 5,
        "-maccatalyst_version_min" | "-iosmac_version_min" | "-uikitformac_version_min" => 6,
        "-ios_simulator_version_min" => 7,
        "-tvos_simulator_version_min" => 8,
        "-watchos_simulator_version_min" => 9,
        "-driverkit_version_min" => 10,
        _ => return None,
    })
}

/// The value of a hexadecimal digit.
fn nibble(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        _ => None,
    }
}

/// The value of hexadecimal digits, if there are any and 64 bits hold it.
fn hexadecimal(digits: &[u8]) -> Option<u64> {
    if digits.is_empty() {
        return None;
    }
    let mut value = 0u64;
    let mut at = 0;
    while at < digits.len() {
        let digit = nibble(digits[at])?;
        if value >> 60 != 0 {
            return None;
        }
        value = value << 4 | u64::from(digit);
        at += 1;
    }
    Some(value)
}

/// ld64 reads sizes as hexadecimal, with or without an 0x prefix.
fn size(option: &str, value: &str) -> Option<u64> {
    let digits = match value.strip_prefix("0x") {
        Some(digits) => digits,
        None => value.strip_prefix("0X").unwrap_or(value),
    };
    if option == "-stack_size" {
        // Keep its existing grammar: LLD does not implement it.
        return hexadecimal(digits.strip_prefix('+').unwrap_or(digits).as_bytes());
    }
    if !matches!(option, "-headerpad" | "-pagezero_size") {
        return hexadecimal(digits.as_bytes());
    }
    // LLD strips the radix prefix before reading these two options as signed
    // 64-bit integers. Preserve their bit patterns for checked layout arithmetic;
    // in particular, negative zero is an ordinary zero-sized request.
    if let Some(digits) = digits.strip_prefix('-') {
        let size = hexadecimal(digits.as_bytes())?;
        return if size <= 1 << 63 { Some(size.wrapping_neg()) } else { None };
    }
    let size = hexadecimal(digits.as_bytes())?;
    if size >> 63 == 0 { Some(size) } else { None }
}

pub fn hex_size(option: &str, value: &str) -> Result<u64> {
    size(option, value).ok_or_else(|| anyhow!("{option} {value}: not a hexadecimal size"))
}
