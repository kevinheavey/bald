//! Options whose names GNU linkers also spell with one dash (`-build-id`, `-start-lib`, `-reproduce`, ...) are taken with a dash only when Bald runs
//! as `lld-link`; otherwise a dash leaves them to the GNU parser.
use anyhow::{Result, bail};
use bald_args_common::{Input, InputKind};
use bald_args_diagnostics::Diagnostics;
use bald_args_pe_compat::joined_path;
use bald_args_state::ParseState;
use bald_error::implementation::{literal, message as msg};
use bald_pe_write_types::characteristics::ExtendedFlag;
use std::path::PathBuf;
/// What `handle` learnt that only the end of the command line can apply.
#[derive(Default)]
pub struct Pending {
    in_lib: bool,
    pub(crate) win_sysroot: Option<String>,
    pub(crate) vc_tools_dir: Option<String>,
    pub(crate) vc_tools_version: Option<String>,
    pub(crate) win_sdk_dir: Option<String>,
    pub(crate) win_sdk_version: Option<String>,
    pub(crate) dia_sdk_dir: Option<String>,
    /// /winsysroot followed the last /diasdkdir.
    pub(crate) dia_from_sysroot: bool,
    /// A /reproduce, which wins over any /linkrepro.
    pub(crate) reproduce: bool,
    pub(crate) link_repro: Option<PathBuf>,
}
pub fn handle(
    arg: &str,
    state: &mut ParseState<'_>,
    diagnostics: &Diagnostics,
    pending: &mut Pending,
    program_is_lld_link: bool,
) -> Result<bool> {
    let slash = arg.starts_with('/');
    if !slash && !(arg.starts_with('-') && !arg.starts_with("--") && program_is_lld_link) {
        return Ok(false);
    }
    let (key, value) = arg[1..].split_once(':').map_or((&arg[1..], None), |(k, v)| (k, Some(v)));
    let lower = key.to_ascii_lowercase();
    let value_lower = value.map(str::to_ascii_lowercase);
    if value == Some("") && bald_args_pe_compat::empty_joined(key, state) {
        return Ok(true);
    }
    let required =
        || -> Result<&str> { value.filter(|s| !s.is_empty()).ok_or_else(|| msg(format!("{arg} requires a value"))) };
    let no_value = || -> Result<()> {
        if value.is_some() {
            return Err(msg(format!("unexpected value for {arg}")));
        }
        Ok(())
    };
    // `/FLAG` or `/FLAG:NO`, as lld-link's boolean options take them.
    let flag = || -> Result<bool> {
        match value_lower.as_deref() {
            None => Ok(true),
            Some("no") => Ok(false),
            Some(_) => Err(msg(format!("{arg}: expected {} or {}:NO", &arg[..1 + key.len()], &arg[..1 + key.len()]))),
        }
    };
    let pe = &mut state.pe;
    match lower.as_str() {
        "tsaware" => pe.terminal_server_aware = Some(flag()?),
        "highentropyva" => pe.header.high_entropy_va = flag()?,
        "allowbind" => pe.header.allow_bind = flag()?,
        "allowisolation" => pe.header.allow_isolation = flag()?,
        "appcontainer" => pe.header.app_container = flag()?,
        "integritycheck" => pe.header.integrity_check = flag()?,
        "swaprun" => {
            let list = value.ok_or_else(|| msg(format!("{arg} requires a value")))?;
            for kind in list.split(',') {
                match kind {
                    key if key.eq_ignore_ascii_case("cd") => pe.swaprun_cd = true,
                    key if key.eq_ignore_ascii_case("net") => pe.swaprun_net = true,
                    "" => return Err(literal("/swaprun: missing argument")),
                    other => return Err(msg(format!("/swaprun: invalid argument: {other}"))),
                }
            }
        }
        "driver" => {
            pe.driver = true;
            match value_lower.as_deref() {
                None => {}
                Some("wdm") => pe.driver_wdm = true,
                Some("uponly") => pe.driver_uponly = true,
                Some("uponly,wdm" | "wdm,uponly") => {
                    pe.driver_wdm = true;
                    pe.driver_uponly = true;
                }
                Some(_) => bail!("{arg}: expected /DRIVER, /DRIVER:WDM or /DRIVER:UPONLY"),
            }
        }
        "release" => {
            no_value()?;
            pe.release = true;
        }
        "brepro" => {
            no_value()?;
            pe.repro = true;
            pe.timestamp = 0;
            pe.timestamp_explicit = true;
        }
        "functionpadmin" => {
            if let Err(text) = bald_args_pe_values::set_function_padding(&mut pe.function_pad_min, value) {
                return Err(msg(format!("/functionpadmin: invalid argument: {text}")));
            }
        }
        "dependentloadflag" => {
            let Some(text) = value.filter(|s| !s.is_empty()) else {
                return Err(literal("/dependentloadflag: no argument specified"));
            };
            let parsed = bald_args_pe_values::number(text).ok().and_then(|n| u16::try_from(n).ok());
            match parsed {
                Some(n) => pe.dependent_load_flags = std::num::NonZeroU16::new(n),
                None => return Err(msg(format!("/dependentloadflag: invalid argument: {text}"))),
            }
        }
        "hotpatchcompatible" => pe.ex_dll_characteristics.set(ExtendedFlag::HotpatchCompatible, flag()?),
        "cetcompatstrict" => pe.ex_dll_characteristics.set(ExtendedFlag::CetCompatStrict, flag()?),
        "cetipvalidationrelaxed" => pe.ex_dll_characteristics.set(ExtendedFlag::CetIpValidationRelaxed, flag()?),
        "cetdynamicapisinproc" => pe.ex_dll_characteristics.set(ExtendedFlag::CetDynamicApisInProc, flag()?),
        // lld-link writes no Rich header either way.
        "emittoolversioninfo" => {
            flag()?;
        }
        "force" => match value_lower.as_deref() {
            None => {
                pe.force_unresolved = true;
                pe.force_multiple = true;
                pe.force_multiple_res = true;
            }
            Some("unresolved") => pe.force_unresolved = true,
            Some("multiple") => pe.force_multiple = true,
            Some("multipleres") => pe.force_multiple_res = true,
            Some(_) => bail!("{arg}: expected /FORCE, /FORCE:UNRESOLVED, /FORCE:MULTIPLE or /FORCE:MULTIPLERES"),
        },
        "wholearchive" => match value {
            None => pe.whole_archive_all = true,
            Some("") => return Err(msg(format!("{arg} requires a value"))),
            Some(path) => state.input.inputs.push(Input {
                kind: InputKind::File(path.to_owned().into()),
                direct: true,
                script_applied: false,
                as_needed: false,
                copy_needed: false,
                weak: false,
                whole_archive: true,
                link_static: false,
                binary: false,
                lazy: pending.in_lib,
                group: 0,
            }),
        },
        "order" => {
            let value = required()?;
            let Some(path) = value.strip_prefix('@') else {
                return Err(literal("malformed /order option: '@' missing"));
            };
            state.common.args.aux_files.push(path.into());
            let root = state.common.args.chroot.as_deref();
            let text = std::fs::read(bald_chroot::resolve(root, path.as_ref()))
                .map_err(|error| msg(format!("could not open {path}: {error}")))?;
            state.common.aux_hash = state.common.aux_hash.rotate_left(5)
                ^ text.iter().fold(0xcbf2_9ce4_8422_2325u64, |hash, &byte| {
                    (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
                });
            state.pe.order = text
                .split(|&byte| byte == b'\n')
                .map(bald_args_pe_values::trim_order_record)
                // As lld's `args::getLines`: a line starting `#` is a comment.
                .filter(|line| !line.is_empty() && !line.starts_with(b"#"))
                .map(bstr::BString::from)
                .collect();
        }
        "noimplib" => {
            no_value()?;
            pe.no_implib = true;
        }
        "time" => {
            no_value()?;
            state.common.args.stats = true;
        }
        "threads" => {
            let text = value.unwrap_or("");
            // lld-link reads the count into a 32-bit unsigned.
            match bald_args_spelling::numbers::llvm_unsigned(text, 0).and_then(|n| u32::try_from(n).ok()) {
                Some(n) if n > 0 => state.common.threads = bald_args_threads::Threads::count(n as usize),
                _ => bail!("/threads: expected a positive integer, but got '{text}'"),
            }
        }
        "start-lib" => {
            no_value()?;
            if pending.in_lib {
                return Err(msg(format!("nested {arg}")));
            }
            pending.in_lib = true;
            state.input.groups.set_coff_lazy::<true>();
        }
        "end-lib" => {
            no_value()?;
            if !pending.in_lib {
                return Err(msg(format!("stray {arg}")));
            }
            pending.in_lib = false;
            state.input.groups.set_coff_lazy::<false>();
        }
        "aligncomm" => {
            let value = required()?;
            let valid = value
                .split_once(',')
                .is_some_and(|(name, align)| !name.is_empty() && bald_args_pe_values::number(align).is_ok());
            if !valid {
                return Err(msg(format!("/aligncomm: invalid argument: {value}")));
            }
            pe.directives.push(format!("/aligncomm:{value}"));
        }
        // lld-link parses the list but writes nothing for it.
        "debugtype" => {
            for kind in required()?.split(',').filter(|kind| !kind.is_empty()) {
                if !matches!(kind.to_ascii_lowercase().as_str(), "cv" | "pdata" | "fixup") {
                    diagnostics.warn(format_args!("/debugtype: unknown option '{kind}'"));
                }
            }
        }
        "pdbstripped" => state.pe.pdb_stripped = Some(required()?.into()),
        "nodbgdirmerge" => {
            no_value()?;
            pe.no_dbg_dir_merge = true;
        }
        "exclude-symbols" => {
            pe.excluded_symbols.extend(required()?.split(',').filter(|name| !name.is_empty()).map(str::to_owned))
        }
        "includeoptional" => pe.include_optional.push(required()?.to_owned()),
        "includeglob" => pe.include_glob.push(required()?.to_owned()),
        "discard-section" => pe.discard_sections.push(required()?.to_owned()),
        "winsysroot" => {
            pending.win_sysroot = joined_path(value, arg)?;
            pending.dia_from_sysroot = true;
        }
        "vctoolsdir" => pending.vc_tools_dir = joined_path(value, arg)?,
        "vctoolsversion" => pending.vc_tools_version = joined_path(value, arg)?,
        "winsdkdir" => pending.win_sdk_dir = joined_path(value, arg)?,
        "winsdkversion" => pending.win_sdk_version = joined_path(value, arg)?,
        "diasdkdir" => {
            pending.dia_sdk_dir = joined_path(value, arg)?;
            pending.dia_from_sysroot = false;
        }
        "reproduce" => {
            state.common.args.reproduce = Some(PathBuf::from(required()?));
            pending.reproduce = true;
        }
        // An empty directory is the working directory's repro.tar.
        "linkrepro" => pending.link_repro = Some(value.ok_or_else(|| msg(format!("{arg} requires a value")))?.into()),
        "linkreprofullpathrsp" => pe.full_path_rsp = Some(PathBuf::from(required()?)),
        "build-id" => pe.build_id = flag()?,
        "lldltocache" => pe.lto_cache = Some(PathBuf::from(required()?)),
        "lldemit" => {
            let kind = required()?;
            let tuning = &mut pe.lto_tuning;
            (tuning.emit_llvm, tuning.emit_asm) = match kind {
                "obj" => (false, false),
                "llvm" => (true, false),
                "asm" => (false, true),
                _ => return Err(msg(format!("/lldemit: unknown option: {kind}"))),
            };
        }
        "vfsoverlay" => pe.vfs_overlay = Some(PathBuf::from(required()?)),
        "lldsavetemps" => bald_args_pe_compat::save_temps(value, pe)?,
        "dwodir" => pe.lto_tuning.dwo_dir = Some(PathBuf::from(required()?)),
        "stub" => pe.stub = Some(PathBuf::from(required()?)),
        "pdbstream" => {
            let (name, file) = required()?.split_once('=').unwrap_or((required()?, ""));
            pe.pdb_streams.retain(|(existing, _)| existing != name);
            pe.pdb_streams.push((name.to_owned(), PathBuf::from(file)));
        }
        "print-symbol-order" => pe.print_symbol_order = Some(PathBuf::from(required()?)),
        "sectionlayout" => {
            let path = required()?;
            pe.section_layout = Some(PathBuf::from(path.strip_prefix('@').unwrap_or(path)));
        }
        "print-search-paths" => {
            no_value()?;
            pe.print_search_paths = true;
        }
        "ltcg" if matches!(value_lower.as_deref(), None | Some("incremental" | "off")) => {
            pe.msvc_incremental_codegen = value_lower.as_deref() == Some("incremental");
            if pe.msvc_ltcg.is_none() {
                pe.msvc_c2 = value_lower.as_deref() != Some("off");
            }
        }
        "lldltocachepolicy" => {
            let Some(policy) = value else {
                return Err(msg(format!("{arg} requires a value")));
            };
            bald_args_pe_compat::cache_policy(policy)?;
            pe.lto_tuning.cache_policy = Some(policy.to_owned());
        }
        "lto-pgo-warn-mismatch" => {
            let disabled = value_lower.as_deref() == Some("no");
            if !disabled {
                no_value()?;
            }
            let options = &mut state.common.args.llvm_options;
            options.retain(|option| option != "-no-pgo-warn-mismatch");
            if disabled {
                options.push("-no-pgo-warn-mismatch".into());
            }
        }
        // The default-library stream reads both from the command-line directives.
        "inferasanlibs" if value_lower.as_deref() == Some("no") => pe.directives.push("/inferasanlibs:no".into()),
        "fat-lto-objects" => pe.fat_lto_objects = flag()?,
        "defarm64native" => {
            required()?;
        }
        "arm64xsameaddress" => {
            value.ok_or_else(|| msg(format!("{arg} requires a value")))?;
            diagnostics.warn(format_args!("{arg}: is allowed only on EC targets"));
        }
        "inferasanlibs" => {
            no_value()?;
            pe.directives.push("/inferasanlibs".into());
        }
        "link" => {
            no_value()?;
            diagnostics.warn(format_args!("ignoring /link, did you pass it multiple times?"));
        }
        _ if bald_args_pe_compat::ignored(&lower, value) => {}
        _ if bald_args_pe_compat::lto_option(&lower, value, &mut pe.lto_tuning)? => {}
        _ if bald_args_pe_compat::unsupported(lower.as_str()) => {
            return Err(msg(format!("option {} is not supported by bald", &arg[..1 + key.len()])));
        }
        _ => return Ok(false),
    }
    Ok(true)
}
