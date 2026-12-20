use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_pe_values::{boolean, number, version_pair};
use bald_args_state::ParseState;
use bald_error::implementation::message as msg;
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Syntax {
    #[default]
    Native,
    MsLink,
    LldLink,
}

pub fn handle(arg: &str, state: &mut ParseState<'_>, diagnostics: &Diagnostics, syntax: Syntax) -> Result<bool> {
    // GNU ld has no --rsp-quoting; LLVM's drivers do.
    if matches!(arg, "--rsp-quoting=windows" | "--rsp-quoting=posix") && (state.common.mode.lld() || state.pe.lld_link)
    {
        return Ok(true);
    }
    if !arg.starts_with(['/', '-']) || arg.starts_with("--") {
        return Ok(false);
    }
    let (key, value) = arg[1..].split_once(':').map_or((&arg[1..], None), |(k, v)| (k, Some(v)));
    if arg.starts_with('-')
        && value.is_none()
        && syntax == Syntax::Native
        && matches!(
            key.to_ascii_lowercase().as_str(),
            "call-graph-ordering-file"
                | "call-graph-profile-sort"
                | "delayload"
                | "demangle"
                | "dll"
                | "dynamicbase"
                | "entry"
                | "heap"
                | "lldmap"
                | "map"
                | "nxcompat"
                | "pdb"
                | "stack"
                | "subsystem"
                | "verbose"
                | "version"
        )
    {
        return Ok(false);
    }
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
    match key.to_ascii_lowercase().as_str() {
        // Only a first `/lib` selects librarian mode, which the argument
        // loader refuses; lld-link warns about and ignores any later one.
        "lib" if syntax != Syntax::Native && value.is_none() => {
            diagnostics.warn(format_args!("ignoring /lib since it's not the first argument"));
        }
        "out" => {
            let output = value.ok_or_else(|| msg(format!("{arg} requires a value")))?;
            state.common.args.output = state.input.native_argv.output(output).map_err(msg)?;
            state.common.args.output_explicit = !state.common.args.output.as_os_str().is_empty();
        }
        "entry" => {
            let name = if syntax == Syntax::LldLink && value == Some("") { "" } else { required()? };
            state.pe_entry.coff_name(name);
            state.common.args.entry.set_explicit(name);
        }
        "dll" => {
            no_value()?;
            state.common.args.pe_dll_option = Some("/dll");
            state.common.mode.set_platform_shared::<true>();
        }
        "libpath" => state.input.lib_dirs.push(required()?.into()),
        "implib" => state.pe.out_implib = Some(required()?.into()),
        "ifcmap" => state.pe.ifc_maps.push(required()?.into()),
        "ifcdebugrecords" => {
            if value.is_some_and(|value| !value.eq_ignore_ascii_case("no")) {
                return Err(msg(format!("invalid value for {arg}")));
            }
            state.pe.ifc_debug_records = value.is_none();
        }
        "pdb" => {
            state.pe.pdb = Some(value.ok_or_else(|| msg(format!("{arg} requires a value")))?.into());
        }
        // lld-link takes any value and acts only on `exports`.
        // lld-link acts only on `exports`, and with a map refuses any other value.
        "mapinfo" => {
            let info = required()?;
            if info.eq_ignore_ascii_case("exports") {
                state.pe.map_exports = true;
            } else {
                let error = msg(format!("unknown option: /mapinfo:{}", info.to_ascii_lowercase()));
                state.last_wins.defer("mapinfo", error);
            }
        }
        // A bare /map goes beside the output; an empty /map: writes none.
        "lldmap" | "map" => {
            let path = match value {
                None => Some(std::path::PathBuf::new()),
                Some("") => None,
                Some(path) => Some(path.into()),
            };
            if key.eq_ignore_ascii_case("map") {
                state.pe.map = path;
            } else {
                state.pe.lld_map = path;
            }
        }
        "pdbaltpath" => state.pe.pdb_alt_path = Some(required()?.into()),
        "pdbsourcepath" => state.pe.pdb_source_path = Some(required()?.into()),
        "pdbpagesize" => {
            let size = number(required()?)?;
            if !matches!(size, 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768) {
                return Err(msg(format!("invalid PDB page size: {size}")));
            }
            state.pe.pdb_page_size = Some(size as u32);
        }
        "machine" => {
            state.pe.machine = Some(match required()?.to_ascii_lowercase().as_str() {
                "x64" | "amd64" => 0x8664,
                "arm64" => 0xaa64,
                "arm64ec" => 0xa641,
                "x86" | "i386" => 0x14c,
                other => return Err(msg(format!("unsupported PE machine: {other}"))),
            })
        }
        "subsystem" => {
            let (name, version) = bald_args_pe_values::subsystem(required()?)?;
            state.pe.subsystem = name;
            state.pe.header.subsystem_version = version.unwrap_or((6, 0));
        }
        "osversion" => state.pe.header.os_version = version_pair(required()?)?,
        "version" => state.pe.header.image_version = version_pair(required()?)?,
        "base" => {
            state.common.args.image_base = Some(bald_args_pe_values::numbers::<false>(required()?)?.0);
        }
        "stack" | "heap" => {
            use bald_args_state::pe_sizes::SizeField;
            let field = if key.eq_ignore_ascii_case("stack") { SizeField::Stack } else { SizeField::Heap };
            let value = value.ok_or_else(|| msg(format!("{arg} requires a value")))?;
            state.pe_size_errors.set_llvm(&mut state.pe, field, bald_args_pe_values::size_pair(value));
        }
        "timestamp" | "rad_time_stamp" => {
            state.pe.timestamp = u32::try_from(number(required()?)?)?;
            state.pe.timestamp_explicit = true;
            state.pe.repro = false;
        }
        "include" | "alternatename" | "defaultlib" | "section" | "merge" | "failifmismatch" => {
            state.pe.directives.push(format!("/{}:{}", key.to_ascii_lowercase(), required()?));
        }
        // link.exe also takes /NOD for /NODEFAULTLIB.
        "nodefaultlib" | "nod" | "disallowlib" => {
            if let Some(name) = value {
                if !name.is_empty() {
                    state.pe.directives.push(format!("/nodefaultlib:{name}"));
                }
            } else {
                state.pe.no_default_libraries = true;
            }
        }
        "debug" => {
            bald_args_pe_values::debug(&mut state.pe, value, |message| diagnostics.warn(format_args!("{message}")))?
        }
        "wx" => state.common.args.fatal_warnings = boolean(value)?,
        "largeaddressaware" => state.pe.large_address_aware = Some(boolean(value)?),
        "cetcompat" => state.pe.cet_compat = boolean(value)?,
        "guard" => {
            // As lld-link (`args.getLastArg(OPT_guard)`), only the last
            // /guard: counts: each one starts again from guard off.
            state.pe.guard_cf = false;
            state.pe.guard_longjmp = false;
            state.pe.guard_ehcont = false;
            for mode in required()?.to_ascii_lowercase().split(',') {
                match mode {
                    "cf" | "longjmp" => {
                        state.pe.guard_cf = true;
                        state.pe.guard_longjmp = true;
                    }
                    "ehcont" => {
                        state.pe.guard_cf = true;
                        state.pe.guard_ehcont = true;
                    }
                    "nolongjmp" => state.pe.guard_longjmp = false,
                    "noehcont" => state.pe.guard_ehcont = false,
                    "no" => {
                        state.pe.guard_cf = false;
                        state.pe.guard_longjmp = false;
                        state.pe.guard_ehcont = false;
                    }
                    _ => return Err(msg(format!("unsupported guard mode: {arg}"))),
                }
            }
        }
        "delayload" => state.pe.delay_load.push(required()?.into()),
        "natvis" => state.pe.natvis.push(required()?.into()),
        "manifest" => {
            state.pe.manifest_explicit = true;
            match value.map(str::to_ascii_lowercase).as_deref() {
                None => {
                    state.pe.manifest_side_by_side = true;
                    state.pe.manifest_embed = false;
                }
                Some("embed") => {
                    state.pe.manifest_embed = true;
                    state.pe.manifest_side_by_side = false;
                    state.pe.manifest_id = None;
                }
                Some("no") => {
                    state.pe.manifest_embed = false;
                    state.pe.manifest_side_by_side = false;
                }
                Some(mode) if mode.starts_with("embed,id=") => {
                    let id = u16::try_from(number(&mode[9..])?)?;
                    state.pe.manifest_embed = true;
                    state.pe.manifest_side_by_side = false;
                    state.pe.manifest_id = Some(id);
                }
                _ => return Err(msg(format!("unsupported manifest output mode: {arg}"))),
            }
        }
        "manifestfile" => state.pe.manifest_file = Some(required()?.into()),
        "manifestdependency" => state.pe.manifest_dependencies.push(required()?.to_owned()),
        "manifestinput" => state.pe.manifest_inputs.push(required()?.into()),
        "manifestuac" => state
            .pe
            .set_manifest_uac(required()?)
            .map_err(|option| msg(format!("/MANIFESTUAC: invalid option {option}")))?,
        "delay" => match value.map(str::to_ascii_lowercase).as_deref() {
            Some("unload") => state.pe.delay_unload = true,
            // Delay IATs are never bound, as link.exe's /DELAY:NOBIND makes them.
            Some("nobind") => {}
            _ => return Err(msg(format!("{arg}: expected /DELAY:UNLOAD or /DELAY:NOBIND"))),
        },
        // Reported as GNU ld's --verbose is, with what lld-link adds.
        "verbose" => state.elf_link.args.verbose = true,
        "lldignoreenv" => {
            no_value()?;
            state.pe.ignore_env = true;
        }
        "noentry" => {
            no_value()?;
            state.pe_entry.omit();
        }
        "demangle" => {
            state.pe.no_demangle = match value.map(str::to_ascii_lowercase).as_deref() {
                None => false,
                Some("no") => true,
                Some(other) => return Err(msg(format!("invalid /demangle value: {other}"))),
            };
        }
        "profile" => {
            no_value()?;
            state.pe.profile = true;
        }
        "incremental" => state.elf_link.set_incremental(boolean(value)?),
        "fixed" => state.pe.fixed = boolean(value)?,
        "safeseh" => state.pe.safe_seh = Some(boolean(value)?),
        "noseh" => {
            no_value()?;
            state.pe.no_seh = true;
        }
        "nxcompat" => state.pe.header.nx_compat = boolean(value)?,
        "dynamicbase" => state.pe.dynamic_base = Some(boolean(value)?),
        "align" => {
            state.pe.note_section_alignment();
            state.pe.header.section_alignment = u32::try_from(bald_args_pe_values::numbers::<false>(required()?)?.0)?
        }
        "filealign" => {
            state.pe.header.file_alignment = u32::try_from(bald_args_pe_values::numbers::<false>(required()?)?.0)?
        }
        "call-graph-ordering-file" => {
            bald_args_parse_c::optimization::call_graph_file(required()?, &mut state.common, &mut state.optimization)?
        }
        "call-graph-profile-sort" => {
            state.optimization.args.call_graph_profile_sort = if boolean(value)? {
                bald_call_graph_types::CallGraphProfileSort::Hfsort
            } else {
                bald_call_graph_types::CallGraphProfileSort::None
            }
        }
        "nologo" => no_value()?,
        "prefetch-inputs" if value.is_none_or(|value| value.eq_ignore_ascii_case("no")) => {}
        "ignore" => {
            for warning in required()?.split(',') {
                state.pe.ignore_warning(warning);
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}
