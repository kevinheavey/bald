use crate::Symbolic;
use crate::{Driver, Error, Error::Unsupported, HashStyle, Icf, State};
use std::ffi::OsString;
use std::path::Path;

pub(crate) fn driver(argv: &[OsString]) -> Result<(Driver, &[OsString]), Error> {
    let Some((program, args)) = argv.split_first() else { return Err(Unsupported("missing driver".into())) };
    let name = Path::new(program).file_name().and_then(|v| v.to_str());
    let driver = match name {
        Some("bald" | "bald-elf") if args.first().is_some_and(|s| s == "--flavor") => {
            let driver = match args.get(1).and_then(|s| s.to_str()) {
                Some("ld.bfd") => Driver::Gnu,
                Some("ld.lld") => Driver::Lld,
                _ => return Err(Unsupported("expected ELF driver after --flavor".into())),
            };
            return Ok((driver, &args[2..]));
        }
        Some("ld.bfd" | "x86_64-linux-gnu-ld.bfd") => Driver::Gnu,
        Some("bald" | "bald-elf" | "ld" | "ld.lld" | "x86_64-linux-gnu-ld" | "x86_64-linux-gnu-ld.lld") => Driver::Lld,
        _ => return Err(Unsupported(format!("unknown linker personality {program:?}"))),
    };
    Ok((driver, args))
}

pub(crate) struct Operand<'a> {
    pub name: &'a str,
    pub library: bool,
    pub state: State,
    pub group: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Flags<'a> {
    pub symbols: bald_validate_paths::symbols::Rules,
    pub layout: Option<&'a str>,
    pub placement: bald_validate_paths::placement::Placement,
    pub nostdlib: bool,
    pub chroot: Option<&'a str>,
    pub sysroot: Option<&'a str>,
    pub directories: Vec<&'a str>,
    pub operands: Vec<Operand<'a>>,
    pub output: Option<&'a str>,
    pub entry: Option<&'a str>,
    pub gc_sections: bool,
    pub stripped: bool,
    pub emit_relocs: bool,
    pub relocatable: bool,
    pub icf: Option<Icf>,
    pub keep_unique: Vec<String>,
    pub incremental: Option<bool>,
    pub build_id: bald_validate_build_id::BuildId,
    pub pie: bool,
    pub shared: bool,
    pub symbolic: Option<Symbolic>,
    pub hash_style: Option<HashStyle>,
    pub rpath: Vec<&'a str>,
    pub legacy_rpath: bool,
    pub relr: bool,
    pub execstack: Option<bool>,
    pub eh_frame_hdr: bool,
    pub interpreter: Option<&'a str>,
    pub soname: Option<&'a str>,
    pub version_script: Option<&'a str>,
    pub unchecked: Vec<String>,
}

// No abbreviation, arbitrary option clusters, or plugin options. Unknown
// switches can change the set of inputs or the meaning of the whole link.
pub(crate) fn parse(driver: Driver, words: &[String]) -> Result<Flags<'_>, Error> {
    let mut flags = Flags::default();
    let gnu = driver == Driver::Gnu;
    let mut hash = None;
    let mut base = None;
    let mut stack = Vec::new();
    let mut state = State::default();
    let mut groups = Vec::new();
    let mut no_interpreter = false;
    let mut args = words.iter().map(String::as_str).enumerate();
    while let Some((pos, arg)) = args.next() {
        let mut next = || {
            args.next()
                .map(|(_, v)| v)
                .filter(|v| !v.starts_with('-'))
                .ok_or_else(|| Unsupported(format!("expected operand after {arg}")))
        };
        let joined = arg.split_once('=');
        match arg {
            _ if let (
                opt @ ("-Ttext" | "--Ttext" | "-Tdata" | "--Tdata" | "-Tbss" | "--Tbss" | "--section-start"
                | "-section-start"),
                value,
            ) = joined.map_or((arg, None), |(o, v)| (o, Some(v))) =>
            {
                flags.placement.start(opt, value.map_or_else(next, Ok)?).map_err(Unsupported)?;
            }
            "-r" | "--relocatable" => flags.relocatable = true,
            "-u" | "--undefined" => flags.symbols.force(next()?, false)?,
            "--require-defined" if gnu => flags.symbols.force(next()?, true)?,
            _ if gnu && let Some(n) = arg.strip_prefix("--require-defined=") => flags.symbols.force(n, true)?,
            _ if let Some(n) = arg.strip_prefix("--undefined=") => flags.symbols.force(n, false)?,
            "--wrap" => flags.symbols.wrap(next()?)?,
            _ if let Some(n) = arg.strip_prefix("--wrap=") => flags.symbols.wrap(n)?,
            "--no-undefined" => flags.symbols.no_undefined = true,
            "-T" | "--script" if flags.layout.is_none() => flags.layout = Some(next()?),
            _ if flags.layout.is_none()
                && let Some(name) = arg.strip_prefix("--script=") =>
            {
                flags.layout = Some(name)
            }
            "--warn-common" => {}
            "--discard-all" | "-x" => flags.placement.discard_all = true,
            "--defsym" => flags.placement.defsym(next()?)?,
            _ if let Some(value) = arg.strip_prefix("--defsym=") => flags.placement.defsym(value)?,
            "-Bsymbolic" => flags.symbolic = Some(Symbolic::All),
            "-Bsymbolic-functions" => flags.symbolic = Some(Symbolic::Functions),
            "-static" | "--static" | "-Bstatic" => state.static_only = true,
            "-Bdynamic" => state.static_only = false,
            "--as-needed" | "--no-as-needed" => state.as_needed = arg == "--as-needed",
            "--whole-archive" | "--no-whole-archive" => state.whole_archive = arg == "--whole-archive",
            "--push-state" => stack.push(state),
            "--pop-state" => state = stack.pop().ok_or_else(|| Unsupported("unmatched --pop-state".into()))?,
            // Nested GNU groups belong to the outermost rescan range.
            "--start-group" | "-(" if gnu || groups.is_empty() => groups.push(pos),
            "--end-group" | "-)" => {
                groups.pop().ok_or_else(|| Unsupported("unmatched --end-group".into()))?;
            }
            "--chroot" | "-chroot" => flags.chroot = Some(next()?),
            _ if let Some(("--chroot" | "-chroot", value)) = joined => flags.chroot = Some(value),
            "--sysroot" => flags.sysroot = Some(next()?),
            _ if let Some(value) = arg.strip_prefix("--sysroot=") => flags.sysroot = Some(value),
            "-L" | "--library-path" => flags.directories.push(next()?),
            _ if let Some(dir) = arg.strip_prefix("-L").or_else(|| arg.strip_prefix("--library-path=")) => {
                flags.directories.push(dir)
            }
            "-o" | "--output" => flags.output = Some(next()?),
            _ if let Some(value) = arg.strip_prefix("--output=") => flags.output = Some(value),
            "-e" | "--entry" => flags.entry = Some(next()?),
            _ if let Some(value) = arg.strip_prefix("--entry=") => flags.entry = Some(value),
            "--gc-sections" | "--no-gc-sections" => flags.gc_sections = arg == "--gc-sections",
            "--emit-relocs" | "-q" => flags.emit_relocs = true,
            "--icf=safe" if flags.icf.is_none() => flags.icf = Some(Icf::Safe),
            "--icf=all" if flags.icf.is_none() => flags.icf = Some(Icf::All),
            _ if let Some(("--keep-unique", name)) = joined
                && !name.is_empty() =>
            {
                flags.keep_unique.push(name.into())
            }
            "-s" | "--strip-all" => flags.stripped = true,
            "--incremental" | "--no-incremental" => flags.incremental = Some(arg == "--incremental"),
            "--build-id" => flags.build_id = "sha1".parse().map_err(Unsupported)?,
            _ if let Some(("--build-id", style)) = joined => flags.build_id = style.parse().map_err(Unsupported)?,
            "--no-build-id" if gnu => flags.build_id = Default::default(),
            // GNU selects one mode. LLD checks shared against the final PIE setting.
            "-pie" | "--pie" => (flags.pie, flags.shared) = (true, !gnu && flags.shared),
            "-no-pie" | "--no-pie" => (flags.pie, flags.shared) = (false, !gnu && flags.shared),
            "-nopie" | "--nopie" if gnu => (flags.pie, flags.shared) = (false, false),
            "-shared" | "--shared" => (flags.pie, flags.shared) = (!gnu && flags.pie, true),
            "-h" | "-soname" | "--soname" => flags.soname = Some(next()?),
            _ if let Some(("--soname" | "-soname", name)) = joined => flags.soname = Some(name),
            "--version-script" if flags.version_script.is_none() => flags.version_script = Some(next()?),
            _ if let Some(("--version-script", v)) = joined
                && flags.version_script.is_none() =>
            {
                flags.version_script = Some(v)
            }
            "--enable-new-dtags" => flags.legacy_rpath = false,
            "--disable-new-dtags" => flags.legacy_rpath = true,
            "-rpath" | "--rpath" => flags.rpath.push(next()?),
            _ if let Some(("-rpath" | "--rpath", value)) = joined => flags.rpath.push(value),
            // Only GNU searches for indirect DT_NEEDED libraries. LLD never adds this path to the runtime string.
            "-rpath-link" | "--rpath-link" if !gnu => {
                next()?;
            }
            _ if !gnu && matches!(joined, Some(("-rpath-link" | "--rpath-link", _))) => {}
            // GNU diagnoses each occurrence. LLD reads the final value
            // after complete argument expansion, including response files.
            _ if let Some(value) = arg.strip_prefix("--hash-style=") => {
                if gnu {
                    hash_style(value)?;
                }
                hash = Some(value);
            }
            _ if let Some(value) = arg.strip_prefix("--image-base=") => {
                if gnu {
                    flags.placement.base(value)?;
                }
                base = Some(value);
            }
            "--pack-dyn-relocs=relr" => flags.relr = true,
            "-z" => match next()? {
                "defs" => flags.symbols.no_undefined = true,
                "nodynamic-undefined-weak" => flags.symbols.dynamic_weak = Some(false),
                "dynamic-undefined-weak" => flags.symbols.dynamic_weak = Some(true),
                "retpolineplt" => flags.symbols.retpoline = true,
                "separate-code" => flags.placement.separate_code = true,
                "pack-relative-relocs" => flags.relr = true,
                opt @ ("execstack" | "noexecstack") => flags.execstack = Some(opt == "execstack"),
                opt @ ("relro" | "now" | "lazy" | "text" | "nocopyreloc") => flags.unchecked.push(format!("-z {opt}")),
                opt => return Err(Unsupported(format!("linker option -z {opt}"))),
            },
            "-dynamic-linker" | "--dynamic-linker" => flags.interpreter = Some(next()?),
            _ if let Some(("-dynamic-linker" | "--dynamic-linker", name)) = joined => flags.interpreter = Some(name),
            "--no-dynamic-linker" => no_interpreter = true,
            "--eh-frame-hdr" | "--no-eh-frame-hdr" => flags.eh_frame_hdr = arg == "--eh-frame-hdr",
            "-export-dynamic" => flags.unchecked.push("--export-dynamic".into()),
            "-E" | "--export-dynamic" | "--no-export-dynamic" => flags.unchecked.push(arg.to_owned()),
            // Exact names only. Preserve the frozen flag list for old captures.
            _ if let Some(name) = arg.strip_prefix("--export-dynamic-symbol=")
                && !name.is_empty()
                && name.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric()) =>
            {
                flags.unchecked.push(arg.to_owned())
            }
            "--no-undefined-version" | "--strip-debug" | "-O1" | "--relax" | "--no-relax" | crate::ZLIB => {
                flags.unchecked.push(arg.into())
            }
            "-m" if next()? == "elf_x86_64" => {}
            "-nostdlib" => flags.nostdlib = true,
            "--no-fork" | "--threads=1" | "--stats" | "--fatal-warnings" | "--color-diagnostics" => {}
            // Layout is checked by contribution, without prescribing a function order.
            "--no-call-graph-profile-sort" if !gnu => {}
            "--undefined-version" if !gnu => flags.unchecked.push(arg.into()),
            _ => {
                let (name, library) = match arg {
                    "-l" | "--library" => (next()?, true),
                    // Some single-dash long options collide with -lNAME.
                    _ if arg.starts_with("-library") || arg.starts_with("-lto-") => {
                        return Err(Unsupported(format!("ambiguous option {arg}")));
                    }
                    _ if let Some(name) = arg.strip_prefix("-l").or_else(|| arg.strip_prefix("--library=")) => {
                        (name, true)
                    }
                    _ if arg.starts_with('-') => return Err(Unsupported(format!("linker option {arg}"))),
                    _ => (arg, false),
                };
                flags.operands.push(Operand { name, library, state, group: groups.first().copied() });
            }
        }
    }
    flags.hash_style = hash.map(hash_style).transpose()?;
    if let Some(value) = base {
        flags.placement.base(value)?;
    }
    if flags.symbolic.is_some() && (!flags.shared || flags.relocatable) {
        return Err(Unsupported("symbolic binding requires a shared library".into()));
    }
    if !stack.is_empty() || !groups.is_empty() {
        return Err(Unsupported("unclosed group or input state".into()));
    }
    if flags.interpreter == Some("") || flags.interpreter.is_some() && no_interpreter {
        return Err(Unsupported("empty or conflicting dynamic linker option".into()));
    }
    if !flags.shared && (flags.soname.is_some() || flags.version_script.is_some() && (gnu || !flags.pie)) {
        return Err(Unsupported("expected a shared link or an LLD PIE export script".into()));
    }
    if flags.soname == Some("")
        || flags.version_script == Some("")
        || flags.directories.contains(&"")
        || flags.output == Some("")
        || flags.entry == Some("")
    {
        return Err(Unsupported("empty option value".into()));
    }
    if flags.operands.is_empty() {
        return Err(Unsupported("expected at least one link input".into()));
    }
    if flags.pie && flags.shared {
        return Err(Unsupported("LLD shared output with PIE enabled".into()));
    }
    if flags.relr && !flags.pie && !flags.shared {
        return Err(Unsupported("RELR outside PIE or shared link".into()));
    }
    // Partial links search static libraries even when -r follows -l.
    if flags.relocatable {
        for op in &mut flags.operands {
            op.state.static_only = true;
        }
    }
    Ok(flags)
}

fn hash_style(value: &str) -> Result<HashStyle, Error> {
    match value {
        "gnu" => Ok(HashStyle::Gnu),
        "sysv" => Ok(HashStyle::Sysv),
        "both" => Ok(HashStyle::Both),
        _ => Err(Unsupported(format!("linker option --hash-style={value}"))),
    }
}
