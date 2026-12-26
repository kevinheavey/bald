//! Which files the arguments name, and with which switches in force.
//!
//! An option outside these lists is an error. It could name more files, or take the next argument.
use crate::{Driver, Error, Error::Unsupported, State};

pub(crate) struct Operand<'a> {
    pub name: &'a str,
    pub library: bool,
    pub state: State,
    pub group: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Flags<'a> {
    pub layout: Option<&'a str>,
    pub nostdlib: bool,
    pub chroot: Option<&'a str>,
    pub sysroot: Option<&'a str>,
    pub directories: Vec<&'a str>,
    pub operands: Vec<Operand<'a>>,
    pub output: Option<&'a str>,
    pub version_script: Option<&'a str>,
}

/// Options with a value, behind it or after `=`, that name no input. One dash does for two.
const VALUES: &[&str] = &[
    "--Ttext",
    "--Tdata",
    "--Tbss",
    "--section-start",
    "-u",
    "--undefined",
    "--wrap",
    "--defsym",
    "-e",
    "--entry",
    "-h",
    "--soname",
    "--rpath",
    "--dynamic-linker",
    "--compress-debug-sections",
    "--hash-style",
    "--keep-unique",
];

/// The same for options that need both dashes: `-export-dynamic-symbol` is `-e xport-dynamic-symbol`.
const DASHED: &[&str] = &["--image-base", "--export-dynamic-symbol", "--pack-dyn-relocs", "--threads"];

/// Options whose value always follows `=`.
const JOINED: &[&str] = &["--build-id", "--icf"];

/// Options without a value.
const SWITCHES: &[&str] = &[
    "--as-needed",
    "--no-as-needed",
    "--no-undefined",
    "--warn-common",
    "--discard-all",
    "-x",
    "-Bsymbolic",
    "-Bsymbolic-functions",
    "--gc-sections",
    "--no-gc-sections",
    "--emit-relocs",
    "-q",
    "-s",
    "--strip-all",
    "--strip-debug",
    "--incremental",
    "--no-incremental",
    "--build-id",
    "-pie",
    "--pie",
    "-no-pie",
    "--no-pie",
    "-shared",
    "--shared",
    "--enable-new-dtags",
    "--disable-new-dtags",
    "--no-dynamic-linker",
    "--eh-frame-hdr",
    "--no-eh-frame-hdr",
    "-export-dynamic",
    "-E",
    "--export-dynamic",
    "--no-export-dynamic",
    "--no-undefined-version",
    "-O0",
    "-O1",
    "-O2",
    "-O3",
    "--relax",
    "--no-relax",
    "--no-fork",
    "--stats",
    "--fatal-warnings",
    "--color-diagnostics",
];

pub(crate) fn parse(driver: Driver, words: &[String]) -> Result<Flags<'_>, Error> {
    let mut flags = Flags::default();
    let gnu = driver == Driver::Gnu;
    let mut stack = Vec::new();
    let mut state = State::default();
    let mut groups = Vec::new();
    let mut partial = false;
    let mut args = words.iter().map(String::as_str).enumerate();
    while let Some((pos, arg)) = args.next() {
        let (name, value) = arg.split_once('=').map_or((arg, None), |(name, value)| (name, Some(value)));
        if value.is_some() && name.len() == 2 && name.starts_with('-') && !matches!(name, "-L" | "-l") {
            return Err(Unsupported(format!("ambiguous option {arg}")));
        }
        let mut next = || {
            value
                .or_else(|| args.next().map(|(_, v)| v).filter(|v| !v.starts_with('-')))
                .filter(|v| !v.is_empty())
                .ok_or_else(|| Unsupported(format!("expected a value for {arg}")))
        };
        match arg {
            "-r" | "--relocatable" => partial = true,
            "-static" | "--static" | "-Bstatic" | "--Bstatic" => state.static_only = true,
            "-Bdynamic" | "--Bdynamic" => state.static_only = false,
            "--whole-archive" | "--no-whole-archive" => state.whole_archive = arg == "--whole-archive",
            "--push-state" => stack.push(state),
            "--pop-state" => state = stack.pop().ok_or_else(|| Unsupported("unmatched --pop-state".into()))?,
            // Nested GNU groups belong to the outermost rescan range.
            "--start-group" | "-(" if gnu || groups.is_empty() => groups.push(pos),
            "--end-group" | "-)" => {
                groups.pop().ok_or_else(|| Unsupported("unmatched --end-group".into()))?;
            }
            "-nostdlib" => flags.nostdlib = true,
            "--no-build-id" | "-nopie" | "--nopie" if gnu => {}
            "--no-call-graph-profile-sort" | "--undefined-version" if !gnu => {}
            "-m" if next()? == "elf_x86_64" => {}
            // The loader's options, and others that name no file.
            "-z" => drop(next()?),
            _ if SWITCHES.contains(&arg) => {}
            _ if JOINED.contains(&name) && value.is_some_and(|v| !v.is_empty()) => {}
            _ if arg.starts_with('-') && VALUES.iter().any(|o| *o == name || o[1..] == *name) => drop(next()?),
            _ if DASHED.contains(&name) => drop(next()?),
            _ if gnu && name == "--require-defined" => drop(next()?),
            // GNU ld only looks for the libraries of other libraries there, which the captures find.
            _ if matches!(name, "-rpath-link" | "--rpath-link") => drop(next()?),
            _ if matches!(name, "-T" | "--script") && flags.layout.is_none() => flags.layout = Some(next()?),
            _ if matches!(name, "--chroot" | "-chroot") => flags.chroot = Some(value.map_or_else(next, Ok)?),
            _ if name == "--sysroot" => flags.sysroot = Some(value.map_or_else(next, Ok)?),
            _ if matches!(name, "-o" | "--output") => flags.output = Some(next()?),
            _ if name == "--version-script" && flags.version_script.is_none() => flags.version_script = Some(next()?),
            _ if matches!(arg, "-L" | "--library-path") => flags.directories.push(next()?),
            _ if let Some(dir) = arg.strip_prefix("-L").or_else(|| arg.strip_prefix("--library-path=")) => {
                flags.directories.push(dir)
            }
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
    if !stack.is_empty() || !groups.is_empty() {
        return Err(Unsupported("unclosed group or input state".into()));
    }
    if flags.directories.contains(&"") {
        return Err(Unsupported("empty option value".into()));
    }
    if flags.operands.is_empty() {
        return Err(Unsupported("expected at least one link input".into()));
    }
    // Partial links search static libraries even when -r follows -l.
    if partial {
        for op in &mut flags.operands {
            op.state.static_only = true;
        }
    }
    Ok(flags)
}
