mod arguments;
use anyhow::{Context, Result};
use arguments::Group;
use bald_reproduce_archive::{Archive, Source};
use rayon::prelude::*;
use std::path::{Component, Path, PathBuf};

/// The option grammar used by the captured invocation.
#[derive(Clone, Copy)]
pub enum ResponseSyntax {
    /// Automatic dispatch can select COFF output with the native grammar.
    Linker {
        driver: bald_driver_options::Driver,
        coff_output: bool,
    },
    Wasm,
}

/// The environment and debug information can select a layout that would
/// change on replay. Name it in the command, leaving the response file
/// readable by reference linkers. COFF drivers pass no incremental layout.
#[inline(always)]
pub fn replay_response(argv: &[&str], incremental: Option<bool>, msvc: bool) -> &'static str {
    if msvc {
        return "/lldignoreenv @response.txt";
    }
    match incremental {
        None => "@response.txt",
        Some(_) if argv.iter().any(|arg| matches!(*arg, "--incremental" | "--no-incremental")) => "@response.txt",
        Some(true) => "--incremental @response.txt",
        Some(false) => "--no-incremental @response.txt",
    }
}

/// What a command-line path is relative to: the working directory, and the
/// link's `--chroot` root, if any.
struct Base<'a> {
    cwd: PathBuf,
    _chroot: Option<&'a Path>,
    /// The stored names of the search directories the command line names
    /// that exist: the tar holds each, so an empty one is still there for
    /// the replay to search (LLD #62786).
    dirs: std::cell::RefCell<std::collections::BTreeSet<String>>,
}

/// Convert a command-line file path into a traversal-free tar member path
/// without requiring the file to keep existing after the link consumed it.
/// The file keeps the name it was opened by: a library found by `-l` is
/// often a symbolic link (`libfoo.so` to `libfoo.so.1`), and the replay
/// searches for that name.
fn stored_path(path: &Path, base: &Base<'_>) -> String {
    let candidate = if path.is_absolute() { path.to_owned() } else { base.cwd.join(path) };
    // Linker scripts retain lexical absolute paths, including symlinked parents.
    let absolute = candidate;
    let mut normalized = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                // Filesystem lookup clamps `..` at the root; do the same.
                normalized.pop();
            }
            // A drive or UNC prefix becomes directories, as lld spells it:
            // `C:` cannot name a tar member extracted on Windows.
            Component::Prefix(prefix) => {
                for name in bald_chroot::prefix_names(prefix) {
                    normalized.push(name);
                }
            }
            // After a prefix's directories, the root separator adds nothing
            // (pushing it would replace them).
            Component::RootDir if !normalized.as_os_str().is_empty() => {}
            Component::RootDir | Component::Normal(_) => normalized.push(component.as_os_str()),
        }
    }
    let bytes = normalized.as_os_str().as_encoded_bytes();
    #[cfg(windows)]
    let normalized_bytes: Vec<_> = bytes.iter().map(|&b| if b == b'\\' { b'/' } else { b }).collect();
    #[cfg(windows)]
    let bytes = normalized_bytes.as_slice();
    let start = bytes.iter().take_while(|&&b| b == b'/').count();
    bald_input_file_name::encode(&bytes[start..]).into_owned()
}

/// Record the tar member path for a search directory if it exists.
fn stored_dir(path: &Path, base: &Base<'_>) -> String {
    let stored = stored_path(path, base);
    if bald_chroot::resolve(base._chroot, &base.cwd.join(path)).is_dir() {
        base.dirs.borrow_mut().insert(stored.clone());
    }
    stored
}

fn stored_library_dir(value: &str, base: &Base<'_>) -> String {
    if value.starts_with('=') || value.starts_with("$SYSROOT") {
        value.to_owned()
    } else {
        stored_dir(bald_input_file_name::path(value).as_ref(), base)
    }
}
/// An `-rpath-link` list: host directories, separated as the host separates
/// them (`;` on Windows, where a drive letter holds a colon).
fn stored_search_path(value: &str, base: &Base<'_>) -> String {
    let separator = if cfg!(windows) { ";" } else { ":" };
    value
        .split(separator)
        .map(|entry| {
            if entry.contains("$ORIGIN") || entry.contains("${ORIGIN}") {
                entry.to_string()
            } else {
                stored_dir(bald_input_file_name::path(entry).as_ref(), base)
            }
        })
        .collect::<Vec<_>>()
        .join(separator)
}

/// What a command line that did not parse says of its reproduction.
#[derive(Default)]
pub struct Unparsed<'a> {
    pub archive: Option<&'a str>,
    pub output: Option<&'a str>,
    /// Existing files its words and option values name, but for reports.
    pub files: Vec<PathBuf>,
}

/// Read an ELF command line only as far as a reproduction needs: which words
/// are values, and which of those are files.
pub fn unparsed<'a>(argv: &[&'a str], driver: bald_driver_options::Driver) -> Unparsed<'a> {
    let mut found = Unparsed::default();
    for group in (ResponseSyntax::Linker { driver, coff_output: false }).groups(argv) {
        let (head, values) = match &group {
            Group::Words { head, values } => (Some(*head), *values),
            Group::LiteralTail(files) => (None, *files),
        };
        let (flag, joined) = match head {
            Some(head) if head.starts_with('-') => match head.split_once('=') {
                Some((flag, value)) => (flag, Some(value)),
                // `-Tlayout.ld`; `-Ttext` names no file.
                None => (head, head.strip_prefix("-T").filter(|script| !script.is_empty())),
            },
            Some(file) => ("", Some(file)),
            None => ("", None),
        };
        let value = joined.or(values.first().copied());
        match flag {
            "--reproduce" | "-reproduce" => found.archive = value,
            "-o" | "--output" => found.output = value,
            flag if names_a_report(flag) => {}
            _ => found.files.extend(joined.iter().chain(values).map(PathBuf::from).filter(|path| path.is_file())),
        }
    }
    found
}

/// Write a tar holding the input files, response file, and replay command.
/// An ELF response file starts with `--chroot .` as in ld.lld 23, so absolute
/// paths read at run time (a GROUP in libc.so) find their copies. Output and
/// report paths (`-o`, `-Map`, `--why-extract`, ...) keep only their file names.
#[expect(
    clippy::too_many_arguments,
    reason = "the reproducer needs these independent inputs and streams dependencies without collecting them"
)]
#[cold]
#[inline(never)]
pub fn write(
    par: &bald_par::Par,
    path: &Path,
    output: &Path,
    aux_files: &[PathBuf],
    dependencies: impl IntoIterator<Item = PathBuf>,
    argv: &[&str],
    version: &str,
    replay: &str,
    output_transaction: &bald_output_io::OutputTransaction,
    chroot: Option<&Path>,
    elf: bool,
    syntax: ResponseSyntax,
    binary_inputs: &[(&str, PathBuf)],
    piped: &[(PathBuf, &[u8])],
    mut warn_unreadable: impl FnMut(&Path, &std::io::Error),
) -> Result<()> {
    let pe = matches!(syntax, ResponseSyntax::Linker { coff_output: true, .. });
    let stem = path
        .file_name()
        .map(|n| {
            let n = n.to_string_lossy();
            n.strip_suffix(".tar").unwrap_or(&n).to_string()
        })
        .unwrap_or_else(|| "repro".to_string());
    // Everything the link opened, plus the files the argument parser read
    // itself (linker scripts, version scripts, symbol lists): those never
    // reach the input layer's recorder.
    let mut files = aux_files.to_vec();
    files.extend(dependencies);
    files.extend(binary_inputs.iter().map(|(_, source)| source.clone()));
    let mut filelists = rustc_hash::FxHashMap::default();
    let mut original = argv.to_vec();
    let mut native = bald_native_argv::Parse::prepare(&mut original);
    let groups = syntax.groups(&original);
    let heads = groups.clone().filter_map(|group| match group {
        Group::Words { head, values } => Some((head, values)),
        Group::LiteralTail(_) => None,
    });
    let cs_generate = std::cell::OnceCell::new();
    let mut coff_output_named = false;
    for (arg, values) in heads.clone() {
        coff_output_named |= pe && bald_driver_options::scan::names_lld_link_output(arg.as_bytes());
        if arg == "-filelist"
            && let Some(spec) = values.first()
        {
            let list =
                if Path::new(spec).is_file() { *spec } else { spec.rsplit_once(',').map_or(*spec, |(path, _)| path) };
            // One that only the link could read is reported below, with the other files.
            let entries = if std::fs::metadata(list).is_ok_and(|list| bald_reproduce_archive::is_fifo(&list)) {
                Vec::new()
            } else {
                bald_args_macho::read_filelist(spec).with_context(|| format!("-filelist {spec}"))?
            };
            files.push(list.into());
            filelists.insert(*spec, entries);
        }
        let value = arg
            .strip_prefix("--lto-sample-profile=")
            .or_else(|| arg.strip_prefix("--lto-cs-profile-file="))
            .or_else(|| arg.strip_prefix("--plugin-opt=sample-profile="))
            .or_else(|| arg.strip_prefix("--plugin-opt=cs-profile-path="))
            .or_else(|| {
                (matches!(arg, "--lto-sample-profile" | "--lto-cs-profile-file"))
                    .then(|| values.first().copied())
                    .flatten()
            });
        if let Some(value) = value
            && !((arg.starts_with("--lto-cs-profile-file") || arg.starts_with("--plugin-opt=cs-profile-path="))
                && *cs_generate.get_or_init(|| {
                    heads.clone().any(|(flag, _)| {
                        matches!(
                            flag,
                            "--cs-profile-generate"
                                | "--lto-cs-profile-generate"
                                | "--plugin-opt=cs-profile-generate"
                                | "-plugin-opt=cs-profile-generate"
                        )
                    })
                }))
        {
            files.push(bald_input_file_name::path(value).into_owned());
        }
        if pe && let Some((flag, value)) = arg.split_once(':') {
            let flag = flag.trim_start_matches(['/', '-']);
            if flag.eq_ignore_ascii_case("pdbstream") {
                if let Some((_, path)) = value.split_once('=') {
                    files.push(bald_input_file_name::path(path).into_owned());
                }
            } else if ["natvis", "manifestinput", "stub", "order", "sectionlayout"]
                .iter()
                .any(|name| flag.eq_ignore_ascii_case(name))
            {
                files.push(bald_input_file_name::path(value.strip_prefix('@').unwrap_or(value)).into_owned());
            }
        }
    }
    let mut seen = rustc_hash::FxHashSet::default();
    files.retain(|f| f != output && seen.insert(f.clone()));

    // One working-directory snapshot for every rewritten path, so a relative
    // command line cannot resolve against different directories.
    let base = Base {
        cwd: std::env::current_dir().context("cannot resolve paths for --reproduce")?,
        _chroot: chroot,
        dirs: Default::default(),
    };
    let rewritten: rustc_hash::FxHashMap<String, String> =
        files.iter().map(|f| (bald_input_file_name::of_path(f).into_owned(), stored_path(f, &base))).collect();

    seen.clear();
    files.retain(|file| seen.insert(PathBuf::from(&rewritten[&*bald_input_file_name::of_path(file)])));

    // The command line, with every path that names one of those files
    // pointed at the copy in the tar. A `-L` directory is rewritten the same
    // way, so a `-l` still finds what the link found.
    let mut response = Vec::<String>::new();
    if elf {
        response.extend(["--chroot".to_owned(), ".".to_owned()]);
    }
    // Binary-input symbol names depend on the original spelling, not on the
    // relocated lookup path. Exact escaped remaps preserve that spelling even
    // for relative paths containing `..`, glob metacharacters or equals signs.
    let binary_names: rustc_hash::FxHashSet<_> = binary_inputs.iter().map(|(name, _)| *name).collect();
    let mut binary_copies: rustc_hash::FxHashMap<&Path, Vec<String>> = rustc_hash::FxHashMap::default();
    let mut binary_rules = rustc_hash::FxHashMap::default();
    let stored_names: rustc_hash::FxHashSet<_> = rewritten.values().map(String::as_str).collect();
    for (index, (name, source)) in binary_inputs.iter().enumerate() {
        let mut copy = format!(".bald-binary-inputs/{index}");
        while stored_names.contains(copy.as_str()) {
            copy.push('_');
        }
        let mut pattern = String::with_capacity(name.len());
        for c in name.chars() {
            if matches!(c, '*' | '?' | '[' | '\\' | '=') {
                pattern.push('\\');
            }
            pattern.push(c);
        }
        let rule = format!("--remap-inputs={pattern}={copy}");
        binary_rules.insert(*name, rule.clone());
        response.push(rule);
        binary_copies.entry(source.as_path()).or_default().push(copy);
    }
    // Use the selected frontend even when PE's output name was defaulted.
    let windows = cfg!(windows) || pe;
    if pe && !coff_output_named {
        response.push(format!("/out:{}", file_name(&output.to_string_lossy())));
    }
    for group in groups {
        let (head, values) = match group {
            Group::LiteralTail(paths) => {
                response.push("--".to_owned());
                for &word in paths {
                    let path = native.output(word).map_err(anyhow::Error::msg)?;
                    if binary_names.contains(word) {
                        response.push(word.to_owned());
                    } else {
                        response.push(stored_path(&path, &base));
                    }
                }
                continue;
            }
            Group::Words { head, values } => (head, values),
        };
        if head == "-filelist" {
            if let Some(entries) = values.first().and_then(|spec| filelists.get(spec)) {
                response.extend(entries.iter().map(|path| stored_path(path, &base)));
            }
            continue;
        }
        if !group.for_response() {
            continue;
        }
        let arg = head;
        if let Some(name) = native.unclaimed_option(arg).map_err(anyhow::Error::msg)? {
            response.push(name);
        } else if let Some(path) = native.file(arg).map_err(anyhow::Error::msg)? {
            response.push(stored_path(&path, &base));
        } else if let Some((kind, value)) = native.path_option(arg).map_err(anyhow::Error::msg)? {
            match kind {
                bald_native_argv::PathOption::OsoPrefix => response.extend(["-oso_prefix".to_owned(), value]),
                bald_native_argv::PathOption::Rpath => response.extend(["--rpath".to_owned(), value]),
                bald_native_argv::PathOption::RpathLink => {
                    response.extend(["--rpath-link".to_owned(), stored_search_path(&value, &base)])
                }
                bald_native_argv::PathOption::DefaultLibrary => {
                    let path = rewritten.get(&value).unwrap_or(&value);
                    response.push(format!("/defaultlib:{path}"));
                }
            }
        } else {
            // Remaps are positional and the last exact rule wins. Reassert the
            // archived binary lookup after any original remaps, before its input.
            if let Some(rule) = binary_rules.get(arg) {
                response.push(rule.clone());
            }
            let out = if binary_names.contains(arg) {
                arg.to_string()
            } else if let Some((flag, value)) = arg.split_once('=')
                && names_a_report(flag)
            {
                let path = native.file(value).map_err(anyhow::Error::msg)?;
                let name = path.as_deref().map_or_else(|| file_name(value).into(), native_file_name);
                format!("{flag}={name}")
            } else if let Some(value) = arg.strip_prefix("-o")
                && !value.is_empty()
                && !(pe && bald_driver_options::scan::names_lld_link_output(arg.as_bytes()))
            {
                // A joined `-o/dir/out`, as the ELF parser reads it.
                let path = native.operand(value).map_err(anyhow::Error::msg)?;
                match path.as_deref() {
                    Some(path) => format!("-o{}", native_file_name(path)),
                    None if value.starts_with('-') => arg.to_string(),
                    None => format!("-o{}", file_name(value)),
                }
            } else if let Some((flag, value)) = arg.split_once('=')
                && matches!(flag, "-rpath-link" | "--rpath-link")
            {
                format!("{flag}={}", stored_search_path(value, &base))
            } else if let Some((flag, dir)) = arg.split_once('=')
                && (matches!(flag, "--sysroot" | "-sysroot") || !elf && !pe && flag == "-syslibroot")
            {
                format!("{flag}={}", stored_dir(bald_input_file_name::path(dir).as_ref(), &base))
            } else if let Some((flag, value)) = arg.rsplit_once('=')
                && matches!(flag, "--plugin-opt=sample-profile" | "--plugin-opt=cs-profile-path")
                && let Some(path) = rewritten.get(value)
            {
                format!("{flag}={path}")
            } else if let Some(dir) = arg.strip_prefix("-L").filter(|d| !d.is_empty()) {
                format!("-L{}", stored_library_dir(dir, &base))
            } else if let Some(dir) = arg.strip_prefix("--library-path=") {
                format!("--library-path={}", stored_library_dir(dir, &base))
            } else if !elf
                && !pe
                && let Some(dir) = arg.strip_prefix("-F").filter(|dir| !dir.is_empty())
            {
                format!("-F{}", stored_dir(bald_input_file_name::path(dir).as_ref(), &base))
            } else if let Some(replacement) = rewritten.get(arg) {
                replacement.clone()
            } else if let Some((flag, value)) = arg.split_once('=')
                && !keeps_verbatim(flag, elf)
                && !matches!(flag, "-R" | "-force_load")
                && let Some(replacement) = rewritten.get(value)
            {
                format!("{flag}={replacement}")
            } else if let Some(file) = arg.strip_prefix("-R")
                && let Some(replacement) = rewritten.get(file)
            {
                format!("-R{replacement}")
            } else if let Some(script) = arg.strip_prefix("-T")
                && let Some(replacement) = rewritten.get(script)
            {
                format!("-T{replacement}")
            } else if windows && let Some((flag, value)) = arg.split_once(':') {
                // lld-link joins every value with a colon: `/def:x.def`.
                if names_a_pe_report(flag) {
                    let path = native.file(value).map_err(anyhow::Error::msg)?;
                    let name = path.as_deref().map_or_else(|| file_name(value).into(), native_file_name);
                    format!("{flag}:{name}")
                } else if flag.eq_ignore_ascii_case("/libpath") || flag.eq_ignore_ascii_case("-libpath") {
                    format!("{flag}:{}", stored_dir(bald_input_file_name::path(value).as_ref(), &base))
                } else if flag.trim_start_matches(['/', '-']).eq_ignore_ascii_case("pdbstream")
                    && let Some((name, path)) = value.split_once('=')
                    && let Some(replacement) = rewritten.get(path)
                {
                    format!("{flag}:{name}={replacement}")
                } else if value.starts_with('@')
                    && ["order", "sectionlayout"]
                        .iter()
                        .any(|name| flag.trim_start_matches(['/', '-']).eq_ignore_ascii_case(name))
                    && let Some(replacement) = rewritten.get(&value[1..])
                {
                    format!("{flag}:@{replacement}")
                } else if flag.starts_with(['/', '-'])
                    && let Some(replacement) = rewritten.get(value)
                {
                    format!("{flag}:{replacement}")
                } else {
                    arg.to_string()
                }
            } else {
                arg.to_string()
            };
            response.push(out);
        }
        if values.is_empty() {
            continue;
        }
        let compound = arguments::MachOOperands::for_option(head);
        for (index, arg) in values.iter().enumerate() {
            let decoded = native.operand(arg).map_err(anyhow::Error::msg)?;
            let value = decoded.as_deref().map(bald_input_file_name::of_path);
            let value = value.as_deref().unwrap_or(arg);
            if let Some(operands) = compound {
                response.push(
                    operands.replay(index, value, |name| rewritten.get(name).map_or(name, String::as_str)).to_owned(),
                );
                continue;
            }
            let path = match head {
                "-L" | "--library-path" | "-library-path" => stored_library_dir(value, &base),
                "--sysroot" | "-sysroot" => stored_dir(bald_input_file_name::path(value).as_ref(), &base),
                "-syslibroot" | "-F" if !elf && !pe => stored_dir(bald_input_file_name::path(value).as_ref(), &base),
                "-rpath-link" | "--rpath-link" => stored_search_path(value, &base),
                "-dylib_file" => value.split_once(':').map_or_else(
                    || value.to_owned(),
                    |(install, path)| format!("{install}:{}", rewritten.get(path).map_or(path, String::as_str)),
                ),
                flag if names_a_report(flag) => {
                    decoded.as_deref().map_or_else(|| file_name(value).into(), native_file_name).into_owned()
                }
                flag if keeps_verbatim(flag, elf) => value.to_owned(),
                _ => rewritten.get(value).cloned().unwrap_or_else(|| value.to_owned()),
            };
            response.push(path);
        }
    }
    // Response tokens are separate lines, but whitespace within a path is not
    // a token separator. Quote for the replay's tokenizer (see `windows`).
    let mut response_bytes = Vec::new();
    for line in &response {
        let bytes = bald_input_file_name::restore(line.as_bytes());
        bald_response_bytes::quoting::write_argument(&mut response_bytes, &bytes, windows);
    }
    let mut tar = Vec::new();
    tar_append(&mut tar, &format!("{stem}/response.txt"), &response_bytes);
    tar_append(&mut tar, &format!("{stem}/version.txt"), format!("bald {version}\n").as_bytes());
    let mut replay_name = "replay.txt".to_owned();
    while seen.iter().any(|entry| entry.starts_with(&replay_name)) {
        replay_name.insert(0, '_');
    }
    tar_append(&mut tar, &format!("{stem}/{replay_name}"), replay.as_bytes());
    for dir in base.dirs.borrow().iter() {
        tar_append_directory(&mut tar, &format!("{stem}/{dir}/"));
    }
    // The inputs of a big link are gigabytes: read each into its place in
    // the archive rather than through memory.
    let piped: rustc_hash::FxHashMap<&Path, &[u8]> = piped.iter().map(|(path, bytes)| (&**path, *bytes)).collect();
    let source = |file: &PathBuf| match piped.get(file.as_path()) {
        Some(bytes) => Ok(Source::Bytes(bytes.to_vec())),
        None => Source::open(bald_chroot::resolve(chroot, file).into()),
    };
    let sources: Vec<std::io::Result<Source>> = par.iter(&files).map(source).collect();
    let mut archive = Archive::default();
    for (file, source) in files.iter().zip(sources) {
        let source = match source {
            Ok(source) => std::sync::Arc::new(source),
            // A file that vanished between the link and the report is worth
            // a note, not a failed link: the output is already written.
            Err(e) => {
                warn_unreadable(file, &e);
                continue;
            }
        };
        let stored = std::iter::once(stored_path(file, &base));
        // A spelling-preserving alias has the same contents.
        for name in stored.chain(binary_copies.get(file.as_path()).into_iter().flatten().cloned()) {
            tar_append_header(&mut tar, &format!("{stem}/{name}"), source.size());
            archive.push(std::mem::take(&mut tar), file, source.clone());
            tar.resize(padding(source.size()), 0);
        }
    }
    // Two zero blocks end a tar archive.
    tar.extend_from_slice(&[0u8; 1024]);
    archive.finish(tar);
    bald_output_prepopulate::artifact::write_contents(par, path, &archive, output_transaction)
        .with_context(|| format!("cannot write --reproduce {}", path.display()))?;
    for (file, error) in archive.into_unreadable() {
        warn_unreadable(&file, &error);
    }
    Ok(())
}

/// Names written into the output keep their spelling even when another
/// input happens to have the same name.
fn keeps_verbatim(arg: &str, elf: bool) -> bool {
    (elf && matches!(arg, "-F" | "-filter" | "--filter"))
        || matches!(
            arg,
            "-u" | "--undefined"
                | "-export-if-defined"
                | "--export-if-defined"
                | "-export"
                | "--export"
                | "-wrap"
                | "--wrap"
                | "-y"
                | "--trace-symbol"
                | "-trace-symbol"
                | "--keep-section"
                | "-keep-section"
                | "-undefined"
                | "-o"
                | "--output"
                | "-dynamic-linker"
                | "--dynamic-linker"
                | "-I"
                | "-soname"
                | "-h"
                | "--soname"
                | "-rpath"
                | "--rpath"
                | "-rpath-link"
                | "--rpath-link"
                | "-oso_prefix"
                | "-object_path_lto"
                | "-add_ast_path"
                | "-Map"
                | "-map"
                | "--Map"
                | "--dependency-file"
                | "--why-extract"
                | "--print-archive-stats"
                | "--print-symbol-counts"
                | "--time-trace"
                | "--separate-debug-file"
                | "--package-metadata"
                | "-e"
                | "--entry"
                | "-init"
                | "-fini"
        )
}

fn names_a_report(flag: &str) -> bool {
    matches!(
        flag,
        "-o" | "--output"
            | "-Map"
            | "-map"
            | "--Map"
            | "--dependency-file"
            | "--time-trace"
            | "--separate-debug-file"
            | "-object_path_lto"
            | "--why-extract"
            | "-why-extract"
            | "--print-archive-stats"
            | "-print-archive-stats"
    )
}

fn names_a_pe_report(flag: &str) -> bool {
    let flag = flag.strip_prefix(['/', '-']).unwrap_or(flag);
    ["out", "pdb", "implib", "map", "lldmap", "manifestfile", "thinlto-index-only", "lto-obj-path"]
        .iter()
        .any(|name| flag.eq_ignore_ascii_case(name))
}

/// `path` without its directories, as LLVM's `path::filename` gives it.
fn file_name(path: &str) -> &str {
    Path::new(path).file_name().and_then(|name| name.to_str()).unwrap_or(path)
}

fn native_file_name(path: &Path) -> std::borrow::Cow<'_, str> {
    bald_input_file_name::encode(path.file_name().unwrap_or(path.as_os_str()).as_encoded_bytes())
}

/// One ustar member. Names too long for the 100-byte field use the ustar
/// prefix split first and a GNU long-name record only when that is not enough.
fn tar_append(tar: &mut Vec<u8>, name: &str, data: &[u8]) {
    tar_append_entry::<b'0'>(tar, name, data);
}

/// A directory member; `name` ends in `/`.
fn tar_append_directory(tar: &mut Vec<u8>, name: &str) {
    tar_append_entry::<b'5'>(tar, name, &[]);
}

fn tar_append_entry<const KIND: u8>(tar: &mut Vec<u8>, name: &str, data: &[u8]) {
    tar_append_headers::<KIND>(tar, name, data.len());
    tar_append_body(tar, data);
}

/// All of a regular member but its contents and their padding.
fn tar_append_header(tar: &mut Vec<u8>, name: &str, size: usize) {
    tar_append_headers::<b'0'>(tar, name, size);
}

fn padding(size: usize) -> usize {
    (512 - size % 512) % 512
}

fn tar_append_body(tar: &mut Vec<u8>, data: &[u8]) {
    tar.extend_from_slice(data);
    tar.resize(tar.len() + padding(data.len()), 0);
}

fn tar_append_headers<const KIND: u8>(tar: &mut Vec<u8>, name: &str, size: usize) {
    let kind = KIND;
    let native_name = bald_input_file_name::restore(name.as_bytes());
    let name = native_name.as_ref();
    fn header(tar: &mut Vec<u8>, name: &[u8], prefix: &[u8], size: usize, kind: u8) {
        let start = tar.len();
        tar.resize(start + 512, 0);
        let block = &mut tar[start..start + 512];
        block[..name.len()].copy_from_slice(name);
        // Mode 0644, uid/gid 0, mtime 0: a reproduction is about content, and
        // a fixed stamp makes two tars of the same link compare equal.
        block[100..108].copy_from_slice(if kind == b'5' { b"0000755\0" } else { b"0000644\0" });
        block[108..116].copy_from_slice(b"0000000\0");
        block[116..124].copy_from_slice(b"0000000\0");
        size_field(block[124..].first_chunk_mut().unwrap(), size);
        block[136..148].copy_from_slice(b"00000000000\0");
        block[148..156].copy_from_slice(b"        ");
        block[156] = kind;
        block[257..263].copy_from_slice(b"ustar\0");
        block[263..265].copy_from_slice(b"00");
        block[345..345 + prefix.len()].copy_from_slice(prefix);
        let sum: u32 = block.iter().map(|&b| b as u32).sum();
        let chksum = format!("{sum:06o}\0 ");
        block[148..156].copy_from_slice(chksum.as_bytes());
    }
    if name.len() <= 100 {
        header(tar, name, b"", size, kind);
    } else if let Some((prefix, rest)) = split_tar_name(name) {
        header(tar, rest, prefix, size, kind);
    } else {
        // GNU long name: the name is the payload of an 'L' record, and the
        // real header follows with a truncated stand-in, cut on a character
        // boundary so a non-ASCII path cannot split a UTF-8 sequence.
        let mut long = name.to_vec();
        long.push(0);
        header(tar, b"././@LongLink", b"", long.len(), b'L');
        tar_append_body(tar, &long);
        header(
            tar,
            &name[..std::str::from_utf8(name).map_or(100, |text| text.floor_char_boundary(100))],
            b"",
            size,
            kind,
        );
    }
}

/// Eleven octal digits hold sizes below 8 GiB; a larger member uses the GNU
/// base-256 form (high bit set, big-endian binary), which tar readers accept.
fn size_field(field: &mut [u8; 12], size: usize) {
    let size = size as u64;
    if size < 1 << 33 {
        field.copy_from_slice(format!("{size:011o}\0").as_bytes());
    } else {
        field.fill(0);
        field[4..].copy_from_slice(&size.to_be_bytes());
        field[0] = 0x80;
    }
}

/// ustar splits a path at a `/` so that the tail fits in 100 bytes and the
/// head in 155.
fn split_tar_name(name: &[u8]) -> Option<(&[u8], &[u8])> {
    let bytes = name;
    let mut best = None;
    for (i, &b) in bytes.iter().enumerate() {
        if b != b'/' {
            continue;
        }
        let (prefix, rest) = (&name[..i], &name[i + 1..]);
        if prefix.len() <= 155 && !rest.is_empty() && rest.len() <= 100 {
            best = Some((prefix, rest));
        }
    }
    best
}

/// `/reproduce:file` or `/linkrepro:dir`, with `/` or `-`, in any case.
fn lld_link_reproduce(arg: &str) -> bool {
    let Some(option) = arg.strip_prefix(['/', '-']) else {
        return false;
    };
    ["reproduce:", "linkrepro:"]
        .iter()
        .any(|name| option.get(..name.len()).is_some_and(|prefix| prefix.eq_ignore_ascii_case(name)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stored_paths_are_absolute_relative_and_traversal_free() {
        let cwd =
            Base { cwd: std::env::current_dir().unwrap().join("build/work"), _chroot: None, dirs: Default::default() };
        let stored = stored_path(Path::new("../lib/./object.o"), &cwd);
        assert!(stored.ends_with("build/lib/object.o"), "{stored}");
        assert!(!stored.split('/').any(|component| component == ".."));
    }

    #[test]
    #[cfg(windows)]
    fn windows_drives_become_directories_as_lld_spells_them() {
        let base = Base { cwd: PathBuf::from(r"C:\work"), _chroot: None, dirs: Default::default() };
        assert_eq!(stored_path(Path::new(r"D:\libs\a.lib"), &base), "D/libs/a.lib");
        assert_eq!(stored_path(Path::new("b.obj"), &base), "C/work/b.obj");
        assert_eq!(stored_path(Path::new(r"\\server\share\c.obj"), &base), "server/share/c.obj");
    }

    #[test]
    fn stored_paths_do_not_require_the_input_to_exist() {
        let cwd = Base { cwd: std::env::current_dir().unwrap(), _chroot: None, dirs: Default::default() };
        let stored = stored_path(Path::new("missing/../gone.o"), &cwd);
        assert!(stored.ends_with("gone.o"), "{stored}");
    }

    /// `-lfoo` finds `libfoo.a` even when it is a symbolic link, so the tar
    /// stores it by that name, under the lexical directory `-L` names.
    #[cfg(unix)]
    #[test]
    fn stored_files_keep_their_symlink_names_under_lexical_directories() {
        let root = std::env::temp_dir().join(format!("bald-repro-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("real")).unwrap();
        std::fs::write(root.join("real/libfoo.a.1"), b"!<arch>\n").unwrap();
        std::os::unix::fs::symlink("libfoo.a.1", root.join("real/libfoo.a")).unwrap();
        std::os::unix::fs::symlink("real", root.join("lib")).unwrap();
        let base = Base { cwd: root.clone(), _chroot: None, dirs: Default::default() };
        let dir = stored_dir(Path::new("lib"), &base);
        assert!(dir.ends_with("/lib"), "{dir}");
        assert_eq!(stored_path(Path::new("lib/libfoo.a"), &base), format!("{dir}/libfoo.a"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn sizes_of_8_gib_and_more_use_base_256() {
        let mut field = [0u8; 12];
        size_field(&mut field, (1 << 33) - 1);
        assert_eq!(&field, b"77777777777\0");
        size_field(&mut field, (1 << 33) + 5);
        assert_eq!(field, [0x80, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5]);
    }

    #[test]
    fn long_non_ascii_names_use_a_gnu_long_name_record() {
        // No '/' to split at, and a multi-byte character straddles byte 100.
        let name = format!("{}{}", "a".repeat(99), "é".repeat(80));
        let mut tar = Vec::new();
        tar_append(&mut tar, &name, b"data");
        assert_eq!(&tar[..13], b"././@LongLink");
        assert_eq!(&tar[512..512 + name.len()], name.as_bytes());
        let stand_in = &tar[1024..1124];
        assert_eq!(stand_in, format!("{}\0", "a".repeat(99)).as_bytes());
    }
}
