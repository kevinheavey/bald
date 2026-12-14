//! Captured Clang links with direct bitcode and optional IR archives. The native
//! executable checker sees the generated objects at the same position.
//! It must independently prove the archive, DSO and loader obligations.
use crate::{Coverage, Mode, Producer, read_modules, resolution::Scope};
use bald_validate::Error::{self, Unsupported};
use bald_validate_capture::{Record, Replay};
use bald_validate_invocation::{Driver, Invocation, capture_with, select_dynamic};
use std::ffi::OsString;
use std::io;
use std::ops::Range;
use std::path::{Path, PathBuf};

struct Plan<'a> {
    mode: Mode,
    range: Range<usize>,
    files: Vec<(String, &'a [u8])>,
}

impl Plan<'_> {
    fn inputs(&self) -> Vec<(&str, &[u8])> {
        self.files.iter().map(|(name, data)| (name.as_str(), *data)).collect()
    }
}

fn profile(cmd: &Invocation) -> Result<Plan<'_>, Error> {
    let bad = || Unsupported("expected adjacent direct LLVM inputs in the working directory".into());
    let mut files = Vec::new();
    let mut first = None;
    for (i, input) in cmd.inputs.iter().enumerate() {
        let bytes = input.bytes.as_ref();
        if bytes.starts_with(b"BC\xc0\xde") {
            let name = input.path.file_name().and_then(|n| n.to_str()).ok_or_else(bad)?;
            let start = *first.get_or_insert(i);
            if input.path.as_os_str() != cmd.cwd.join(name).as_os_str()
                || !name.ends_with(".o")
                || i != start + files.len()
                || input.state.whole_archive
                || input.state != cmd.inputs[start].state
                || input.group.is_some()
                || cmd.argv.iter().filter(|a| *a == name).count() != 1
                || files.iter().any(|(path, _)| path == name)
            {
                return Err(bad());
            }
            files.push((name.to_owned(), bytes));
        } else if ![b"\x7fELF".as_slice(), b"!<arch>\n", b"!<thin>\n"].iter().any(|prefix| bytes.starts_with(prefix)) {
            return Err(bad());
        }
    }
    let start = first.ok_or_else(bad)?;
    let end = start + files.len();
    let mode = if cmd.argv.iter().any(|s| s == "-plugin-opt=thinlto") { Mode::Thin } else { Mode::Full };
    let mut plan = Plan { mode, range: start..end, files };
    let mut archives = Vec::new();
    let mut names = Vec::new();
    while let Some(archive) = cmd.inputs.get(plan.range.end)
        && archive.bytes.starts_with(b"!<arch>\n")
        && archive.path.parent() == Some(&cmd.cwd)
    {
        let name = archive.path.file_name().and_then(|n| n.to_str()).ok_or_else(bad)?;
        if !name.ends_with(".a")
            || cmd.argv.iter().filter(|a| *a == name).count() != 1
            || archive.group.is_some()
            || archive.state != cmd.inputs[start].state
        {
            return Err(bad());
        }
        names.push(name);
        archives.push(archive.bytes.as_ref());
        plan.range.end += 1;
    }
    if !archives.is_empty() {
        if cmd.inputs[..start].iter().any(|f| !regular(&f.bytes)) {
            return Err(bad());
        }
        let direct = read_modules(&plan.inputs(), mode)?;
        let mut native = std::collections::BTreeSet::new();
        for f in cmd.inputs.iter().filter(|f| regular(&f.bytes)) {
            let obj = bald_validate_elf::parse(&f.bytes).map_err(|why| Unsupported(why.to_string()))?;
            native.extend(obj.symbols.iter().filter_map(|s| (s.bind != 0).then_some(s.name)));
        }
        let selected = bald_validate_bitcode::archive::select(&archives, mode.stage(), &direct, &native)
            .map_err(|why| Unsupported(why.into()))?;
        for (index, member) in selected {
            let name = names[index];
            let suffix = match cmd.driver {
                Driver::Gnu => String::new(),
                Driver::Lld => format!(" at {}", member.offset),
            };
            plan.files.push((format!("{name}({}{suffix})", member.name), member.data));
        }
    }
    if cmd.scripts.iter().any(|s| s.inputs.start < plan.range.end && s.inputs.end > start) {
        return Err(bad());
    }
    Ok(plan)
}

/// Use this same parser with Record::prepare_with and replay_with.
/// No runtime or plugin code executes during discovery or replay.
pub fn discover(
    record: &Record,
    argv: &[OsString],
    read: &mut dyn FnMut(&Path) -> io::Result<Vec<u8>>,
) -> io::Result<(Invocation, Vec<PathBuf>)> {
    let bad = || io::Error::other("expected a direct Clang --save-temps PIE link");
    let mut args = argv.to_vec();
    let mut plugin = None;
    let (mut thin, mut cpu, mut save) = (false, false, false);
    for (i, word) in argv.iter().enumerate().skip(1) {
        match word.to_str().ok_or_else(bad)? {
            "-plugin" if plugin.is_none() => {
                let path = Path::new(argv.get(i + 1).ok_or_else(bad)?);
                plugin = Some(path);
                args[i + 1] = "--no-fork".into();
            }
            "-plugin-opt=thinlto" if !thin => thin = true,
            "-plugin-opt=mcpu=x86-64" if !cpu => cpu = true,
            "--save-temps" if !save => save = true,
            s if s.starts_with('@') => return Err(bad()),
            _ => continue,
        }
        // Keep argument positions and option boundaries. The native parser
        // rejects any switch where a preceding flag expects an operand.
        args[i] = "--no-fork".into();
    }
    let mut cmd = capture_with(&record.cwd, &args, &mut *read).map_err(io::Error::other)?;
    if !cpu
        || !save
        || plugin.is_some() != (cmd.driver == Driver::Gnu)
        || !cmd.pie
        || !cmd.no_incremental
        || cmd.gc_sections
        || cmd.shared
        || cmd.icf.is_some()
        || cmd.gcc_plugin.is_some()
        || !cmd.uses_dsos()
    {
        return Err(bad());
    }
    for path in plugin.into_iter().chain(record.environment.get("BALD_LLVM_PLUGIN").map(Path::new)) {
        if !path.is_absolute() || !path.ends_with("LLVMgold.so") || !read(path)?.starts_with(b"\x7fELF") {
            return Err(bad());
        }
    }
    cmd.argv.clone_from_slice(argv);
    cmd.require_native = true;
    let Plan { mode, files, .. } = profile(&cmd).map_err(io::Error::other)?;
    let out = cmd.output.to_str().ok_or_else(bad)?;
    let mut extra = vec![PathBuf::from(format!("{out}.resolution.txt"))];
    match mode {
        Mode::Full => extra.push(format!("{out}.lto.o").into()),
        Mode::Thin => {
            for (i, (name, _)) in files.iter().enumerate() {
                let object = match cmd.driver {
                    Driver::Lld if name.ends_with(')') => format!("{out}.lto.{name}.o"),
                    Driver::Lld => format!("{out}.lto.{name}"),
                    Driver::Gnu => format!("{out}.lto.o{}", i + 1),
                };
                extra.push(object.into());
            }
            extra.extend(files.iter().map(|(name, _)| cmd.cwd.join(format!("{name}.3.import.bc"))));
        }
    }
    Ok((cmd, extra))
}

/// Validate a replay produced by discover. The ordered auxiliary files are
/// the resolution transcript, backend outputs, then ThinLTO import snapshots.
pub fn validate(saved: &Replay, extra: &[Vec<u8>]) -> Result<Coverage, Error> {
    let cmd = &saved.invocation;
    let plan = profile(cmd)?;
    let mode = plan.mode;
    let range = plan.range.clone();
    let files = plan.inputs();
    let count = if mode == Mode::Full { 1 } else { files.len() };
    let thin = mode == Mode::Thin;
    if !cmd.require_native || extra.len() != 1 + count + if thin { count } else { 0 } {
        return Err(Unsupported("incomplete compiler output bundle".into()));
    }
    let modules = read_modules(&files, mode)?;
    let native = cmd.inputs.iter().filter(|f| regular(&f.bytes)).map(|f| f.bytes.as_ref()).collect::<Vec<_>>();
    let scope = Scope::new(&native, &modules, true)?;
    let resolutions = scope.decisions(Producer::Bald, &files, &modules, &extra[0])?;
    let (objects, post) = extra[1..].split_at(count);
    let imports =
        if thin { Some(scope.imports(&modules, &post.iter().map(Vec::as_slice).collect::<Vec<_>>())?) } else { None };
    scope.generated(mode, &modules, &objects.iter().map(Vec::as_slice).collect::<Vec<_>>())?;

    let mut projected = cmd.clone();
    projected.inputs.splice(
        range.clone(),
        objects.iter().map(|object| {
            let mut input = cmd.inputs[range.start].clone();
            input.bytes = object.as_slice().into();
            input
        }),
    );
    for script in &mut projected.scripts {
        if script.inputs.start >= range.end {
            script.inputs.start = script.inputs.start - range.len() + count;
            script.inputs.end = script.inputs.end - range.len() + count;
        }
    }
    // Native archive extraction might change an IR decision. Exclude it and
    // require every ordinary direct object in exact projected order.
    let selected = select_dynamic(&projected).map_err(|e| Unsupported(format!("LTO archive selection: {e:?}")))?;
    let direct = projected.inputs.iter().filter(|f| regular(&f.bytes)).map(|f| f.bytes.as_ref());
    if !selected.objects.into_iter().eq(direct) {
        return Err(Unsupported("LTO link with archive extraction".into()));
    }
    let native = bald_validate::validate_invocation(&projected, &saved.image)?;
    Ok(Coverage {
        modules: modules.len(),
        resolutions,
        prevailing: scope.prevailing(),
        imports,
        native_objects: count,
        native,
    })
}

fn regular(data: &[u8]) -> bool {
    data.starts_with(b"\x7fELF") && data.get(16..18) == Some(&[1, 0])
}
