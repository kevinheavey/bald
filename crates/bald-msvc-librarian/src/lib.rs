//! Translate lazy inputs for the explicitly selected Microsoft LINK.
//! Use the same tool in librarian mode so the index includes /GL names.
pub mod lazy;
mod probe;
use anyhow::{Context, Result, ensure};
use bald_coff_archive::{Archive, Member, is_archive};
use bald_symbol_pattern::Pattern;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Count scratch copies and invocations separately from the final LINK.
/// The peak is the largest payload held for one archive, excluding LINK's
/// child process, the original input mappings and allocator overhead.
#[derive(Default)]
pub struct Work {
    launches: usize,
    searches: usize,
    skipped: usize,
    copies: usize,
    bytes: usize,
    largest: usize,
}

impl Work {
    pub fn report(&self) {
        eprintln!(
            "bald: LINK librarian_launches={} member_copies={} member_bytes={} largest_batch={} selection_passes={} skipped_members={}",
            self.launches, self.copies, self.bytes, self.largest, self.searches, self.skipped
        );
    }
}

pub fn library<'a>(
    stats: &mut Work,
    link: &Path,
    dir: &Path,
    members: impl IntoIterator<Item = &'a [u8]>,
) -> Result<Vec<u8>> {
    let work = tempfile::tempdir_in(dir)?;
    let mut list = String::new();
    let start = stats.bytes;
    for (i, bytes) in members.into_iter().enumerate() {
        let name = format!("{i}.obj");
        fs::write(work.path().join(&name), bytes)?;
        stats.copies += 1;
        stats.bytes += bytes.len();
        list.push_str(&format!("{name}\n"));
    }
    ensure!(!list.is_empty(), "empty MSVC library");
    fs::write(work.path().join("members.rsp"), list)?;
    let mut cmd = Command::new(link);
    cmd.current_dir(work.path()).env_remove("LIB").env_remove("LINK").env_remove("_LINK_").args([
        "/lib",
        "/nologo",
        "/out:group.lib",
        "@members.rsp",
    ]);
    stats.launches += 1;
    stats.largest = stats.largest.max(stats.bytes - start);
    let out = bald_process_lifetime::child::output(&mut cmd)?;
    ensure!(
        out.status.success(),
        "MSVC librarian failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(fs::read(work.path().join("group.lib"))?)
}

/// An existing full symbol index is sufficient to build the ordinary
/// COFF archive. Retain every slot, including a diagnostic for an absent
/// provider. Neither linker should silently choose a later definition.
pub fn materialize<B: Into<Vec<u8>>>(
    stats: &mut Work,
    link: &Path,
    dir: &Path,
    path: &Path,
    data: &[u8],
    whole: bool,
    mut load: impl FnMut(&Path) -> Result<B>,
) -> Result<Vec<u8>> {
    let archive = Archive::parse_serial(data)?;
    let indexed: BTreeSet<_> = archive.index.iter().map(|&(_, off)| off).collect();
    let complete = archive.members.iter().all(|(off, m)| !matches!(m, Member::Thin(_)) || indexed.contains(off));
    let mut members = Vec::new();
    let mut names = Vec::new();
    let mut slots = std::collections::HashMap::new();
    for (off, m) in archive.members {
        let Member::Thin(external) = m else { continue };
        let file = path.parent().unwrap_or(Path::new("")).join(external);
        slots.insert(off, members.len());
        if complete {
            names.push((members.len(), external.to_string_lossy().into_owned()));
        }
        let bytes = match load(&file) {
            Ok(data) => data.into(),
            Err(_) if complete && !whole && matches!(file.try_exists(), Ok(false)) => {
                // An indexed entry with no body is an error on extraction.
                format!("Missing thin archive member {}", file.display()).into_bytes()
            }
            Err(error) => return Err(error.context(format!("thin archive member {}", file.display()))),
        };
        members.push(bytes);
    }
    if complete {
        let payload = members.iter().map(Vec::len).sum::<usize>();
        stats.largest = stats.largest.max(payload);
        stats.copies += members.len();
        stats.bytes += payload;
        let index = archive
            .index
            .iter()
            .map(|&(name, offset)| Ok((name.to_vec(), *slots.get(&offset).context("invalid thin index")?)))
            .collect::<Result<Vec<_>>>()?;
        return bald_pe_implib_archive::write_named(b"thin.obj", &members, &names, &index);
    }
    library(stats, link, dir, members.iter().map(Vec::as_slice))
}

/// Wine's verbose LINK output can use the spelling in a /DEFAULTLIB
/// directive even when the host filename has different case. Replay
/// that exact host spelling, then verify its search order as usual.
/// Only a missing final component on the standard Z: drive is eligible.
#[cfg(unix)]
pub fn normalize_wine_search(log: &mut [u8]) -> Result<()> {
    for line in log.split_mut(|&b| b == b'\n') {
        let Some(raw) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        if !raw.get(..3).is_some_and(|p| p.eq_ignore_ascii_case(b"Z:\\"))
            || !raw.last_chunk::<4>().is_some_and(|ext| ext.eq_ignore_ascii_case(b".lib"))
        {
            continue;
        }
        let path = PathBuf::from(std::str::from_utf8(&raw[2..])?.replace('\\', "/"));
        if path.try_exists()? {
            continue;
        }
        let dir = path.parent().context("missing Wine library directory")?;
        let name = path.file_name().context("missing Wine library name")?;
        let mut spelling = None;
        for entry in fs::read_dir(dir).with_context(|| format!("reading library directory {}", dir.display()))? {
            let candidate = entry?.file_name();
            if candidate.eq_ignore_ascii_case(name) {
                ensure!(spelling.is_none(), "ambiguous Wine library spelling for {}", path.display());
                spelling = Some(candidate);
            }
        }
        let spelling = spelling.with_context(|| format!("cannot resolve Wine library {}", path.display()))?;
        let end = line.trim_ascii_end().len() - 1;
        line[end - name.len()..end].copy_from_slice(spelling.as_encoded_bytes());
    }
    Ok(())
}

/// The second extraction resolves /defaultlib by basename. Require its
/// first match to be the file observed during LINK's IR selection.
pub fn verify_search(log: &[u8], dirs: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut selected = Vec::new();
    let mut checked = BTreeSet::new();
    for line in log.split(|&b| b == b'\n') {
        let Some(file) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        let Some((_, name)) = std::str::from_utf8(file)?.rsplit_once(['/', '\\']) else { continue };
        if !name.to_ascii_lowercase().ends_with(".lib") || !checked.insert(file) {
            continue;
        }
        let raw = std::str::from_utf8(file)?;
        #[cfg(unix)]
        let mapped = raw.strip_prefix("Z:").or_else(|| raw.strip_prefix("z:")).unwrap_or(raw).replace('\\', "/");
        #[cfg(unix)]
        let raw = &mapped;
        let found = Path::new(raw);
        if let Some(actual) = locate(Path::new(name), dirs) {
            ensure!(
                found.canonicalize()? == actual.canonicalize()?,
                "MSVC library mismatch: LINK selected {}, Bald found {}",
                found.display(),
                actual.display()
            );
            selected.push(actual);
        } else {
            anyhow::bail!("MSVC library {} cannot be resolved as {name}", found.display());
        }
    }
    Ok(selected)
}

fn switch<'a>(arg: &'a str, name: &str) -> Option<&'a str> {
    let option = arg.strip_prefix(['/', '-'])?;
    let (key, value) = option.split_once(':').unwrap_or((option, ""));
    key.eq_ignore_ascii_case(name).then_some(value)
}
fn locate(name: &Path, dirs: &[PathBuf]) -> Option<PathBuf> {
    if name.is_file() {
        return Some(name.to_owned());
    }
    if name.is_absolute() {
        return None;
    }
    dirs.iter().map(|p| p.join(name)).find(|p| p.is_file())
}

// LINK accepts UTF-16LE response files. Quote every argument, doubling
// backslashes before an embedded quote or the closing delimiter.
fn response<'a>(args: impl Iterator<Item = &'a std::ffi::OsStr>) -> Result<Vec<u8>> {
    let mut text = String::from("\u{feff}");
    for arg in args {
        let value = arg.to_str().context("non-Unicode LINK argument")?;
        ensure!(!value.contains(['\r', '\n', '\0']), "invalid LINK response argument");
        text.push('"');
        let mut slashes = 0;
        for c in value.chars() {
            if c == '\\' {
                slashes += 1;
                continue;
            }
            let count = if c == '"' { slashes * 2 + 1 } else { slashes };
            text.extend(std::iter::repeat_n('\\', count));
            slashes = 0;
            text.push(c);
        }
        text.extend(std::iter::repeat_n('\\', slashes * 2));
        text.push_str("\"\r\n");
    }
    Ok(text.encode_utf16().flat_map(u16::to_le_bytes).collect())
}

/// Return index data for roots, not linkable archive bodies.
pub fn defaults<'a>(inputs: &[&[u8]], dirs: &[PathBuf], args: impl Iterator<Item = &'a str>) -> Result<Vec<Vec<u8>>> {
    let mut requested = Vec::new();
    let mut skip = BTreeSet::new();
    for arg in args {
        if let Some(name) = switch(arg, "nodefaultlib") {
            if name.is_empty() {
                return Ok(Vec::new());
            }
            skip.insert(name.to_ascii_lowercase());
        }
        if let Some(name) = switch(arg, "defaultlib") {
            requested.push(name.to_owned());
        }
    }
    for &data in inputs {
        if !bald_coff::is_coff(data) {
            continue;
        }
        let object = bald_coff::CoffObject::parse("MSVC library discovery", data)?;
        for (key, value) in object.directives() {
            if key.eq_ignore_ascii_case(b"defaultlib")
                && let Some(value) = value
            {
                requested.push(std::str::from_utf8(value)?.to_owned());
            }
            if key.eq_ignore_ascii_case(b"nodefaultlib") {
                let Some(value) = value else { return Ok(Vec::new()) };
                skip.insert(std::str::from_utf8(value)?.to_ascii_lowercase());
            }
        }
    }
    let mut libraries = Vec::new();
    for name in requested {
        let mut path = PathBuf::from(&name);
        if path.extension().is_none() {
            path.set_extension("lib");
        }
        if !skip.contains(&name.to_ascii_lowercase())
            && skip.insert(path.to_string_lossy().to_ascii_lowercase())
            && let Some(path) = locate(&path, dirs)
            && let Ok(bytes) = index_bytes(&path)
            && is_archive(&bytes)
        {
            libraries.push(bytes);
        }
    }
    Ok(libraries)
}

fn symbols(data: &[u8]) -> Result<Vec<&[u8]>> {
    if let Some((count, rows)) = bald_ar::gnu_index(data) {
        let names: Vec<_> = rows.map(|(name, _)| name).collect();
        ensure!(names.len() == count, "truncated MSVC archive index");
        return Ok(names);
    }
    Ok(Archive::parse_serial(data)?.index.into_iter().map(|(name, _)| name).collect())
}

pub fn roots(
    stats: &mut Work,
    cmd: &mut Command,
    dir: &Path,
    inputs: &[&[u8]],
    optional: &[String],
    globs: &[String],
) -> Result<BTreeSet<String>> {
    if optional.is_empty() && globs.is_empty() {
        return Ok(BTreeSet::new());
    }
    let patterns: Vec<_> = globs.iter().map(|p| Pattern::parse(p)).collect();
    let mut selected = BTreeSet::new();
    let mut eager = BTreeSet::new();
    let mut collect = |data: &[u8], lazy: bool| -> Result<()> {
        for name in symbols(data)? {
            let glob = patterns.iter().any(|p| p.matches(name));
            if glob || optional.iter().any(|p| p.as_bytes() == name) {
                let name = std::str::from_utf8(name)?.to_owned();
                if !lazy && !glob {
                    eager.insert(name);
                } else {
                    selected.insert(name);
                }
            }
        }
        Ok(())
    };
    let mut objects = Vec::new();
    for &data in inputs {
        if is_archive(data) {
            collect(data, true)?;
        } else {
            objects.push(data);
        }
    }
    if !objects.is_empty() {
        collect(&library(stats, Path::new(cmd.get_program()), dir, objects)?, false)?;
    }
    for name in selected.difference(&eager) {
        ensure!(!name.contains(['\0', '"']), "invalid MSVC include name");
        cmd.arg(format!("/include:{name}"));
    }
    eager.extend(selected);
    Ok(eager)
}

// Optional roots need only the names in the first COFF linker member.
// Bound the read by its declared size, even for a multi-gigabyte CRT.
fn index_bytes(path: &Path) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    let mut file = fs::File::open(path)?;
    let mut header = [0; 68];
    if file.read_exact(&mut header).is_ok()
        && header.starts_with(bald_ar::ARCHIVE_MAGIC)
        && let Ok(entry) = bald_ar::Header::at(&header, 8)
        && matches!(entry.name_field().trim_ascii(), b"/" | b"/SYM64/")
        && let Some(size) = bald_ar::decimal_field(entry.size_field())
    {
        let mut bytes = header.to_vec();
        file.take(size as u64).read_to_end(&mut bytes)?;
        return Ok(bytes);
    }
    fs::read(path)
}

/// LINK can discover another /DEFAULTLIB inside a selected /GL member.
/// Add only newly observed roots. Never run a second librarian over the
/// eager files or revisit a library in the same discovery pass.
#[derive(Default)]
pub struct Discovery {
    pub known: BTreeSet<String>,
    scanned: BTreeSet<PathBuf>,
}

impl Discovery {
    pub fn extend(
        &mut self,
        cmd: &mut Command,
        paths: Vec<PathBuf>,
        optional: &[String],
        globs: &[String],
    ) -> Result<bool> {
        if globs.is_empty() && optional.iter().all(|s| self.known.contains(s)) {
            return Ok(false);
        }
        let patterns: Vec<_> = globs.iter().map(|g| Pattern::parse(g)).collect();
        let mut added = BTreeSet::new();
        for path in paths {
            if self.scanned.contains(&path) {
                continue;
            }
            let data = index_bytes(&path)?;
            self.scanned.insert(path);
            for name in symbols(&data)? {
                if !patterns.iter().any(|p| p.matches(name)) && !optional.iter().any(|s| s.as_bytes() == name) {
                    continue;
                }
                let name = std::str::from_utf8(name)?;
                ensure!(!name.contains(['\0', '"']), "invalid MSVC include name");
                if self.known.insert(name.to_owned()) {
                    added.insert(name.to_owned());
                }
            }
        }
        for name in &added {
            cmd.arg(format!("/include:{name}"));
        }
        Ok(!added.is_empty())
    }
}

/// Preserve the lifetime of staged archives through LINK's profile invocation.
pub fn profile(
    cmd: &mut Command,
    args: &[&str],
    optional: &[String],
    globs: &[String],
) -> Result<std::process::ExitStatus> {
    let dir = tempfile::tempdir()?;
    let mut stats = Work::default();
    let link = PathBuf::from(cmd.get_program());
    let mut dirs: Vec<_> = args.iter().filter_map(|arg| switch(arg, "libpath").map(PathBuf::from)).collect();
    if !args.iter().any(|a| switch(a, "ignoreenv").is_some())
        && let Some(lib) = bald_env::get(bald_env::Var::Lib)
    {
        dirs.extend(bald_input_file_name::split_windows_list(&lib));
    }
    let whole = args.iter().any(|a| switch(a, "wholearchive") == Some(""));
    let need_roots = !optional.is_empty() || !globs.is_empty();
    let mut batch = lazy::Batch::default();
    let mut group = None::<Vec<Vec<u8>>>;
    let mut files = Vec::new();
    let mut staged_inputs = None;
    // LINK records /wholearchive paths verbatim in the PGD. Keep stable
    // names across train/use, but never share or replace a live directory.
    let stage = |slot: &mut Option<tempfile::TempDir>, index: usize| -> Result<PathBuf> {
        if slot.is_none() {
            use std::hash::{Hash, Hasher};
            let mut key = std::hash::DefaultHasher::new();
            std::env::current_dir()?.hash(&mut key);
            args.iter()
                .find_map(|a| switch(a, "pgd"))
                .or_else(|| args.iter().find_map(|a| switch(a, "out")))
                .or_else(|| args.iter().copied().find(|s| !s.starts_with(['/', '-'])))
                .hash(&mut key);
            let name = format!("bald-msvc-{:016x}", key.finish());
            *slot = Some(
                tempfile::Builder::new()
                    .prefix(&name)
                    .rand_bytes(0)
                    .tempdir()
                    .with_context(|| format!("cannot reserve MSVC profile staging directory {name}"))?,
            );
        }
        Ok(slot.as_ref().unwrap().path().join(format!("{index}.lib")))
    };
    for (i, &arg) in args.iter().enumerate() {
        if arg.starts_with("--msvc-ltcg=") {
            continue;
        }
        let key = arg.trim_start_matches(['-', '/']).split(':').next().unwrap_or_default().to_ascii_lowercase();
        match key.as_str() {
            "includeoptional" | "includeglob" => continue,
            "start-lib" => {
                ensure!(group.replace(Vec::new()).is_none(), "nested /start-lib");
                continue;
            }
            "end-lib" => {
                let members = group.take().context("unexpected /end-lib")?;
                if !members.is_empty() {
                    let data = library(&mut stats, &link, dir.path(), members.iter().map(Vec::as_slice))?;
                    let path = stage(&mut staged_inputs, i)?;
                    fs::write(&path, &data)?;
                    if need_roots {
                        files.push(data);
                    }
                    cmd.arg(path);
                }
                continue;
            }
            _ => {}
        }
        ensure!(!arg.starts_with("--"), "cannot forward {arg} to Microsoft LINK for profile-guided LTCG");
        let named = switch(arg, "wholearchive").filter(|name| !name.is_empty());
        let name = Path::new(named.unwrap_or(arg));
        if let Some(path) =
            locate(name, if name.extension().is_some_and(|ext| ext.eq_ignore_ascii_case("lib")) { &dirs } else { &[] })
        {
            if let Some(batch) = group.as_mut() {
                batch.push(fs::read(path)?);
                continue;
            }
            use std::io::Read;
            let mut header = [0; 8];
            if fs::File::open(&path)?.read_exact(&mut header).is_ok() && &header == b"!<thin>\n" {
                let staged = stage(&mut staged_inputs, i)?;
                let archive = fs::read(&path)?;
                let force = whole || named.is_some();
                let machine = (!force && cfg!(windows))
                    .then(|| {
                        args.iter().find_map(|arg| {
                            if arg.starts_with(['-', '/']) {
                                return None;
                            }
                            let mut header = [0; 28];
                            fs::File::open(arg).ok()?.read_exact(&mut header).ok()?;
                            lazy::machine(&header)
                        })
                    })
                    .flatten();
                let data = if let Some(machine) = machine
                    && let Some(data) = batch.prepare(machine, i, &path, staged.clone(), &archive)?
                {
                    data
                } else {
                    materialize(&mut stats, &link, dir.path(), &path, &archive, force, |p| Ok(fs::read(p)?))?
                };
                fs::write(&staged, &data)?;
                if need_roots {
                    files.push(data);
                }
                if named.is_some() {
                    cmd.arg(format!("/wholearchive:{}", staged.display()));
                } else {
                    cmd.arg(staged);
                }
                continue;
            }
            if !optional.is_empty() || !globs.is_empty() {
                files.push(fs::read(path)?);
            }
        }
        cmd.arg(arg);
    }
    ensure!(group.is_none(), "missing /end-lib");
    let mut discovery = Discovery::default();
    if need_roots {
        let extra = defaults(&files.iter().map(Vec::as_slice).collect::<Vec<_>>(), &dirs, args.iter().copied())?;
        files.extend(extra);
        discovery.known =
            roots(&mut stats, cmd, dir.path(), &files.iter().map(Vec::as_slice).collect::<Vec<_>>(), optional, globs)?;
    }
    let enabled = need_roots && !args.iter().any(|a| switch(a, "nodefaultlib") == Some(""));
    let search = enabled && (!globs.is_empty() || optional.iter().any(|s| !discovery.known.contains(s)));
    batch.resolve(
        cmd,
        dir.path(),
        &mut stats,
        |p| Ok(fs::read(p)?),
        |_, _| Ok(()),
        (
            search,
            |cmd, log| if enabled { probe::discover(cmd, log, &mut discovery, optional, globs) } else { Ok(false) },
        ),
    )?;
    if args.iter().any(|a| switch(a, "time").is_some()) {
        stats.report();
    }
    if cmd.get_args().map(|a| a.len().saturating_mul(2) + 3).sum::<usize>() + link.as_os_str().len() > 30000 {
        let file = dir.path().join("link.rsp");
        fs::write(&file, response(cmd.get_args())?)?;
        return Ok(Command::new(link)
            .env_remove("LINK")
            .env_remove("_LINK_")
            .arg(format!("@{}", file.display()))
            .status()?);
    }
    Ok(cmd.status()?)
}

pub fn command(link: &Path, dir: &Path, machine: u16, shared: bool) -> Result<Command> {
    ensure!(link.is_absolute(), "MSVC LTCG requires an absolute backend path");
    let mut cmd = std::process::Command::new(link);
    cmd.current_dir(dir).env_remove("LINK").env_remove("_LINK_");
    cmd.args([
        "/nologo",
        match machine {
            0x8664 => "/machine:x64",
            0x14c => "/machine:x86",
            0xaa64 => "/machine:arm64",
            0xa641 => "/machine:arm64ec",
            _ => anyhow::bail!("unsupported MSVC LTCG machine {machine:#x}"),
        },
        "/incremental:no",
        "/ltcg:incremental",
        "/ltcgout:generated.iobj",
        // Wine can spend longer writing the NUL device than a private file.
        // A regular basename also keeps DLL export intermediates off NUL.
        if shared { "/out:stage.dll" } else { "/out:stage.exe" },
        "/noimplib",
    ]);
    Ok(cmd)
}

pub fn generate(
    cmd: &mut Command,
    dir: &Path,
    files: &str,
    paths: &[PathBuf],
    machine: u16,
    eager: bool,
) -> Result<(Option<Vec<u8>>, Vec<u8>)> {
    fs::write(dir.join("inputs.rsp"), files)?;
    if !cmd.get_args().any(|a| a == "@inputs.rsp") {
        cmd.arg("@inputs.rsp");
    }
    let output =
        bald_process_lifetime::child::output(cmd).with_context(|| format!("starting {:?}", cmd.get_program()))?;
    let detail = || {
        let mut text =
            format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        for (staged, original) in files.lines().zip(paths.iter()) {
            let name = staged.trim_start_matches("/wholearchive:");
            if text.contains(name) {
                text.push_str(&format!("\n{name} = {}", original.display()));
            }
        }
        text
    };
    ensure!(output.status.success(), "MSVC LTCG failed ({}): {}", output.status, detail());
    let object = match fs::read(dir.join("generated.iobj")) {
        Ok(mut bytes) => {
            // LINK labels EC code ARM64. Restore its EC identity before building the hybrid code map.
            let at = if bald_coff_archive::is_bigobj(&bytes) { 6 } else { 0 };
            if machine == 0xa641 && bytes.get(at..at + 2) == Some(&0xaa64u16.to_le_bytes()) {
                bytes[at..at + 2].copy_from_slice(&machine.to_le_bytes());
            }
            Some(bytes)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && !eager => None,
        Err(e) => return Err(e).with_context(|| format!("MSVC LTCG did not produce generated.iobj: {}", detail())),
    };
    Ok((object, output.stdout))
}
