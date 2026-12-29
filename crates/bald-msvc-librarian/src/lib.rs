//! Translate lazy inputs for the explicitly selected Microsoft LINK.
//! Use the same tool in librarian mode so the index includes /GL names.
use anyhow::{Context, Result, ensure};
use bald_coff_archive::{Archive, Member, is_archive};
use bald_symbol_pattern::Pattern;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn library<'a>(link: &Path, dir: &Path, members: impl IntoIterator<Item = &'a [u8]>) -> Result<Vec<u8>> {
    let work = tempfile::tempdir_in(dir)?;
    let mut list = String::new();
    for (i, bytes) in members.into_iter().enumerate() {
        let name = format!("{i}.obj");
        fs::write(work.path().join(&name), bytes)?;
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
    let out = bald_process_lifetime::child::output(&mut cmd)?;
    ensure!(
        out.status.success(),
        "MSVC librarian failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(fs::read(work.path().join("group.lib"))?)
}

pub fn materialize<'a>(
    link: &Path,
    dir: &Path,
    path: &Path,
    data: &[u8],
    mut load: impl FnMut(&Path) -> Result<&'a [u8]>,
) -> Result<Vec<u8>> {
    let mut members = Vec::new();
    for (_, m) in Archive::parse_serial(data)?.members {
        if let Member::Thin(external) = m {
            members.push(load(&path.parent().unwrap_or(Path::new("")).join(external))?);
        }
    }
    library(link, dir, members)
}

pub fn roots(cmd: &mut Command, dir: &Path, inputs: &[&[u8]], optional: &[String], globs: &[String]) -> Result<()> {
    if optional.is_empty() && globs.is_empty() {
        return Ok(());
    }
    let patterns: Vec<_> = globs.iter().map(|p| Pattern::parse(p)).collect();
    let mut selected = BTreeSet::new();
    let mut eager = BTreeSet::new();
    let mut collect = |data: &[u8], lazy: bool| -> Result<()> {
        for (name, _) in Archive::parse_serial(data)?.index {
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
        collect(&library(Path::new(cmd.get_program()), dir, objects)?, false)?;
    }
    for name in selected.difference(&eager) {
        ensure!(!name.contains(['\0', '"']), "invalid MSVC include name");
        cmd.arg(format!("/include:{name}"));
    }
    Ok(())
}

/// Preserve the lifetime of staged archives through LINK's profile invocation.
pub fn profile(
    cmd: &mut Command,
    args: &[&str],
    optional: &[String],
    globs: &[String],
) -> Result<std::process::ExitStatus> {
    let dir = tempfile::tempdir()?;
    let link = PathBuf::from(cmd.get_program());
    let mut group = None::<Vec<Vec<u8>>>;
    let mut files = Vec::new();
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
                    let data = library(&link, dir.path(), members.iter().map(Vec::as_slice))?;
                    let path = dir.path().join(format!("{i}.lib"));
                    fs::write(&path, &data)?;
                    files.push(data);
                    cmd.arg(path);
                }
                continue;
            }
            _ => {}
        }
        ensure!(!arg.starts_with("--"), "cannot forward {arg} to Microsoft LINK for profile-guided LTCG");
        let path = Path::new(arg);
        if path.is_file() {
            if let Some(batch) = group.as_mut() {
                batch.push(fs::read(path)?);
                continue;
            }
            use std::io::Read;
            let mut header = [0; 8];
            if fs::File::open(path)?.read_exact(&mut header).is_ok() && &header == b"!<thin>\n" {
                let data = fs::read(path)?;
                let mut members = Vec::new();
                for (_, member) in Archive::parse_serial(&data)?.members {
                    if let Member::Thin(name) = member {
                        members.push(fs::read(path.parent().unwrap_or(Path::new("")).join(name))?);
                    }
                }
                let data = library(&link, dir.path(), members.iter().map(Vec::as_slice))?;
                let staged = dir.path().join(format!("{i}.lib"));
                fs::write(&staged, &data)?;
                files.push(data);
                cmd.arg(staged);
                continue;
            }
            if !optional.is_empty() || !globs.is_empty() {
                files.push(fs::read(path)?);
            }
        }
        cmd.arg(arg);
    }
    ensure!(group.is_none(), "missing /end-lib");
    roots(cmd, dir.path(), &files.iter().map(Vec::as_slice).collect::<Vec<_>>(), optional, globs)?;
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
    cmd.arg("@inputs.rsp");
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
