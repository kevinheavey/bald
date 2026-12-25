//! Stands in for `link.exe` in a Visual Studio installation (see README.md).
//!
//! `run.py` compiles this with `rustc`, renames each `link.exe` to
//! `link-real.exe`, and puts this and `shim.cfg` beside it. It has no other
//! configuration, as vcpkg clears the environment of what it builds.
//!
//! `mode=link` runs the real linker, then Bald and lld-link on the same inputs
//! with their outputs elsewhere. `mode=bald` runs only Bald: nothing in this mode
//! starts the real linker for a link, so a build cannot fall back to it.
//! `lib.exe`, `dumpbin.exe` and `editbin.exe` start `link.exe` with `/lib`, `/dump`
//! or `/edit`, which goes to the real one in both modes.
//!
//! Every link leaves a directory in `log` with `record.json`, and `done` last.

use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio, exit};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[cfg(windows)]
fn pass_on(command: &mut Command) {
    // The exact text that the build wrote: quoting again could hide a parsing bug.
    use std::ffi::OsString;
    use std::os::windows::ffi::OsStringExt;
    use std::os::windows::process::CommandExt;
    unsafe extern "system" {
        fn GetCommandLineW() -> *const u16;
    }
    let mut text = Vec::new();
    let mut at = unsafe { GetCommandLineW() };
    while unsafe { *at } != 0 {
        text.push(unsafe { *at });
        at = unsafe { at.add(1) };
    }
    // The program's name ends at a space outside quotes.
    let mut quoted = false;
    let end = text.iter().position(|&c| {
        quoted ^= c == u16::from(b'"');
        !quoted && (c == u16::from(b' ') || c == u16::from(b'\t'))
    });
    command.raw_arg(OsString::from_wide(&text[end.unwrap_or(text.len())..]));
}

#[cfg(not(windows))]
fn pass_on(command: &mut Command) {
    command.args(std::env::args_os().skip(1));
}

/// Windows' rules for quotes and backslashes, with newlines as spaces.
fn split(text: &str) -> Vec<String> {
    let (mut out, mut word, mut open, mut quoted) = (Vec::new(), String::new(), false, false);
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                let mut count = 1;
                while chars.next_if_eq(&'\\').is_some() {
                    count += 1;
                }
                open = true;
                if chars.peek() == Some(&'"') {
                    word.extend(std::iter::repeat_n('\\', count / 2));
                    if count % 2 == 1 {
                        word.push('"');
                        chars.next();
                    }
                } else {
                    word.extend(std::iter::repeat_n('\\', count));
                }
            }
            '"' => {
                open = true;
                if quoted && chars.next_if_eq(&'"').is_some() {
                    word.push('"');
                } else {
                    quoted = !quoted;
                }
            }
            c if c.is_whitespace() && !quoted => {
                if open {
                    out.push(std::mem::take(&mut word));
                    open = false;
                }
            }
            c => {
                open = true;
                word.push(c);
            }
        }
    }
    if open {
        out.push(word);
    }
    out
}

fn quote(word: &str) -> String {
    if !word.is_empty() && !word.contains([' ', '\t', '"']) {
        return word.to_owned();
    }
    let (mut out, mut slashes) = (String::from("\""), 0);
    for c in word.chars() {
        if c == '\\' {
            slashes += 1;
        } else {
            if c == '"' {
                out.extend(std::iter::repeat_n('\\', slashes + 1));
            }
            slashes = 0;
        }
        out.push(c);
    }
    out.extend(std::iter::repeat_n('\\', slashes));
    out.push('"');
    out
}

fn read_text(path: &Path) -> String {
    let bytes = fs::read(path).unwrap_or_default();
    match bytes.as_slice() {
        [0xFF, 0xFE, rest @ ..] => {
            let units: Vec<u16> = rest.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
            String::from_utf16_lossy(&units)
        }
        [0xEF, 0xBB, 0xBF, rest @ ..] => String::from_utf8_lossy(rest).into_owned(),
        rest => String::from_utf8_lossy(rest).into_owned(),
    }
}

fn expand(words: impl Iterator<Item = String>, depth: usize, out: &mut Vec<String>) {
    for word in words {
        match word.strip_prefix('@') {
            Some(path) if depth < 8 => expand(split(&read_text(Path::new(path))).into_iter(), depth + 1, out),
            _ => out.push(word),
        }
    }
}

/// `/Name:value` as a lower-case name and its value.
fn option(word: &str) -> Option<(String, Option<&str>)> {
    let rest = word.strip_prefix(['/', '-'])?;
    let (name, value) = match rest.split_once(':') {
        Some((name, value)) => (name, Some(value)),
        None => (rest, None),
    };
    Some((name.to_ascii_lowercase(), value))
}

/// Options that name a file to write.
const OUTPUTS: &[&str] = &["out", "pdb", "implib", "map", "lldmap", "manifestfile", "pdbstripped", "ilk", "tlbout", "idlout", "winmdfile"];
/// Options that name a file to read, which `/reproduce` leaves out or a build deletes.
const INPUTS: &[&str] = &["def", "manifestinput", "natvis", "order", "stub", "sourcelink", "assemblyresource"];

fn leaf(path: &str) -> &str {
    path.rsplit(['/', '\\']).next().unwrap_or(path)
}

/// The command with every output in `side`.
/// Link again with link.exe and copy the inputs that it names, when LLD could not: it refuses `/GL` objects.
///
/// `/linkreprofullpathrsp` lists what the command line names and the type databases, and `/verbose:lib` the libraries
/// that objects ask for. Files outside `top`, which are Visual Studio's and the SDK's, are only named.
fn list_inputs(real: &Path, words: &[String], dll: bool, log: &Path, top: &Path) -> Option<Vec<String>> {
    let (side, full) = (log.join("list"), log.join("full.rsp"));
    fs::create_dir_all(&side).ok()?;
    let mut arguments = redirect(words, &side, dll);
    arguments.extend([format!("/linkreprofullpathrsp:{}", full.display()), "/verbose:lib".to_owned()]);
    let response = log.join("list.rsp");
    fs::write(&response, arguments.iter().map(|w| quote(w) + "\r\n").collect::<String>()).ok()?;
    let done = Command::new(real).arg(format!("@{}", response.display())).stdin(Stdio::null()).output().ok()?;
    let _ = fs::write(log.join("list.txt"), &done.stdout);
    let _ = fs::remove_dir_all(&side);
    if !done.status.success() || !full.exists() {
        return None;
    }
    let mut named = Vec::new();
    for word in split(&read_text(&full)) {
        named.push(match option(&word) {
            // The same path twice, with `=` between.
            Some((name, Some(value))) if name == "pdbmap" => value[..value.len() / 2].to_owned(),
            Some((name, Some(value))) if name == "manifestinput" => value.split(',').next().unwrap_or(value).to_owned(),
            Some((_, value)) => value?.to_owned(),
            None => word,
        });
    }
    let said = String::from_utf8_lossy(&done.stdout);
    named.extend(said.lines().filter_map(|l| Some(l.trim().strip_prefix("Searching ")?.strip_suffix(':')?.to_owned())));
    let (mut seen, mut found) = (std::collections::HashSet::new(), Vec::new());
    let inside = top.display().to_string().to_lowercase() + "\\";
    fs::create_dir_all(log.join("inputs")).ok()?;
    for path in named {
        // `/verbose:lib` says a relative path as the command line has it.
        let path = std::path::absolute(&path).ok()?.display().to_string();
        if !seen.insert(path.to_lowercase()) {
            continue;
        }
        if !Path::new(&path).is_file() {
            // link.exe can do without a type database, and nothing else.
            if path.to_lowercase().ends_with(".pdb") {
                continue;
            }
            return None;
        }
        if path.to_lowercase().starts_with(&inside) {
            fs::copy(&path, log.join("inputs").join(found.len().to_string())).ok()?;
        }
        found.push(path);
    }
    Some(found)
}

fn redirect(words: &[String], side: &Path, dll: bool) -> Vec<String> {
    let mut out: Vec<String> = words
        .iter()
        .map(|word| match option(word) {
            Some((name, Some(value))) if OUTPUTS.contains(&name.as_str()) && !value.is_empty() => {
                let at = value.strip_prefix('@').unwrap_or(value);
                format!("/{name}:{}", side.join(leaf(at)).display())
            }
            _ => word.clone(),
        })
        .collect();
    if !words.iter().any(|w| matches!(option(w), Some((name, Some(_))) if name == "out")) {
        out.push(format!("/out:{}", side.join(default_name(words, dll)).display()));
    }
    out
}

fn default_name(words: &[String], dll: bool) -> String {
    let first = words.iter().find(|w| option(w).is_none()).map_or("a", |w| leaf(w));
    let stem = first.rsplit_once('.').map_or(first, |(stem, _)| stem);
    format!("{stem}.{}", if dll { "dll" } else { "exe" })
}

fn json(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            c if u32::from(c) < 32 => write!(out, "\\u{:04x}", u32::from(c)).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_list(words: &[String]) -> String {
    format!("[{}]", words.iter().map(|w| json(w)).collect::<Vec<_>>().join(", "))
}

fn fail(message: &str) -> ! {
    eprintln!("link shim: {message}");
    exit(119)
}

fn main() {
    let program = std::env::current_exe().unwrap_or_else(|e| fail(&e.to_string()));
    let beside = program.parent().unwrap_or_else(|| fail("no directory"));
    let real = beside.join(if cfg!(windows) { "link-real.exe" } else { "link-real" });
    let config = fs::read_to_string(beside.join("shim.cfg")).unwrap_or_else(|e| fail(&format!("shim.cfg: {e}")));
    let get = |key: &str| {
        config.lines().find_map(|l| l.strip_prefix(key)?.strip_prefix('=')).map(|v| v.trim().to_owned())
            .unwrap_or_else(|| fail(&format!("shim.cfg lacks {key}")))
    };
    let forward = |to: &Path| {
        let mut command = Command::new(to);
        pass_on(&mut command);
        command.status().unwrap_or_else(|e| fail(&format!("{}: {e}", to.display()))).code().unwrap_or(120)
    };

    let mut words = Vec::new();
    expand(std::env::args_os().skip(1).map(|w| w.to_string_lossy().into_owned()), 0, &mut words);
    let tool = words.first().and_then(|w| option(w)).is_some_and(|(n, _)| matches!(n.as_str(), "lib" | "dump" | "edit"));
    let inputs = |w: &String| option(w).is_none() || option(w).is_some_and(|(n, _)| n == "def" || n == "wholearchive");
    if tool || !words.iter().any(inputs) {
        // An archive, a dump, or a question such as Meson's for the version: not a link.
        exit(forward(&real));
    }

    let dll = words.iter().any(|w| matches!(option(w), Some((name, None)) if name == "dll"));
    let output = words.iter().rev()
        .find_map(|w| option(w).filter(|(n, _)| n == "out").and_then(|(_, v)| v.map(str::to_owned)))
        .unwrap_or_else(|| default_name(&words, dll));
    let here = std::env::current_dir().unwrap_or_default();
    let started = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let log = PathBuf::from(get("log")).join(format!("{started}-{}", std::process::id()));
    fs::create_dir_all(&log).unwrap_or_else(|e| fail(&format!("{}: {e}", log.display())));
    let mode = get("mode");

    let mut record = String::from("{\n");
    let mut field = |name: &str, value: String| {
        writeln!(record, "  {}: {value},", json(name)).unwrap();
    };
    field("mode", json(&mode));
    field("linker", json(&real.display().to_string()));
    field("cwd", json(&here.display().to_string()));
    field("output", json(&here.join(&output).display().to_string()));
    field("arguments", json_list(&words));
    for name in ["LIB", "LINK", "_LINK_"] {
        field(name, json(&std::env::var(name).unwrap_or_default()));
    }

    let clock = Instant::now();
    let status = match mode.as_str() {
        "link" => forward(&real),
        "bald" => forward(Path::new(&get("bald"))),
        other => fail(&format!("mode {other}")),
    };
    field("status", status.to_string());
    field("seconds", format!("{:.3}", clock.elapsed().as_secs_f64()));

    if mode == "link" {
        // Try to compile and the like: compare only whether the link succeeds.
        let place = here.join(&output).display().to_string().to_ascii_lowercase();
        let probe = ["cmakefiles\\cmake", "cmakescratch", "trycompile", "meson-private", "conftest"].iter().any(|p| place.contains(p));
        field("probe", probe.to_string());
        if status == 0 && !probe {
            let side = log.join("link");
            let _ = fs::create_dir_all(&side);
            let mut keep = vec![(output.clone(), None)];
            for word in &words {
                if let Some((name, Some(value))) = option(word) {
                    if OUTPUTS.contains(&name.as_str()) && !value.is_empty() {
                        keep.push((value.trim_start_matches('@').to_owned(), None));
                    }
                    if INPUTS.contains(&name.as_str()) {
                        let file = value.split(',').next().unwrap_or(value).to_owned();
                        keep.push((file, Some(log.join("options"))));
                    }
                }
            }
            for extension in ["pdb", "lib"] {
                // A program can stand beside the library of a DLL of the same name.
                let file = Path::new(&output).with_extension(extension);
                let written = fs::metadata(here.join(&file)).and_then(|m| m.modified());
                if written.is_ok_and(|t| t.duration_since(UNIX_EPOCH).is_ok_and(|t| t.as_nanos() >= started)) {
                    keep.push((file.display().to_string(), None));
                }
            }
            let mut read = Vec::new();
            for (file, into) in keep {
                let from = here.join(&file);
                let to = match &into {
                    Some(into) => {
                        read.push(from.display().to_string());
                        let _ = fs::create_dir_all(into);
                        into.join(format!("{}-{}", read.len() - 1, leaf(&file)))
                    }
                    None => side.join(leaf(&file)),
                };
                let _ = fs::copy(from, to);
            }
            field("option_files", json_list(&read));
        }
        let mut reproduced = true;
        for name in ["bald", "lld"] {
            if status != 0 && name == "lld" {
                continue;
            }
            let side = log.join(name);
            let _ = fs::create_dir_all(&side);
            let mut arguments = redirect(&words, &side, dll);
            if name == "lld" {
                // Of .NET assemblies. The others ignore these, and LLD takes them for files.
                arguments.retain(|w| !option(w).is_some_and(|(n, _)| n.starts_with("assembly") && n != "assemblydebug"));
            }
            if !probe && status == 0 && name == "lld" {
                arguments.push(format!("/reproduce:{}", log.join("inputs.tar").display()));
            }
            let response = log.join(format!("{name}.rsp"));
            let text: String = arguments.iter().map(|w| quote(w) + "\r\n").collect();
            let _ = fs::write(&response, text);
            let printed = fs::File::create(log.join(format!("{name}.txt"))).unwrap_or_else(|e| fail(&e.to_string()));
            let clock = Instant::now();
            let result = Command::new(get(name))
                .arg(format!("@{}", response.display()))
                .stdin(Stdio::null())
                .stdout(printed.try_clone().unwrap_or_else(|e| fail(&e.to_string())))
                .stderr(printed)
                .status();
            let result = result.map_or(-1, |s| s.code().unwrap_or(120));
            field(&format!("{name}_status"), result.to_string());
            reproduced = result == 0;
            field(&format!("{name}_seconds"), format!("{:.3}", clock.elapsed().as_secs_f64()));
            // Without /LTCG too: link.exe turns that on when it reads a /GL object.
            let said = fs::read(log.join(format!("{name}.txt"))).unwrap_or_default();
            if name == "bald" && !probe && status == 0 && String::from_utf8_lossy(&said).contains("error: C2 ") {
                // To say why Bald refused the object that C2 made: an incremental link of link.exe keeps it.
                let side = log.join("c2");
                let _ = fs::create_dir_all(&side);
                let mut arguments = redirect(&words, &side, dll);
                arguments.retain(|w| !option(w).is_some_and(|(n, _)| matches!(n.as_str(), "opt" | "incremental" | "ltcg")));
                arguments.extend(["/ltcg:incremental".to_owned(), format!("/ltcgout:{}", side.join("c2.iobj").display())]);
                let response = log.join("c2.rsp");
                let text: String = arguments.iter().map(|w| quote(w) + "\r\n").collect();
                let _ = fs::write(&response, text);
                let printed = fs::File::create(log.join("c2.txt")).unwrap_or_else(|e| fail(&e.to_string()));
                let _ = Command::new(&real).arg(format!("@{}", response.display())).stdin(Stdio::null()).stdout(printed).status();
            }
        }
        if status == 0 && !probe && !reproduced {
            let top = log.parent().and_then(Path::parent).unwrap_or_else(|| fail("no directory for the log"));
            if let Some(found) = list_inputs(&real, &words, dll, &log, top) {
                field("listed", json_list(&found));
            }
        }
    }
    record.push_str("  \"schema\": 1\n}\n");
    fs::write(log.join("record.json"), record).unwrap_or_else(|e| fail(&e.to_string()));
    let _ = fs::File::create(log.join("done")).map(|mut f| f.write_all(b""));
    exit(status)
}
