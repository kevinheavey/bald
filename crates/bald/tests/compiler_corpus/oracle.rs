//! Execution checks for the pinned GCC programs. Keep in sync with compiler_gcc.checked_output.
use super::logged;
use anyhow::{Context, Result, ensure};
use regex_lite::Regex;
use serde::Deserialize;
use std::{collections::HashMap, fs, path::Path, process::Command};

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Expectation {
    // As in Python's subprocess, a negative value denotes a Unix signal.
    status: i32,
    output: Output,
    contains: Vec<String>,
    pointer: Option<String>,
}

#[derive(Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Output {
    #[default]
    Exact,
    Pointers,
    Atomic,
    Asan,
    Ubsan,
}

impl Expectation {
    pub(super) fn run(&self, dir: &Path, step: &str, timeout: u32) -> Result<Vec<u8>> {
        let exit = logged(dir, step, &mut Command::new("./app"), timeout)?;
        let status = exit.code();
        #[cfg(unix)]
        let status = status.or_else(|| std::os::unix::process::ExitStatusExt::signal(&exit).map(|n| -n));
        ensure!(status == Some(self.status), "{step} {exit}, expected status {}", self.status);
        let raw = fs::read(dir.join(format!("{step}.log")))?;
        for marker in &self.contains {
            ensure!(std::str::from_utf8(&raw)?.contains(marker), "missing diagnostic {marker:?}");
        }
        match self.output {
            Output::Exact => Ok(raw),
            Output::Pointers => pointers(std::str::from_utf8(&raw)?, self.pointer.as_deref()),
            Output::Atomic => atomic(std::str::from_utf8(&raw)?),
            Output::Ubsan => {
                // Memory dumps vary with ASLR. Compare all diagnostic locations, messages and notes.
                let lines: Vec<_> = std::str::from_utf8(&raw)?
                    .split('\n')
                    .filter(|line| line.contains(": runtime error:") || line.contains(": note:"))
                    .collect();
                pointers(&lines.join("\n"), None)
            }
            Output::Asan => {
                // Paths, PCs and build IDs in the backtrace differ between linkers.
                let text = std::str::from_utf8(&raw)?;
                let headers = Regex::new(r"ERROR: AddressSanitizer: ([-a-z]+) on address")?;
                let accesses = Regex::new(r"(?m)^(READ|WRITE) of size ([0-9]+) at ")?;
                let mut headers = headers.captures_iter(text);
                let mut accesses = accesses.captures_iter(text);
                let header = headers.next().context("missing ASan report")?;
                let access = accesses.next().context("missing ASan access")?;
                ensure!(
                    headers.next().is_none() && accesses.next().is_none() && text.contains("==ABORTING"),
                    "expected one complete ASan report"
                );
                Ok(format!("{} {} {}", &header[1], &access[1], &access[2]).into_bytes())
            }
        }
    }
}

// Number addresses in order of first use. A change to pointer equality changes the output.
fn pointers(text: &str, pattern: Option<&str>) -> Result<Vec<u8>> {
    let mut ids = HashMap::new();
    let mut output = String::new();
    let mut end = 0;
    let pattern = Regex::new(pattern.unwrap_or(r"(0x[0-9a-f]{10,16})\b"))?;
    for captures in pattern.captures_iter(text) {
        let m = captures.get(1).context("missing pointer capture")?;
        output.push_str(&text[end..m.start()]);
        let next = ids.len();
        let id = ids.entry(m.as_str()).or_insert(next);
        output.push_str(&format!("<ptr{id}>"));
        end = m.end();
    }
    ensure!(!ids.is_empty(), "expected pointer output");
    output.push_str(&text[end..]);
    Ok(output.into_bytes())
}

// GCC's c11-atomic-exec-5.c permits either result of a race. Check every
// iteration and compare the ordered subtest names, ignoring only the split.
fn atomic(text: &str) -> Result<Vec<u8>> {
    let pattern = Regex::new(r"^([a-z0-9_]+) \(a\) ([0-9]+) pass, 0 fail; \(b\) ([0-9]+) pass, 0 fail$")?;
    let mut names = Vec::new();
    for line in text.lines() {
        let parts = pattern.captures(line).context("invalid atomic counts")?;
        let a: u32 = parts[2].parse()?;
        let b: u32 = parts[3].parse()?;
        ensure!(a.checked_add(b) == Some(10000), "wrong atomic iteration count");
        names.push(parts[1].to_string());
    }
    ensure!(names.len() == 95, "wrong atomic subtest count");
    Ok(names.join("\n").into_bytes())
}
