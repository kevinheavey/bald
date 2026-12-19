//! Wild's x86-64 ELF integration tests (vendored in `sources/`), judged
//! against GNU ld 2.44: each configuration is linked by GNU ld and by Bald
//! as `ld.bfd`, and Bald must agree with GNU ld on whether the link
//! succeeds, on the tables the loader reads, on Wild's symbol assertions
//! that GNU ld's output satisfies, and on running the program. See README.md.

#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

mod check;
mod directives;
mod elf;
mod link;

use bald_test_support_base::bald_bfd_executable;
use check::LoaderView;
use directives::{Config, parse_configs};
use elf::Elf;
use link::{Build, BuildError, Linker, ObjectCache, Tools};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const ARCH: &str = "x86_64";

enum Outcome {
    Pass {
        notes: Vec<String>,
    },
    /// Not run: a tool or host feature is missing.
    HostSkip(String),
    Fail(String),
}

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/elf_wild_suite")
}

/// `name reason` lines of a reviewed list; `#` starts a comment.
fn read_list(name: &str) -> BTreeMap<String, String> {
    let path = suite_dir().join(name);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let (name, reason) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
            assert!(!reason.trim().is_empty(), "{}: `{name}` has no reason", path.display());
            (name.to_owned(), reason.trim().to_owned())
        })
        .collect()
}

fn tool_works(program: &str, args: &[&str]) -> bool {
    Command::new(program).args(args).output().is_ok_and(|output| output.status.success())
}

/// What the host lacks for `config`, if anything.
fn host_gap(config: &Config, scratch: &Path) -> Option<String> {
    let compiler = if config.compiler.starts_with("clang") { "clang" } else { "gcc" };
    let mut tools = vec![compiler];
    if let directives::Driver::Compiler(driver) = &config.driver {
        tools.push(driver);
    }
    if let Some(tool) = tools.into_iter().find(|tool| !tool_works(tool, &["--version"])) {
        return Some(format!("{tool} is not installed"));
    }
    if !config.requires_compiler_flags.is_empty() {
        let probe = scratch.join(format!("probe-{}.o", config.full_name().replace('/', "-")));
        let mut command = Command::new(compiler);
        command.args(&config.comp_args).args(["-c", "-x", "c", "-", "-o"]).arg(&probe);
        command.args(&config.requires_compiler_flags).stdin(std::process::Stdio::null());
        if !command.output().is_ok_and(|output| output.status.success()) {
            return Some(format!("{compiler} lacks {}", config.requires_compiler_flags.join(" ")));
        }
    }
    if config.requires_thp && !Path::new("/sys/kernel/mm/transparent_hugepage/enabled").exists() {
        return Some("no transparent huge pages".to_owned());
    }
    if let Some(wanted) = &config.requires_glibc_version {
        let version = Command::new("getconf").arg("GNU_LIBC_VERSION").output().ok()?;
        let have = String::from_utf8_lossy(&version.stdout).trim().trim_start_matches("glibc ").to_owned();
        let parse = |text: &str| text.split('.').filter_map(|part| part.parse::<u32>().ok()).collect::<Vec<_>>();
        if parse(&have) < parse(wanted) {
            return Some(format!("glibc {have} is older than {wanted}"));
        }
    }
    None
}

/// Whether GNU ld 2.44 takes `config`'s `RequiresLinkerFlags` on a small link.
fn gnu_ld_accepts(tools: &Tools, config: &Config, scratch: &Path) -> bool {
    let stem = scratch.join(format!("flags-{}", config.full_name().replace('/', "-")));
    let object = stem.with_extension("o");
    let compiled = Command::new("gcc").args(["-c", "-x", "c", "/dev/null", "-o"]).arg(&object).output();
    compiled.is_ok_and(|output| output.status.success())
        && Command::new(&tools.gnu)
            .arg("-shared")
            .args(&config.requires_linker_flags)
            .arg(&object)
            .arg("-o")
            .arg(stem.with_extension("so"))
            .output()
            .is_ok_and(|output| output.status.success())
}

fn first_lines(text: &str) -> String {
    let lines: Vec<&str> = text.lines().take(12).collect();
    lines.join("\n    ")
}

fn run_config(config: &Config, tools: &Tools, scratch: &Path) -> Outcome {
    if let Some(gap) = host_gap(config, scratch) {
        return Outcome::HostSkip(gap);
    }
    if !config.requires_linker_flags.is_empty() && !gnu_ld_accepts(tools, config, scratch) {
        return Outcome::HostSkip(format!("GNU ld 2.44 lacks {}", config.requires_linker_flags.join(" ")));
    }
    let dir = scratch.join(config.full_name());
    let cache = ObjectCache::new(dir.join("objects"));
    let gnu_dir = dir.join("gnu");
    let bald_dir = dir.join("bald");
    let build = |linker, out_dir| Build { config, linker, out_dir, tools, cache: &cache }.link();
    let gnu = build(Linker::Gnu, gnu_dir.clone());
    let bald = build(Linker::Bald, bald_dir.clone());
    let failure = |result: &Result<link::Linked, BuildError>| match result {
        Ok(linked) => Ok(linked.failure.clone()),
        Err(BuildError::Link(why)) => Ok(Some(why.clone())),
        Err(BuildError::Host(why)) => Err(why.clone()),
    };
    let (gnu_failure, bald_failure) = match (failure(&gnu), failure(&bald)) {
        (Ok(gnu), Ok(bald)) => (gnu, bald),
        (Err(why), _) | (_, Err(why)) => {
            return Outcome::Fail(format!("building the inputs failed:\n    {}", first_lines(&why)));
        }
    };
    let mut notes = Vec::new();
    let expects_error = config.expect_error || config.expect_error_wild;
    match (&gnu_failure, &bald_failure) {
        (Some(gnu), Some(_)) => {
            if !expects_error {
                notes.push(format!(
                    "GNU ld and Bald both reject a link Wild expects to succeed: {}",
                    gnu.lines().nth(1).unwrap_or("")
                ));
            }
            return Outcome::Pass { notes };
        }
        (Some(gnu), None) => {
            return Outcome::Fail(format!(
                "GNU ld 2.44 rejects the link, Bald accepts it. GNU ld:\n    {}",
                first_lines(gnu)
            ));
        }
        (None, Some(bald)) => {
            return Outcome::Fail(format!("Bald rejects a link GNU ld 2.44 accepts:\n    {}", first_lines(bald)));
        }
        (None, None) if config.expect_error => {
            notes.push("Wild expects an error, but GNU ld 2.44 links it (and so does Bald)".to_owned());
        }
        (None, None) => {}
    }
    let (gnu, bald) = (gnu.ok().unwrap(), bald.ok().unwrap());
    for section in &config.remove_sections {
        for output in [&gnu.output, &bald.output] {
            let status = Command::new("/opt/bald-test/binutils-2.44/bin/objcopy")
                .args(["--remove-section", section])
                .arg(output)
                .status();
            if !status.is_ok_and(|status| status.success()) {
                return Outcome::Fail(format!("objcopy --remove-section {section} {} failed", output.display()));
            }
        }
    }
    if !gnu.output.is_file() {
        // `-o /dev/null`: nothing to inspect or run.
        return Outcome::Pass { notes };
    }
    let read = |path: &Path| Elf::read(path);
    let (gnu_elf, bald_elf) = match (read(&gnu.output), read(&bald.output)) {
        (Ok(gnu), Ok(bald)) => (gnu, bald),
        (Err(why), _) => return Outcome::Fail(format!("GNU ld's output: {why}")),
        (_, Err(why)) => return Outcome::Fail(format!("Bald's output: {why}")),
    };
    let mut failures = Vec::new();
    let gnu_dir = gnu_dir.display().to_string();
    let bald_dir = bald_dir.display().to_string();
    let views =
        (LoaderView::of(&gnu_elf, &[(&gnu_dir, "$OUT_DIR")]), LoaderView::of(&bald_elf, &[(&bald_dir, "$OUT_DIR")]));
    match views {
        (Ok(gnu), Ok(bald)) => failures.extend(LoaderView::differences(&gnu, &bald)),
        (Err(why), _) | (_, Err(why)) => failures.push(why),
    }
    let (assertion_failures, unchecked) = check::assertions(&config.assertions, &gnu_elf, &bald_elf);
    failures.extend(assertion_failures);
    notes.extend(unchecked.into_iter().map(|what| format!("not checked: {what}")));
    if config.run {
        let runner = config.run_dyn_sym.as_deref().map(|symbol| (tools.dlopen_runner.as_path(), symbol));
        for (who, output) in [("GNU ld", &gnu.output), ("Bald", &bald.output)] {
            match link::run(output, runner) {
                Ok(ran) if ran.code == Some(42) => {}
                Ok(ran) => failures.push(format!(
                    "{who}'s program exits {} instead of 42{}",
                    ran.code.map_or_else(|| "by a signal".to_owned(), |code| code.to_string()),
                    if ran.output.is_empty() { String::new() } else { format!(": {}", first_lines(&ran.output)) }
                )),
                Err(why) => failures.push(format!("{who}'s program: {why}")),
            }
        }
    }
    if failures.is_empty() { Outcome::Pass { notes } } else { Outcome::Fail(failures.join("\n    ")) }
}

fn tools(scratch: &Path) -> Option<Tools> {
    let gnu = PathBuf::from("/opt/bald-test/binutils-2.44/bin/ld.bfd");
    if !gnu.exists() {
        eprintln!("skipping: GNU ld 2.44 is not at {}", gnu.display());
        return None;
    }
    let runner = scratch.join("dlopen-runner");
    let source = scratch.join("dlopen-runner.c");
    std::fs::write(
        &source,
        "#include <dlfcn.h>\n#include <stdio.h>\nint main(int argc, char **argv) {\n  (void)argc;\n  \
         void *library = dlopen(argv[1], RTLD_NOW);\n  if (!library) { fprintf(stderr, \"%s\\n\", dlerror()); return 100; }\n  \
         int (*entry)(void) = (int (*)(void))dlsym(library, argv[2]);\n  \
         if (!entry) { fprintf(stderr, \"%s\\n\", dlerror()); return 101; }\n  return entry();\n}\n",
    )
    .unwrap();
    let built = Command::new("gcc").arg(&source).arg("-o").arg(&runner).arg("-ldl").status();
    assert!(built.is_ok_and(|status| status.success()), "build the dlopen runner");
    Some(Tools {
        gnu,
        bald: bald_bfd_executable(),
        lld: which("ld.lld").unwrap_or_else(|| PathBuf::from("ld.lld")),
        dlopen_runner: runner,
    })
}

#[test]
fn wild_x86_64_elf_suite() {
    let started = Instant::now();
    let temp = tempfile::Builder::new().prefix("bald-wild-suite").tempdir().unwrap();
    // BALD_WILD_SUITE_KEEP=1 keeps the inputs and outputs for a rerun by hand.
    let (scratch, _temp) = if std::env::var_os("BALD_WILD_SUITE_KEEP").is_some() {
        let kept = temp.keep();
        eprintln!("keeping {}", kept.display());
        (kept, None)
    } else {
        (temp.path().to_owned(), Some(temp))
    };
    let scratch = scratch.as_path();
    disable_core_dumps();
    let Some(tools) = tools(scratch) else { return };
    let skips = read_list("skips.txt");
    let known = read_list("known-failures.txt");
    let filter = std::env::var("BALD_WILD_SUITE_FILTER").ok();

    let sources = suite_dir().join("sources");
    let mut configs = Vec::new();
    let mut other_arch = 0;
    let mut tests: Vec<PathBuf> = std::fs::read_dir(&sources).unwrap().map(|entry| entry.unwrap().path()).collect();
    tests.sort();
    for dir in tests.iter().filter(|dir| dir.is_dir() && !dir.ends_with("common")) {
        let test = dir.file_name().unwrap().to_string_lossy().into_owned();
        let primary = ["c", "cc", "s"].iter().map(|ext| dir.join(format!("{test}.{ext}"))).find(|path| path.exists());
        let primary = primary.unwrap_or_else(|| panic!("{} has no primary source", dir.display()));
        for config in parse_configs(&test, &primary).unwrap_or_else(|error| panic!("{error}")) {
            if !config.supports(ARCH) {
                other_arch += 1;
            } else if filter.as_ref().is_none_or(|filter| config.full_name().contains(filter.as_str())) {
                configs.push(config);
            }
        }
    }

    let mut problems = Vec::new();
    if filter.is_none() {
        let names: BTreeSet<String> = configs.iter().map(Config::full_name).collect();
        for (list, entries) in [("skips.txt", &skips), ("known-failures.txt", &known)] {
            for name in entries.keys().filter(|name| !names.contains(*name)) {
                problems.push(format!("{list}: `{name}` names no x86_64 configuration"));
            }
        }
    }

    let next = AtomicUsize::new(0);
    let results = bald_par::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(8, usize::from).min(configs.len().max(1));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(config) = configs.get(index) else { break };
                    let name = config.full_name();
                    let outcome = if skips.contains_key(&name) {
                        None
                    } else if !config.unsupported.is_empty() {
                        Some(Outcome::Fail(format!(
                            "needs {}; add a reviewed entry to skips.txt",
                            config.unsupported.join(", ")
                        )))
                    } else {
                        Some(run_config(config, &tools, scratch))
                    };
                    results.with(|results| results.push((index, outcome)));
                }
            });
        }
    });
    let mut results = results.into_inner();
    results.sort_by_key(|(index, _)| *index);

    let (mut passed, mut skipped, mut known_failures, mut host_skipped) = (0, 0, 0, 0);
    for (index, outcome) in results {
        let config = &configs[index];
        let name = config.full_name();
        match outcome {
            None => {
                skipped += 1;
                eprintln!("skipping: elf/{ARCH}/{name}: {}", skips[&name]);
            }
            Some(Outcome::HostSkip(why)) => {
                host_skipped += 1;
                eprintln!("skipping: elf/{ARCH}/{name}: {why}");
            }
            Some(Outcome::Pass { notes }) => {
                if let Some(reason) = known.get(&name) {
                    problems.push(format!("elf/{ARCH}/{name}: passes but known-failures.txt lists it ({reason})"));
                } else {
                    passed += 1;
                }
                for note in notes {
                    eprintln!("note: elf/{ARCH}/{name}: {note}");
                }
            }
            Some(Outcome::Fail(why)) => match known.get(&name) {
                Some(reason) => {
                    known_failures += 1;
                    eprintln!("known failure: elf/{ARCH}/{name}: {reason}\n    {}", why.lines().next().unwrap_or(""));
                }
                None => problems.push(format!("elf/{ARCH}/{name}: {why}")),
            },
        }
    }
    eprintln!(
        "wild suite: {} x86_64 configurations: {passed} pass, {known_failures} known failures, {skipped} reviewed skips, \
         {host_skipped} skipped for the host, {} failures; {other_arch} configurations are for other \
         architectures; {:.1} s",
        configs.len(),
        problems.len(),
        started.elapsed().as_secs_f64()
    );
    assert!(problems.is_empty(), "{} problems:\n{}", problems.len(), problems.join("\n"));
}

fn which(program: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path).map(|dir| dir.join(program)).find(|candidate| candidate.is_file())
}

/// The programs under test crash on purpose in some failures; their core
/// dumps would only slow the run down.
fn disable_core_dumps() {
    let limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    // SAFETY: setrlimit reads `limit` and changes only this process's limit,
    // which the programs it starts inherit.
    unsafe { libc::setrlimit(libc::RLIMIT_CORE, &limit) };
}
