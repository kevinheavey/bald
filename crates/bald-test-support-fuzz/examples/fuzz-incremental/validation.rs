//! Fixed seeds and short prefixes of the incremental generator. A replay
//! uses a fresh directory, a new process per link and a separate validator
//! process for each current and stale image. Only the linker sees its cache.
use super::model::{Unit, add_foreign_call, apply_edit, entry_source, generate};
use super::verdict;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Rng, checked, run};
use std::fs;
use std::path::Path;
use std::process::Command;

type Step = (&'static str, &'static str);
const CALLS: &[Step] = &[("foreign_call", "replace"), ("drop_root", "replace")];
const HISTORIES: &[(u64, &[Step])] = &[
    (22, CALLS),
    (38, CALLS),
    (68, CALLS),
    (31, &[("add_call", "replace"), ("drop_call", "replace")]),
    (72, &[("const", "patch"), ("body", "replace")]),
    // A data shrink, a change to an element other than the one the program
    // reads, a binding change forcing a full link and a successful retry.
    (54, &[("data_size", "replace"), ("data_value", "replace"), ("binding", "full"), ("data_value", "patch")]),
    (768, &[("data_value", "patch"), ("data_size", "replace"), ("body", "replace"), ("body", "replace")]),
    // The first alignment edit changes no object bytes. The next edit
    // changes 45 to 0 and GCC emits NOBITS in place of initialized data.
    (847, &[("align", "null"), ("data_value", "replace")]),
    // This alignment change forces a move. Adding an unreferenced data
    // section afterwards must leave the preceding image valid as well.
    (943, &[("align", "replace"), ("add_data", "replace")]),
];

fn sources(units: &[Unit], roots: &[String]) -> Vec<String> {
    units.iter().map(Unit::source).chain([entry_source(roots)]).collect()
}

fn sequence(seed: u64, steps: &[Step]) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed);
    let (mut units, mut roots) = generate(&mut rng);
    let mut states = vec![sources(&units, &roots)];
    for &(expected, _) in steps {
        let edit = match expected {
            "foreign_call" => {
                assert!(units.iter().all(|u| u.data.is_empty()));
                add_foreign_call(&mut units, &mut rng).1
            }
            "drop_root" => {
                roots.truncate(1);
                "drop_root"
            }
            _ => apply_edit(&mut units, &mut rng).1,
        };
        assert_eq!(edit, expected, "seed {seed}, step {}", states.len());
        let next = sources(&units, &roots);
        assert_ne!(states.last().unwrap(), &next, "seed {seed}, empty edit {edit}");
        states.push(next);
    }
    states
}

#[test]
fn saved_validator_seeds_still_generate_the_declared_edits() {
    for &(seed, steps) in HISTORIES {
        sequence(seed, steps);
    }
}

fn compile(dir: &Path, i: usize, source: &str) -> Result<()> {
    let file = format!("{i}.c");
    fs::write(dir.join(&file), source)?;
    checked(
        Command::new("gcc").current_dir(dir).args([
            "-O0",
            "-c",
            "-ffunction-sections",
            "-fdata-sections",
            "-fno-pic",
            "-fno-pie",
            "-fno-stack-protector",
            "-fasynchronous-unwind-tables",
            "-fcf-protection=none",
            &file,
        ]),
        30,
        false,
    )?;
    Ok(())
}

fn replay(linker: &Path, validator: &Path, seed: u64, steps: &[Step], threads: usize) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let states = sequence(seed, steps);
    let objects: Vec<_> = (0..states[0].len()).map(|i| format!("{i}.o")).collect();
    let mut history = String::new();
    for (n, (edit, expected)) in std::iter::once(("cold", "full")).chain(steps.iter().copied()).enumerate() {
        for (i, source) in states[n].iter().enumerate() {
            if n == 0 || states[n - 1][i] != *source {
                compile(dir, i, source)?;
            }
        }
        let linked = checked(
            Command::new(linker)
                .current_dir(dir)
                .env("BALD_CACHE", dir.join("cache"))
                .env("BALD_INTERNAL_REPLACE_SPACING", "0")
                .arg(format!("--threads={threads}"))
                .args([
                    "--no-fork",
                    "--incremental",
                    "--stats",
                    "-static",
                    "-e",
                    "_start",
                    "--gc-sections",
                    "--eh-frame-hdr",
                    "--build-id=none",
                    "-o",
                    "out",
                ])
                .args(&objects),
            30,
            false,
        )?;
        let log = String::from_utf8_lossy(&linked.stderr);
        ensure!(
            verdict(&linked.stderr) == expected && (expected != "full" || log.contains("bald:  startup:")),
            "step {n} ({edit}) expected {expected}\n{log}"
        );

        let validate = |image: &str| {
            let mut cmd = Command::new(validator);
            cmd.current_dir(dir).args(["--gc-sections", "--replaced"]);
            if n != 0 {
                cmd.args(["--history", "prior.tsv"]);
            }
            cmd.arg(image).args(&objects);
            cmd
        };
        checked(&mut validate("out"), 30, false).with_context(|| format!("step {n} ({edit})"))?;
        if n > 0 {
            let previous = format!("{}-out", n - 1);
            if expected == "null" {
                ensure!(fs::read(dir.join(&previous))? == fs::read(dir.join("out"))?, "null link changed bytes");
            }
            if expected == "null" || edit == "add_data" {
                checked(&mut validate(&previous), 30, false)?;
            } else {
                let stale = run(&mut validate(&previous), 30)?;
                let why = match edit {
                    "data_value" if seed == 847 => "nonzero materialized BSS",
                    "data_value" | "const" => "unrelocated byte",
                    "align" => "invalid contribution range",
                    _ => "inconsistent placement anchor",
                };
                let log = String::from_utf8_lossy(&stale.stderr);
                ensure!(
                    stale.status.code() == Some(1) && log.contains(why),
                    "stale image after step {n} ({edit}) expected {why}, got {}: {log}",
                    stale.status
                );
            }
        }

        // Copy the exact artifacts before a later patch can overwrite them.
        // Hard links would alias the next generation's in-place edits.
        if n < steps.len() {
            for file in std::iter::once("out").chain(objects.iter().map(String::as_str)) {
                let saved = format!("{n}-{file}");
                fs::copy(dir.join(file), dir.join(&saved))?;
                if file != "out" {
                    history.push('\t');
                }
                history.push_str(&saved);
            }
            history.push('\n');
            fs::write(dir.join("prior.tsv"), &history)?;
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires Bald, bald-validate, GCC and an executable temporary filesystem"]
fn validate_generated_edits() -> Result<()> {
    let linker = fs::canonicalize(std::env::var("BALD_INTERNAL_TEST_GC_LINKER")?)?;
    let validator = fs::canonicalize(std::env::var("BALD_INTERNAL_TEST_VALIDATOR")?)?;
    for &(seed, steps) in HISTORIES {
        for threads in [1, 4] {
            replay(&linker, &validator, seed, steps, threads)
                .with_context(|| format!("seed {seed}, threads {threads}"))?;
        }
    }
    Ok(())
}
