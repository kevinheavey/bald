//! Fixed seeds and short prefixes of the incremental generator. A replay
//! uses a fresh directory and a new process per link. Lean compares each
//! current and stale image with the current objects. Only Bald sees its cache.
use super::model::{Unit, add_foreign_call, apply_edit, entry_source, generate};
use super::verdict;
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Rng, checked};
use bald_test_support_incremental::lean;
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

fn replay(linker: &Path, seed: u64, steps: &[Step], threads: usize) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let states = sequence(seed, steps);
    let objects: Vec<_> = (0..states[0].len()).map(|i| format!("{i}.o")).collect();
    let options = [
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
    ];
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
                .args(options)
                .args(&objects),
            30,
            false,
        )?;
        let log = String::from_utf8_lossy(&linked.stderr);
        ensure!(
            verdict(&linked.stderr) == expected && (expected != "full" || log.contains("bald:  startup:")),
            "step {n} ({edit}) expected {expected}\n{log}"
        );

        let args = options.into_iter().chain(objects.iter().map(String::as_str)).collect::<Vec<_>>();
        let wrong = |image: &str| lean::compare(dir, image, &args);
        if let Some(why) = wrong("out")? {
            bail!("step {n} ({edit}): {why}");
        }
        if n > 0 {
            let previous = format!("{}-out", n - 1);
            if expected == "null" {
                ensure!(fs::read(dir.join(&previous))? == fs::read(dir.join("out"))?, "null link changed bytes");
            }
            // Nothing refers to the new data, or to the end of the array that shrinks.
            // A binding makes no difference in a finished static program.
            let valid = expected == "null" || edit == "add_data" || matches!((seed, n), (54, 1 | 3));
            let why = wrong(&previous)?;
            ensure!(why.is_none() == valid, "step {n} ({edit}): the image from before the edit: {why:?}");
        }
        // A later patch overwrites the file.
        fs::copy(dir.join("out"), dir.join(format!("{n}-out")))?;
    }
    Ok(())
}

#[test]
#[ignore = "requires Bald, LinkReferenceCompare, GCC and an executable temporary filesystem"]
fn validate_generated_edits() -> Result<()> {
    let linker = fs::canonicalize(std::env::var("BALD_INTERNAL_TEST_GC_LINKER")?)?;
    for &(seed, steps) in HISTORIES {
        for threads in [1, 4] {
            replay(&linker, seed, steps, threads).with_context(|| format!("seed {seed}, threads {threads}"))?;
        }
    }
    Ok(())
}
