use bald_test_support_drivers::CheckedCommand;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::{Failure, Result, Tools, candidate, checked, enabled, object_paths, remove, snapshot_digest, write_json};

struct Graphs<'a> {
    tools: Tools,
    work: &'a Path,
    snapshot: PathBuf,
    shim: PathBuf,
}

struct Stage {
    name: &'static str,
    reference: Vec<PathBuf>,
    native: Vec<PathBuf>,
}

impl Graphs<'_> {
    fn embed(&self, raw: &Path) -> Result<PathBuf> {
        let object = raw.with_extension("o");
        self.tools.ctf_section("--add-section", raw, &self.work.join("empty.o"), Some(&object))?;
        Ok(object)
    }

    fn dictionary(&self, seed: i64, unit: usize, mode: usize, duplicate_cu: bool, raw: &Path) -> Result<PathBuf> {
        let compress = !duplicate_cu && seed % 5 == 0 && unit.is_multiple_of(2);
        self.tools.graph("dictionary", json!([seed, unit, mode, duplicate_cu, compress, raw]))?;
        self.embed(raw)
    }

    fn link_pair(&self, stage: &Stage, reference: &Path, native: &Path) -> Result<()> {
        self.tools.graph("link", json!([stage.reference, reference]))?;
        remove(native)?;
        checked(
            Command::new(&self.snapshot)
                .args(["--no-fork", "--threads=1", "-r"])
                .args(&stage.native)
                .output_file(native)
                .env("BALD_CACHE", "0")
                .env("LD_PRELOAD", &self.shim),
        )?;
        Ok(())
    }

    fn seed(&self, seed: i64, mode: usize, directory: &Path, report: &mut Campaign) -> Result<()> {
        fs::create_dir_all(directory)?;
        let units = if mode == 3 { 3 } else { 2 + seed.rem_euclid(2) as usize };
        let (raws, objects) = object_paths(directory, "input", units);
        for (unit, raw) in raws.iter().enumerate() {
            self.dictionary(seed, unit, mode, false, raw)?;
        }
        let reference = directory.join("reference.ctf");
        let native = directory.join("native.o");
        let first_reference = directory.join("first.ctf");
        let first_native = directory.join("first.o");
        let stages = [
            Stage { name: "merge", reference: raws.clone(), native: objects.clone() },
            Stage { name: "relink", reference: vec![first_reference.clone()], native: vec![first_native.clone()] },
            Stage {
                name: "reversed",
                reference: raws.iter().rev().cloned().collect(),
                native: objects.iter().rev().cloned().collect(),
            },
            Stage {
                name: "relink-new",
                reference: vec![first_reference.clone(), raws[0].clone()],
                native: vec![first_native.clone(), objects[0].clone()],
            },
        ];
        let mut merged = false;
        for stage in &stages {
            if stage.name != "merge" && !merged {
                break;
            }
            let result = (|| {
                self.link_pair(stage, &reference, &native)?;
                let prefix = directory.join(stage.name);
                let mut proof = raws.clone();
                if stage.name == "relink-new" {
                    proof.push(raws[0].clone());
                }
                let comparison = self
                    .tools
                    .graph("compare", json!([proof, reference, native, prefix, matches!(mode, 1 | 3 | 5 | 7)]))?;
                if mode == 1 && stage.name == "merge" && !report.source_guards_checked {
                    self.tools.graph("source-guards", json!([raws, native, prefix]))?;
                    report.source_guards_checked = true;
                }
                if stage.name == "merge" {
                    fs::copy(&reference, &first_reference)?;
                    fs::copy(&native, &first_native)?;
                    merged = true;
                }
                Ok::<_, Failure>(comparison)
            })();
            match result {
                Ok(comparison) => {
                    report.passed.push(json!({"seed": seed, "stage": stage.name, "comparison": comparison}))
                }
                Err(Failure::Unavailable(reason)) => return Err(Failure::Unavailable(reason)),
                Err(error) => {
                    println!("FAIL {seed}:{}: {error}", stage.name);
                    report.failures.push(json!({
                        "seed": seed, "mode": mode, "stage": stage.name, "error": error.to_string(), "directory": directory,
                    }));
                    if report.stop_on_failure {
                        break;
                    }
                }
            }
        }
        Ok(())
    }

    fn duplicate_cu(&self) -> Result<Value> {
        let directory = self.work.join("duplicate-cu-conflicts");
        fs::create_dir_all(&directory)?;
        let (raws, objects) = object_paths(&directory, "unit", 3);
        for (unit, raw) in raws.iter().enumerate() {
            self.dictionary(1, unit, 1, true, raw)?;
        }
        let reference = directory.join("reference.ctf");
        let native = directory.join("native.o");
        let stage = Stage { name: "merge", reference: raws.clone(), native: objects };
        self.link_pair(&stage, &reference, &native)?;
        let comparison = self.tools.graph("duplicate-cu", json!([raws, reference, native, directory]))?;
        Ok(json!({"seed": "duplicate-CU-conflicts", "stage": "merge", "comparison": comparison}))
    }

    fn legacy(&self) -> Result<Vec<Value>> {
        let mut rows = Vec::new();
        for version in [1, 3] {
            for (endian, suffix) in [("<", "le"), (">", "be")] {
                let label = format!("legacy-wire{version}-{suffix}");
                let directory = self.work.join(&label);
                fs::create_dir_all(&directory)?;
                let raw = directory.join("input.ctf");
                self.tools.graph("legacy", json!([version, endian, raw]))?;
                let object = self.embed(&raw)?;
                // GNU 2.44's byte-swapped v1 upgrade is unreliable. Compare the
                // BE native result with GNU's decode of the equivalent LE graph.
                let (reference_input, comparison) = if version == 1 && endian == ">" {
                    (self.work.join("legacy-wire1-le/input.ctf"), "gnu-exact-LE-equivalent-for-BE-wire1")
                } else {
                    (raw, "gnu-exact")
                };
                let kinds = self.tools.graph("legacy-kinds", json!(reference_input))?;
                let expected = if version == 1 { json!([1, 3, 4, 6, 8]) } else { json!([1, 3, 4, 5, 6, 8]) };
                assert_eq!(kinds, expected, "{label}: GNU decoded type kinds");
                let reference = directory.join("reference.ctf");
                let native = directory.join("native.o");
                let stage = Stage {
                    name: "merge",
                    reference: vec![reference_input.clone(), reference_input],
                    native: vec![object.clone(), object],
                };
                self.link_pair(&stage, &reference, &native)?;
                self.tools.compare(&reference, &native, &directory.join("merge"), None)?;
                rows.push(json!({"seed": label, "stage": "merge", "comparison": comparison}));
            }
        }
        Ok(rows)
    }
}

struct Campaign {
    passed: Vec<Value>,
    failures: Vec<Value>,
    source_guards_checked: bool,
    stop_on_failure: bool,
}

pub(super) fn suite(work: &Path) -> Result<()> {
    let tools = Tools::new()?;
    let bald = candidate();
    let snapshot = work.join("ld.bfd");
    fs::copy(&bald, &snapshot)?;
    checked(Command::new(&tools.gcc).args(["-c", "-x", "assembler", "/dev/null", "-o"]).arg(work.join("empty.o")))?;
    let shim = tools.shim(work)?;
    let library = tools.graph("library", json!(work))?;
    let parse_number = |var, default| {
        env::var(var)
            .map_or(default, |value| value.parse::<i64>().unwrap_or_else(|_| panic!("{var} must be an integer")))
    };
    let seeds = parse_number("BALD_TEST_CTF_GRAPH_SEEDS", 16);
    assert!(seeds >= 0, "BALD_TEST_CTF_GRAPH_SEEDS must be nonnegative");
    let first = parse_number("BALD_TEST_CTF_GRAPH_START_SEED", 0);
    let end = first.checked_add(seeds).expect("CTF seed range overflow");
    let mut campaign = Campaign {
        passed: Vec::new(),
        failures: Vec::new(),
        source_guards_checked: false,
        stop_on_failure: !enabled("BALD_TEST_CTF_GRAPH_KEEP_GOING"),
    };
    let suite = Graphs { tools, work, snapshot, shim };
    for seed in first..end {
        let directory = work.join(format!("seed-{seed:05}"));
        suite.seed(seed, seed.rem_euclid(8) as usize, &directory, &mut campaign)?;
        if campaign.stop_on_failure && !campaign.failures.is_empty() {
            break;
        }
        if seed % 16 == 0 {
            println!("checked seed {seed}; {} passes; {} failures", campaign.passed.len(), campaign.failures.len());
        }
    }
    if campaign.failures.is_empty() {
        match suite.duplicate_cu().and_then(|duplicate| {
            campaign.passed.push(duplicate);
            suite.legacy()
        }) {
            Ok(rows) => campaign.passed.extend(rows),
            Err(Failure::Unavailable(reason)) => return Err(Failure::Unavailable(reason)),
            Err(error) => {
                campaign.failures.push(json!({"seed": "duplicate-CU-conflicts", "error": error.to_string()}));
            }
        }
    }
    write_json(
        &work.join("results.json"),
        &json!({
            "bald": bald, "snapshot": suite.snapshot, "binary_sha256": snapshot_digest(&suite.snapshot)?,
            "gnu_library": library, "seeds": seeds, "start_seed": first, "passed": campaign.passed, "failures": campaign.failures,
            "source_mutation_guards_checked": campaign.source_guards_checked,
            "generator": "GNU public ctf_create/add_*/write_mem APIs, independent GNU ctf_link flags0x10 reference; native ELF linking with libctf dlopen/dlmopen denied",
            "work": work,
        }),
    )?;
    println!(
        "{} checks passed; {} failed; artifacts {}",
        campaign.passed.len(),
        campaign.failures.len(),
        work.display()
    );
    if !campaign.failures.is_empty() {
        return Err(Failure::check(format!("{} graph checks failed. See results.json", campaign.failures.len())));
    }
    Ok(())
}
