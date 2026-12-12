use crate::{
    Case, Counts, Options, Outcome, Rng, Selection, WASM32, execute, finding, is_finding, round_pair, target::TARGETS,
};
use std::{cell::Cell, collections::BTreeSet, fs, path::PathBuf, time::Duration};

#[test]
fn seeded_rounds_visit_each_pair_once() {
    let schedule = || {
        let mut pairs = TARGETS.into_iter().flat_map(|t| [(t, "gnu"), (t, "lld")]).collect::<Vec<_>>();
        let mut rng = Rng::new(42);
        (0..4 * pairs.len())
            .map(|i| {
                let (t, m) = round_pair(&mut pairs, &mut rng, i);
                (t.name, m)
            })
            .collect::<Vec<_>>()
    };
    let pairs = schedule();
    assert_eq!(pairs, schedule());
    let n = 2 * TARGETS.len();
    assert_ne!(pairs[..n], pairs[n..2 * n]);
    for round in pairs.chunks_exact(n) {
        assert_eq!(round.iter().collect::<BTreeSet<_>>().len(), n);
    }
    assert_eq!(TARGETS[0].assembler(true), ("as".into(), "--64"));
    assert_eq!(TARGETS[0].assembler(false), ("gcc".into(), "-c"));
    assert_eq!(TARGETS[1].assembler(true), ("aarch64-linux-gnu-gcc".into(), "-c"));
}

#[test]
fn skipped_cases_do_not_contribute_to_coverage() {
    let tmp = tempfile::tempdir().unwrap();
    let c = Case {
        dir: tmp.path().to_owned(),
        bald: PathBuf::new(),
        target: TARGETS[0],
        mode: "gnu",
        index: 0,
        seed: 42,
        outcome: Cell::new(Outcome::Accepted),
    };
    c.write("manifest.json", r#"{"coverage":{"bridge":true,"unused":false}}"#).unwrap();
    let mut tally = Counts::default();
    tally.record(&c).unwrap();
    c.matched_rejection();
    tally.record(&c).unwrap();
    c.skip();
    tally.record(&c).unwrap();
    assert_eq!((tally.accepted, tally.rejected, tally.skipped), (1, 1, 1));
    assert_eq!(tally.totals["bridge"], 2);
    assert!(!tally.totals.contains_key("unused"));
    assert_eq!(tally.states.len(), 1);
}

#[test]
fn zero_budget_runs_once_and_preserves_only_unsuccessful_cases() {
    for outcome in ["ok", "candidate", "harness"] {
        let opts = Options {
            targets: vec![TARGETS[0]],
            modes: vec!["gnu"],
            budget: Duration::ZERO,
            seed: 123,
            bald: std::env::current_exe().unwrap(),
            jobs: 1,
            flags: Vec::new(),
        };
        let mut dir = PathBuf::new();
        let result = execute("test", &[], Selection::Sequential, opts, |c, _| {
            assert!(dir.as_os_str().is_empty());
            dir = c.dir.clone();
            c.write("input.o", "fixture bytes")?;
            match outcome {
                "ok" => Ok(()),
                "candidate" => Err(finding("fixture failed")),
                _ => anyhow::bail!("fixture failed"),
            }
        });
        assert!(!dir.as_os_str().is_empty());
        if outcome == "ok" {
            result.unwrap();
            assert!(!dir.exists());
        } else {
            assert_eq!(is_finding(&result.unwrap_err()), outcome == "candidate");
            assert_eq!(fs::read(dir.join("input.o")).unwrap(), b"fixture bytes");
            let receipt = fs::read_to_string(dir.join("REPRO.txt")).unwrap();
            assert!(receipt.contains("seed 123") && receipt.contains("fixture failed"));
            fs::remove_dir_all(dir.parent().unwrap()).unwrap();
        }
    }
}

#[test]
fn wasm_campaigns_use_sequential_seeds_on_their_one_target() {
    let mut seen = Vec::new();
    for seed in [7, 8] {
        let opts = Options {
            targets: vec![WASM32],
            modes: vec!["lld"],
            budget: Duration::ZERO,
            seed,
            bald: std::env::current_exe().unwrap(),
            jobs: 1,
            flags: Vec::new(),
        };
        execute("test", &[], Selection::Wasm, opts, |c, rng| {
            seen.push((c.target.name, c.mode, c.seed, rng.bits(64)));
            Ok(())
        })
        .unwrap();
    }
    // Starting at the next seed replays the second case of a run.
    assert_eq!(seen[0].2 + 1, seen[1].2);
    assert_eq!(seen[1].3, Rng::new(8).bits(64));
    assert!(seen.iter().all(|&(target, mode, ..)| target == "wasm32" && mode == "lld"));
}

#[cfg(unix)]
#[test]
fn findings_continue_deduplicated_with_their_commands() {
    let opts = Options {
        targets: vec![TARGETS[0]],
        modes: vec!["gnu"],
        budget: Duration::from_millis(300),
        seed: 5,
        bald: std::env::current_exe().unwrap(),
        jobs: 1,
        flags: Vec::new(),
    };
    let mut dirs = Vec::new();
    let result = execute("test", &[], Selection::Sequential, opts, |c, _| {
        dirs.push(c.dir.clone());
        crate::run(std::process::Command::new("true").arg(format!("case-{}", c.index)), 5)?;
        match c.index {
            // Numbers differ, the divergence does not: one finding.
            0..=2 => Err(finding(format!("divergence at {:#x}", 0x1000 + c.index))),
            3 => Err(finding("another divergence")),
            _ => Ok(()),
        }
    });
    let error = result.unwrap_err();
    assert!(is_finding(&error));
    assert!(format!("{error:#}").starts_with("2 distinct finding(s)"));
    assert!(dirs.len() > 4, "the campaign continued after its findings");
    let kept: Vec<_> = dirs.iter().filter(|d| d.exists()).collect();
    assert_eq!(kept, [&dirs[0], &dirs[3]]);
    let commands = fs::read_to_string(dirs[3].join("COMMANDS.txt")).unwrap();
    assert!(commands.contains("\"case-3\"") && !commands.contains("\"case-2\""));
    fs::remove_dir_all(dirs[0].parent().unwrap()).unwrap();
}
