use std::fs;
use std::os::unix::fs::symlink;

use serde_json::{Value, json};

use super::super::{evaluate, executable, python, successful, workspace};

fn scorecard(code: &str, data: Value) -> Value {
    evaluate(
        &format!(
            r#"
from contextlib import redirect_stdout
from pathlib import Path
with redirect_stdout(sys.stderr):
    try:
{code}
    except ValueError as error:
        result = ["ValueError", str(error)]
"#
        ),
        data,
    )
}

fn error(result: &Value, message: &str) {
    assert_eq!(result[0], "ValueError", "{result}");
    assert!(result[1].as_str().unwrap().contains(message), "{result}");
}

fn strings(value: &Value) -> Vec<&str> {
    value.as_array().unwrap().iter().map(|entry| entry.as_str().unwrap()).collect()
}

fn coverage() -> Value {
    scorecard(
        r#"
        import wasm_benchmark_suite as suite
        result = {name.lower(): getattr(suite, name) for name in
                  ("STANDARD", "LARGE", "APPLICATIONS", "CAPTURED", "SUPERSEDED_CAPTURED", "SMOKE", "THREADS")}
"#,
        Value::Null,
    )
}

fn scope(names: &[&str], options: Value) -> Value {
    scorecard(
        r#"
        import wasm_benchmark_suite as suite
        names, options = data
        result = suite.campaign_scope([{"name": name} for name in names],
                                      options.pop("threads", suite.THREADS),
                                      options.pop("samples", 12), options.pop("confirmation_samples", 24),
                                      options.pop("rss_samples", 3), options.pop("bootstraps", 4000), **options)
"#,
        json!([names, options]),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn standard_scope_requires_core_lto_large_and_every_application() {
    let coverage = coverage();
    let standard = strings(&coverage["standard"]);
    assert_eq!(standard.len(), 49);
    assert_eq!(scope(&standard, json!({})), "standard");
    let required = ["core-rust-collections", "core-lto-full", "core-lto-thin"]
        .into_iter()
        .chain(strings(&coverage["large"]))
        .chain(strings(&coverage["applications"]));
    for name in required {
        let incomplete: Vec<_> = standard.iter().copied().filter(|case| *case != name).collect();
        error(&scope(&incomplete, json!({})), "incomplete standard");
    }
    let mut extra = standard;
    extra.push("extra");
    error(&scope(&extra, json!({})), "undeclared workloads");
}

fn select_capture(source: &Value, names: &Value) -> Value {
    scorecard(
        r#"
        standard = load_script("prepare-wasm-scorecard.py")
        source, names = data
        names = tuple(names)
        selected = standard.select_capture_cases(source, names)
        result = [source, selected, standard.select_capture_cases(selected, names)]
"#,
        json!([source, names]),
    )
}

#[test]
#[ignore = "requires managed Python"]
fn capture_consolidation_preserves_contracts_and_provenance() {
    let coverage = coverage();
    let standard = strings(&coverage["standard"]);
    let captured = strings(&coverage["captured"]);
    let superseded = coverage["superseded_captured"].as_object().unwrap();
    let cases: Vec<_> = captured
        .iter()
        .copied()
        .chain(superseded.keys().map(String::as_str))
        .map(|name| json!({"name": name, "arguments": {"bald": [name]}, "checks": [{"command": ["check", name]}]}))
        .collect();
    let source = json!({"cases": cases, "input_sha256": {"original-input": "digest"},
                        "arms": {"bald": {"command": ["bald-wasm"]}}});
    let result = select_capture(&source, &coverage["captured"]);
    assert_eq!(result[0], source);
    assert_eq!(result[1]["cases"].as_array().unwrap(), &cases[..captured.len()]);
    assert_eq!(result[1]["input_sha256"], source["input_sha256"]);
    assert_eq!(result[1]["arms"], source["arms"]);
    assert_eq!(result[2], result[1]);
    for (old, replacement) in superseded {
        let replacement = replacement.as_str().unwrap();
        assert!(!standard.contains(&old.as_str()));
        assert!(standard.contains(&replacement));
        let mut extra = standard.clone();
        extra.push(old);
        error(&scope(&extra, json!({})), "undeclared workloads");
        let incomplete: Vec<_> = standard.iter().copied().filter(|name| *name != replacement).collect();
        error(&scope(&incomplete, json!({})), "incomplete standard");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn capture_consolidation_rejects_missing_duplicate_and_unknown_cases() {
    let coverage = coverage();
    let cases: Vec<_> = strings(&coverage["captured"]).into_iter().map(|name| json!({"name": name})).collect();
    for invalid in [
        cases[1..].to_vec(),
        [cases.as_slice(), &cases[..1]].concat(),
        [cases.as_slice(), &[json!({"name": "unexpected"})]].concat(),
        [cases.as_slice(), &[json!({"name": "tiny"}), json!({"name": "tiny"})]].concat(),
    ] {
        error(&select_capture(&json!({"cases": invalid}), &coverage["captured"]), "");
    }
    let extra: Vec<_> =
        strings(&coverage["large"]).into_iter().chain(["tiny"]).map(|name| json!({"name": name})).collect();
    error(&select_capture(&json!({"cases": extra}), &coverage["large"]), "undeclared workloads");
}

#[test]
#[ignore = "requires managed Python"]
fn reduced_sampling_cannot_claim_standard_scope() {
    let coverage = coverage();
    let standard = strings(&coverage["standard"]);
    let startup = &["core-startup"];
    for (names, options, expected) in [
        (startup.as_slice(), json!({"selected": true}), "standard-selection"),
        (startup.as_slice(), json!({"selected": true, "preflight": true}), "standard-selection-preflight"),
        (startup.as_slice(), json!({"selected": true, "threads": [16]}), "diagnostic"),
        (standard.as_slice(), json!({"threads": [16]}), "diagnostic"),
        (standard.as_slice(), json!({"preflight": true}), "standard-preflight"),
        (strings(&coverage["smoke"]).as_slice(), json!({"smoke": true, "preflight": true}), "ci-smoke"),
    ] {
        assert_eq!(scope(names, options), expected);
    }
    for mut options in [
        json!({"samples": 6}),
        json!({"confirmation_samples": 12}),
        json!({"rss_samples": 0}),
        json!({"bootstraps": 100}),
    ] {
        assert_eq!(scope(&standard, options.clone()), "diagnostic");
        options["selected"] = json!(true);
        assert_eq!(scope(startup, options), "diagnostic");
    }
    error(&scope(startup, json!({"smoke": true})), "incomplete standard");
}

#[test]
#[ignore = "requires managed Python"]
fn host_config_cannot_select_away_required_corpus_parts() {
    let config = json!({
        "tools": {"clang": "/tool", "cxx": "/tool", "ar": "/tool", "lld": "/tool", "node": "/tool", "rustc": "/tool"},
        "arms": {"bald": {}, "lld": {}, "wild": {}}, "capture_arms": {"bald": "-", "lld": "-", "wild": "-"},
        "normal_manifest": "/normal.json", "large_manifest": "/large.json",
        "application_report": "/apps.json", "sdk": "/sdk",
    });
    let validate = |config| {
        scorecard(
            "        load_script('prepare-wasm-scorecard.py').validate_config(data)\n        result = None",
            config,
        )
    };
    assert_eq!(validate(config.clone()), Value::Null);
    for name in config.as_object().unwrap().keys() {
        let mut incomplete = config.clone();
        incomplete.as_object_mut().unwrap().remove(name);
        error(&validate(incomplete), "");
    }
    let mut incomplete = config;
    incomplete["tools"].as_object_mut().unwrap().remove("rustc");
    error(&validate(incomplete), "");
}

fn report(bald: u64, competitor: u64) -> Value {
    let values = |wall| {
        json!({
            "elapsed_seconds": vec![wall; 6], "median_elapsed_seconds": wall,
            "instructions": vec![100; 6], "median_instructions": 100,
            "total_instructions": vec![100; 6], "median_total_instructions": 100,
            "total_counter_running_percent": vec![100; 6], "counter_running_percent": vec![100; 6],
            "output_bytes": 20, "output_sha256": "output",
        })
    };
    json!({
        "status": "completed", "samples_per_metric": 6, "fingerprints": {"linker": "same"},
        "cases": [{"name": "test", "threads": 16, "metadata": {"family": "archive"},
            "preflight": {"bald": {"status": "passed", "output_sha256": "output"},
                          "lld": {"status": "passed", "output_sha256": "output"}},
            "results": {"bald": values(bald), "lld": values(competitor)}}],
    })
}

fn summarize(primary: &Value, confirmation: &Value, arms: &[&str], baseline: Option<&str>) -> Value {
    scorecard(
        r#"
        reports, arms, baseline = data
        for case in reports["primary"]["cases"]:
            samples = case["results"].get("bald", {}).get("elapsed_seconds", [])
            if samples and samples[0] == "nan":
                samples[0] = float("nan")
        result = load_script("bench-wasm-scorecard.py").summarize(reports, "bald", arms, baseline, bootstraps=100)
"#,
        json!([{"primary": primary, "confirmation": confirmation}, arms, baseline]),
    )
}

const ARMS: &[&str] = &["bald", "lld"];

#[test]
#[ignore = "requires managed Python"]
fn independent_confirmation_distinguishes_wins_reversals_and_noise() {
    let primary = report(1, 2);
    let result = summarize(&primary, &primary, ARMS, None);
    assert_eq!(result["status"], "completed");
    assert_eq!(result["confirmed_comparisons"][0]["classification"], "win");
    assert_eq!(result["passes"]["confirmation"]["comparisons"][0]["reference_over_competitor"], 0.5);
    assert!(
        result["passes"]["primary"]["aggregates"].as_array().unwrap().iter().any(|row| row["stratum"] == "archive")
    );
    let reversed = summarize(&primary, &report(3, 2), ARMS, None);
    assert_eq!(reversed["confirmed_comparisons"][0]["classification"], "inconclusive");
    let mut noisy = primary;
    noisy["cases"][0]["results"]["bald"]["elapsed_seconds"] = json!([0.1, 4, 0.1, 4, 0.1, 4]);
    noisy["cases"][0]["results"]["bald"]["median_elapsed_seconds"] = json!(2.05);
    let result = summarize(&noisy, &noisy, ARMS, None);
    assert_eq!(result["confirmed_comparisons"][0]["classification"], "inconclusive");
}

#[test]
#[ignore = "requires managed Python"]
fn unavailable_arms_stay_in_denominator_and_invalid_reference_fails() {
    let mut primary = report(1, 2);
    primary["cases"][0]["preflight"]["lld"] = json!({"status": "link-failed"});
    primary["cases"][0]["results"].as_object_mut().unwrap().remove("lld");
    let result = summarize(&primary, &primary, &["bald", "lld", "wild"], None);
    let comparisons = result["confirmed_comparisons"].as_array().unwrap();
    assert_eq!(comparisons.len(), 2);
    assert!(comparisons.iter().all(|row| row["classification"] == "unavailable"));
    assert_eq!(result["passes"]["primary"]["coverage"][0]["arms"]["wild"], "not-configured");
    assert_eq!(result["passes"]["primary"]["aggregates"], json!([]));
    let mut invalid = report(1, 2);
    invalid["cases"][0]["preflight"]["bald"] = json!({"status": "runtime-failed"});
    invalid["cases"][0]["results"].as_object_mut().unwrap().remove("bald");
    assert_eq!(summarize(&invalid, &report(1, 2), ARMS, None)["status"], "failed");
}

#[test]
#[ignore = "requires managed Python"]
fn confirms_the_same_cells_tools_and_outputs() {
    let primary = report(1, 2);
    for rows in [json!([]), json!([primary["cases"][0], primary["cases"][0]])] {
        let mut confirmation = primary.clone();
        confirmation["cases"] = rows;
        error(&summarize(&primary, &confirmation, ARMS, None), "");
    }
    let mut changed = primary.clone();
    changed["fingerprints"]["linker"] = json!("changed");
    error(&summarize(&primary, &changed, ARMS, None), "tool changed");
    let mut changed = primary.clone();
    changed["cases"][0]["preflight"]["bald"]["output_sha256"] = json!("changed");
    error(&summarize(&primary, &changed, ARMS, None), "output changed");
}

#[test]
#[ignore = "requires managed Python"]
fn baseline_guards_apply_even_when_wall_time_wins() {
    let mut primary = report(1, 2);
    let result = &mut primary["cases"][0]["results"]["bald"];
    result["median_total_instructions"] = json!(104);
    result["total_instructions"] = json!(vec![104; 6]);
    let result = summarize(&primary, &report(1, 2), ARMS, Some("lld"));
    assert_eq!(result["status"], "failed");
    assert!(strings(&result["failures"]).iter().any(|failure| failure.contains("median_total_instructions")));
}

#[test]
#[ignore = "requires managed Python"]
fn total_instruction_guard_keeps_both_ratios_and_rejects_incomplete_passes() {
    let mut inclusive = report(1, 2);
    for (arm, user, total) in [("bald", 500, 300), ("lld", 100, 1000)] {
        let values = &mut inclusive["cases"][0]["results"][arm];
        values["instructions"] = json!(vec![user; 6]);
        values["median_instructions"] = json!(user);
        values["total_instructions"] = json!(vec![total; 6]);
        values["median_total_instructions"] = json!(total);
    }
    let result = summarize(&inclusive, &inclusive, ARMS, Some("lld"));
    assert_eq!(result["status"], "completed");
    let comparison = &result["passes"]["primary"]["comparisons"][0];
    assert_eq!(comparison["instruction_ratio"], 5.0);
    assert_eq!(comparison["total_instruction_ratio"], 0.3);
    assert_eq!(comparison["instruction_guard_event"], "instructions");
    let mut incomplete = report(1, 2);
    incomplete["cases"][0]["results"]["bald"].as_object_mut().unwrap().remove("total_instructions");
    error(&summarize(&inclusive, &incomplete, ARMS, Some("lld")), "incomplete total instruction records");
    let mut damaged = inclusive.clone();
    damaged["cases"][0]["results"]["bald"]["total_counter_running_percent"] = json!([]);
    error(&summarize(&damaged, &inclusive, ARMS, Some("lld")), "incomplete total counters");
}

#[test]
#[ignore = "requires managed Python"]
fn rejects_incomplete_counters_nonfinite_samples_and_corrupt_medians() {
    for (metric, index, value, expected) in [
        ("counter_running_percent", Some(0), json!(98), ""),
        ("elapsed_seconds", Some(0), json!("nan"), ""),
        ("median_elapsed_seconds", None, json!(0.001), "recorded median"),
    ] {
        let mut primary = report(1, 2);
        let sample = &mut primary["cases"][0]["results"]["bald"][metric];
        if let Some(index) = index {
            sample[index] = value;
        } else {
            *sample = value;
        }
        error(&summarize(&primary, &report(1, 2), ARMS, None), expected);
    }
}

#[test]
#[ignore = "requires managed Python"]
fn manifest_merge_preserves_inputs_and_rejects_conflicts() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().canonicalize().unwrap().join("manifest.json");
    let mut manifest = json!({"scope": "test", "arms": {"bald": {"command": ["bald"]}},
                              "input_sha256": {}, "cases": [{"name": "one"}]});
    fs::write(&path, manifest.to_string()).unwrap();
    let merge = |paths| {
        scorecard(
            "        result = load_script('bench-wasm-scorecard.py').merge_manifests(list(map(Path, data)))",
            paths,
        )
    };
    let result = merge(json!([path]));
    assert!(result["input_sha256"].get(path.to_str().unwrap()).is_some());
    error(&merge(json!([path, path])), "duplicate workload");
    let other = temp.path().join("other.json");
    manifest["arms"]["bald"]["command"] = json!(["different-binary"]);
    fs::write(&other, manifest.to_string()).unwrap();
    error(&merge(json!([path, other])), "conflicting arms");
}

#[test]
#[ignore = "requires managed Python"]
fn import_preserves_missing_arguments_and_requires_explicit_maps() {
    let source = json!({
        "arms": {"after": {}, "wild-head": {}},
        "cases": [{"name": "captured", "arguments": {"after": ["--no-entry", "captured.o"]},
                   "checks": [{"command": ["node"]}]}],
    });
    let arms = json!({"bald": {"command": ["new-bald"]}, "wild": {"command": ["wild"]}});
    let adapt = |mapping, metadata| {
        scorecard(
            "        result = load_script('import-wasm-benchmarks.py').adapt(*data)",
            json!([source, arms, mapping, metadata]),
        )
    };
    let result = adapt(json!({"bald": "after", "wild": "wild-head"}), json!({"captured": {"language": "Rust"}}));
    assert_eq!(result["cases"][0]["arguments"], json!({"bald": ["--no-entry", "captured.o"]}));
    assert_eq!(result["cases"][0]["metadata"]["language"], "Rust");
    for mapping in [json!({"bald": "after"}), json!({"bald": "after", "wild": "absent"})] {
        error(&adapt(mapping, json!({})), "");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn application_capture_retains_flags_and_rebinds_outputs_and_threads() {
    let mut case = json!({"case": "emscripten-json-64-native", "commands": {"after": {"final":
        ["old-linker", "-flavor", "wasm", "--threads=2", "-L/library", "app.o", "-o", "old.wasm"]}}});
    let convert = |case| {
        scorecard(
            "        result = load_script('prepare-wasm-application-benchmarks.py').convert(data, {'bald': {}}, Path('/sdk'), Path('/node'), Path('/check'))",
            case,
        )
    };
    let converted = convert(case.clone());
    assert_eq!(converted["arguments"]["bald"], json!(["-L/library", "app.o", "--threads={threads}"]));
    assert_eq!(converted["metadata"]["width"], 64);
    assert_eq!(converted["checks"][0]["stdout"], "json=ok\n");
    case["case"] = json!("unknown-application");
    error(&convert(case), "");
}

#[test]
#[ignore = "requires managed Python"]
fn post_link_runtime_check_cannot_rewrite_measured_module() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let sdk = root.join("sdk/upstream/emscripten");
    fs::create_dir_all(&sdk).unwrap();
    executable(&sdk.join("emcc"), "#!/bin/sh\nprintf rewritten > \"$2\"\n");
    let node = root.join("node");
    executable(&node, "#!/bin/sh\nprintf 'lua=ok\\n'\n");
    let module = root.join("measured.wasm");
    let input = b"original measured output";
    fs::write(&module, input).unwrap();
    let result = successful(
        python()
            .arg(workspace().join("scripts/fixtures/wasm-bench/check-emscripten.py"))
            .arg(root.join("sdk"))
            .arg(node)
            .arg(&module)
            .args(["32", "lua"]),
    );
    assert_eq!(result.stdout, b"lua=ok\n");
    assert_eq!(fs::read(module).unwrap(), input);
}

#[test]
#[ignore = "requires managed Python"]
fn requested_grid_rejects_cells_missing_from_both_passes() {
    let validate = |names| {
        scorecard(
            r#"
        manifest = {"cases": [{"name": name} for name in data[0]]}
        load_script("bench-wasm-scorecard.py").validate_grid(manifest, [16], data[1])
        result = None
"#,
            json!([names, report(1, 2)]),
        )
    };
    error(&validate(vec!["test", "missing"]), "requested case/thread matrix");
    assert_eq!(validate(vec!["test"]), Value::Null);
}

#[test]
#[ignore = "requires managed Python"]
fn direct_capture_keeps_input_hashes_and_rejects_unresolved_partial_capture() {
    let mut case = json!({"capture": {"final": {"inputs": {"object.o": "one"}}},
                          "library_search_path_sha256": {"library.a": "two"}});
    let hashes = |case| {
        scorecard("        result = load_script('prepare-wasm-application-benchmarks.py').input_hashes(data)", case)
    };
    assert_eq!(hashes(case.clone()), json!({"object.o": "one", "library.a": "two"}));
    case["capture"]["partial"] = json!({"inputs": {}});
    error(&hashes(case), "direct capture");
}

#[test]
#[ignore = "requires managed Python"]
fn compiler_proxy_keeps_argv_zero_name() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let target = root.join("multicall");
    executable(&target, "#!/bin/sh\nexit 0\n");
    let proxy = root.join("rustc");
    symlink(target, &proxy).unwrap();
    let result =
        scorecard("        result = load_script('prepare-wasm-benchmarks.py').executable(Path(data))", json!(proxy));
    assert_eq!(result, json!(proxy));
}
