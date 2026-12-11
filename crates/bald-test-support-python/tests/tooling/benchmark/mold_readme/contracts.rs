use std::collections::BTreeSet;
use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use serde_json::{Value, json};

use super::{contains, elf, errors, list, machine_images, mold, object, text, workloads};

#[test]
#[ignore = "requires managed Python"]
fn family_controls_adjust_stopping_looks_and_both_directions() {
    let rival = |name: &str, verdict, win, loss| {
        json!({
            "rival_over_bald": {name: {"verdict": verdict, "p": {"win": win, "loss": loss}}}
        })
    };
    let qualified = rival("mold", "win", 0.001, 1.0);
    let invalid = rival("mold", "unqualified", 0.0001, 1.0);
    let failed =
        json!({"rival_over_bald": {"wild": {"verdict": "unqualified", "reason": "preflight runtime failure"}}});
    let mut inputs = vec![vec![qualified, invalid.clone()], vec![invalid], vec![failed]];
    for look in [4, 8, 12] {
        let mut case = rival("mold", "win", 0.006, 1.0);
        case["early_stop_round"] = json!(look);
        inputs.push(vec![case]);
    }
    inputs.push(vec![rival("mold", "win", 0.0098, 1.0), rival("mold", "loss", 1.0, 0.0098)]);
    let mut short = rival("mold", "win", 0.0, 1.0);
    short["early_stop_round"] = json!(4);
    short["samples"] = json!([{"arm": "bald", "round": 0}]);
    let mut odd = rival("mold", "win", 0.0, 1.0);
    odd["early_stop_round"] = json!(6);
    inputs.extend([vec![short], vec![odd]]);

    let result = mold(
        r#"
    def checked(cells):
        report = {"cells": cells}
        try:
            runner.family_verdicts(report)
        except ValueError as error:
            return str(error)
        return report
    result = [checked(cells) for cells in data]
"#,
        json!(inputs),
    );
    let family = &result[0]["family"];
    assert_eq!(family["comparisons"], 1);
    assert_eq!(family["wins"], 1);
    assert_eq!(family["unqualified"], 1);
    assert_eq!(result[0]["cells"][0]["rival_over_bald"]["mold"]["family_verdict"], "win");
    assert_eq!(result[0]["cells"][1]["rival_over_bald"]["mold"]["family_verdict"], "unqualified");
    for index in [1, 2] {
        assert_eq!(result[index]["family"]["unqualified"], 1);
        assert_eq!(result[index]["family"]["wins"], 0);
    }
    for (index, verdict) in [(3, "not established"), (4, "not established"), (5, "win")] {
        let comparison = &result[index]["cells"][0]["rival_over_bald"]["mold"];
        assert_eq!(comparison["family_verdict"], verdict);
        assert_eq!(comparison["p"]["win"], 0.006);
    }
    assert_eq!(result[6]["family"]["hypotheses"], 4);
    assert_eq!(result[6]["family"]["wins"], 0);
    assert_eq!(result[6]["family"]["losses"], 0);
    errors(&json!([result[7], result[8]]), &["sample count", "predeclared looks"]);
}

#[test]
#[ignore = "requires managed Python"]
fn explicit_runtime_libraries_apply_to_every_workload() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let paths = [root.join("first"), root.join("second")];
    let result = mold(
        r#"
    root = Path(data["root"])
    extra = list(map(Path, data["paths"]))
    names = ["chrome-debug-x86_64", "clang-release", "blender-release"]
    with patch.dict(os.environ, {"LD_LIBRARY_PATH": "/ambient"}):
        result = {
            "explicit": [validate.runtime_environment(name, root, root, extra)["LD_LIBRARY_PATH"].split(os.pathsep)
                         for name in names],
            "default": validate.runtime_environment(names[0], root, root).get("LD_LIBRARY_PATH"),
        }
"#,
        json!({"root": root, "paths": paths}),
    );
    for value in list(&result["explicit"]) {
        let list = list(value);
        assert_eq!(list[list.len() - 2..], [json!(paths[0]), json!(paths[1])]);
    }
    assert_eq!(result["explicit"][2][0], json!(root.join("blender-release-libs")));
    assert_eq!(result["default"], Value::Null);
}

#[test]
#[ignore = "requires managed Python"]
fn output_reuse_accepts_atomic_replacement_only_when_requested() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let output = root.join("out");
    fs::write(&output, b"linked bytes").unwrap();
    let result = mold(
        r#"
    root = Path(data)
    output = root / "out"
    original = output.read_bytes()
    def replace(_command, **_kwargs):
        pending = root / "pending"
        pending.write_bytes(original)
        pending.replace(output)
    with patch.object(validate.subprocess, "run", side_effect=replace):
        try:
            strict = validate.validate_reused_bytes([], root, output, {})
        except RuntimeError as error:
            strict = str(error)
        allowed = validate.validate_reused_bytes([], root, output, {}, require_same_inode=False)
    result = [strict, allowed]
"#,
        json!(root),
    );
    contains(&result[0], "inode was replaced");
    assert_eq!(result[1]["inode_retained"], false);
    assert_eq!(result[1]["poisoned_reuse"], "passed");
    assert_eq!(fs::read(output).unwrap(), b"linked bytes");
}

#[test]
#[ignore = "requires managed Python"]
fn settle_window_tracks_the_previous_link_and_disk_guard_rejects_low_headroom() {
    let after: &[(f64, Option<f64>)] =
        &[(1.5, Some(200.0)), (1.5, Some(4000.0)), (1.5, None), (0.0, Some(4000.0)), (1.5, Some(10.0))];
    let result = mold(
        r#"
    import bench_host
    from types import SimpleNamespace
    pauses = []
    with patch.object(runner, "busy_cores", side_effect=lambda wait: pauses.append(wait) or 0.0):
        for limit, elapsed in data["after"]:
            runner.settle(limit, elapsed)
    def measure(free):
        disk = SimpleNamespace(f_bavail=free << 10, f_blocks=1 << 20, f_frsize=1 << 20)
        with patch.object(bench_host.os, "statvfs", return_value=disk):
            try:
                return bench_host.assert_output_space(Path("/"))
            except RuntimeError as error:
                return str(error)
    result = [pauses, *[measure(free) for free in data["free_gib"]]]
"#,
        json!({"after": after, "free_gib": [200, 50]}),
    );
    assert_eq!(result[0], json!([0.2, 1.5, 1.5, 0.05, 0.05]));
    assert_eq!(result[1]["free_bytes"], 200u64 << 30);
    contains(&result[2], "free");
}

#[test]
#[ignore = "requires managed Python and the pinned Mold benchmark inventories"]
fn mold_inventory_covers_all_readme_rows_and_preserves_article_inputs() {
    let mold_rows = workloads();
    let rows: BTreeSet<_> = mold_rows.iter().map(String::as_str).collect();
    assert_eq!(mold_rows.len(), 21);
    assert_eq!(rows.len(), 21);
    let arm64: BTreeSet<_> = rows.iter().copied().filter(|name| name.ends_with("arm64")).collect();
    assert_eq!(arm64, BTreeSet::from(["chrome-debug-arm64", "chrome-release-arm64", "firefox-debug-arm64"]));
    for program in ["blender", "clang", "clickhouse", "firefox", "godot", "libmergedlo.so", "pytorch", "tensorflow"] {
        for mode in ["debug", "release"] {
            assert!(rows.contains(format!("{program}-{mode}").as_str()), "{program}-{mode}");
        }
    }
    let data = mold(
        r#"
    import gzip
    def inventory(path):
        return json.loads(gzip.decompress(path.read_bytes()))["files"]
    result = {"article_workloads": corpus.ARTICLE_WORKLOADS, "files": inventory(corpus.MOLD_MANIFEST),
              "article_files": inventory(corpus.PINNED_MANIFEST),
              "boundary_exceptions": {name: sorted(validate.optional_reference_exports(name)) for name in corpus.MOLD_WORKLOADS}}
"#,
        Value::Null,
    );
    let article_rows: BTreeSet<_> = list(&data["article_workloads"]).iter().map(text).collect();
    assert!(article_rows.is_subset(&rows));
    assert!(article_rows.len() < rows.len());
    let files = object(&data["files"]);
    assert_eq!(files.keys().map(|path| path.split_once('/').unwrap().0).collect::<BTreeSet<_>>(), rows);
    for workload in rows {
        assert!(files.contains_key(&format!("{workload}/rsp")), "{workload}");
        let exceptions = list(&data["boundary_exceptions"][workload]);
        assert_eq!(
            exceptions
                .iter()
                .any(|name| matches!(text(name), "__start_linkarr_upb_AllExts" | "__stop_linkarr_upb_AllExts")),
            workload.starts_with("tensorflow-")
        );
        assert!(!exceptions.iter().any(|name| name == "__start_items"));
    }
    for (name, digest) in object(&data["article_files"]) {
        assert_eq!(&files[name], digest, "{name}");
    }
}

#[test]
#[ignore = "requires managed Python"]
fn smoke_checks_run_native_and_emulated_chromium_and_skip_other_cross_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let x64 = root.join("x64");
    let arm64 = root.join("foreign");
    let unreadable = root.join("not-elf");
    fs::write(&x64, elf(62)).unwrap();
    fs::write(&arm64, elf(183)).unwrap();
    fs::write(&unreadable, b"not ELF").unwrap();

    let result = mold(
        r#"
    root = Path(data)
    report = {}
    done = subprocess.CompletedProcess([], 0, "Chromium 1\n", "")
    with patch.object(validate.platform, "machine", return_value="x86_64"), \
         patch.object(validate.shutil, "which", return_value="/usr/bin/qemu"), \
         patch.object(validate.subprocess, "run", return_value=done) as execute:
        report["shared"] = validate.smoke("firefox-debug", root / "x64", {}, root)
        report["machine"] = validate.elf_identity(root / "foreign")["machine"]
        report["cross"] = validate.smoke("chrome-release-arm64", root / "foreign", {}, root)
        report["needs_runtime"] = validate.smoke("firefox-debug-arm64", root / "foreign", {}, root, root / "arm64")
        report["calls_before_chromium"] = execute.call_count
        try:
            report["invalid"] = validate.smoke("firefox-debug", root / "not-elf", {}, root)
        except ValueError as error:
            report["invalid"] = str(error)
        report["native"] = validate.smoke("chrome-release-x86_64", root / "x64", {}, root)
        report["native_args"] = execute.call_args.args[0]
        report["arm64"] = validate.smoke("chrome-release-arm64", root / "foreign", {}, root, root / "arm64")
        report["arm64_args"] = execute.call_args.args[0]
    with patch.object(validate.platform, "machine", return_value="x86_64"), \
         patch.object(validate.shutil, "which", return_value=None):
        report["emulator_missing"] = validate.smoke("chrome-release-arm64", root / "foreign", {}, root, root / "arm64")
    result = report
"#,
        json!(root),
    );
    assert_eq!(result["shared"]["status"], "not-run");
    assert_eq!(result["machine"], 183);
    assert_eq!(result["cross"]["reason"], "cross-target output");
    assert_eq!(result["needs_runtime"]["reason"], "requires application runtime");
    assert_eq!(result["calls_before_chromium"], 0);
    contains(&result["invalid"], "ELF");
    assert_eq!(result["native"]["status"], "passed");
    assert_eq!(result["native_args"], json!([x64, "--version"]));
    assert_eq!(result["arm64"]["status"], "passed");
    assert_eq!(result["arm64"]["emulator"], "qemu-aarch64-static");
    assert_eq!(result["arm64_args"], json!(["qemu-aarch64-static", "-L", root.join("arm64"), arm64, "--version"]));
    assert_eq!(result["emulator_missing"]["reason"], "qemu-aarch64-static unavailable");
}

#[test]
#[ignore = "requires managed Python"]
fn crel_probe_checks_the_relocated_word() {
    let fixture = |relocated: u64| {
        let mut bytes = vec![0; 272];
        bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
        Le::put_at(&mut bytes, 24, 0x400108u64);
        Le::put_at(&mut bytes, 32, 64u64);
        Le::put_at(&mut bytes, 54, 56u16);
        Le::put_at(&mut bytes, 56, 1u16);
        Le::put_at(&mut bytes, 64, 1u32);
        Le::put_at(&mut bytes, 68, 6u32);
        for (index, value) in [256u64, 0x400100, 0, 16, 16, 8].into_iter().enumerate() {
            Le::put_at(&mut bytes, 72 + 8 * index, value);
        }
        Le::put_at(&mut bytes, 256, relocated);
        bytes
    };
    let result = mold(
        r#"
    import elf_crel_probe
    def run(bytes_):
        def link(command, **_kwargs):
            Path(command[-1]).write_bytes(bytes(bytes_))
            return subprocess.CompletedProcess(command, 0, "", "")
        with patch.object(elf_crel_probe.subprocess, "run", side_effect=link):
            try:
                return elf_crel_probe.validate_crel_support("reference", {})
            except RuntimeError as error:
                return str(error)
    result = [run(image) for image in data]
"#,
        json!([fixture(0), fixture(0x400108)]),
    );
    contains(&result[0], "not applied");
    assert_eq!(result[1]["status"], "passed");
}

#[test]
#[ignore = "requires managed Python"]
fn failed_rival_preflight_preserves_validation_receipt_and_compiler_interference_propagates() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("blender-debug")).unwrap();
    let result = mold(
        r#"
    root = Path(data["root"])
    def link(command, **_kwargs):
        Path(command[command.index("-o") + 1]).write_bytes(bytes(data["images"]["x64"]))
        return 1.0, 0, True, ""
    arms = {"bald": "bald", "wild": "wild"}
    replacements = {
        "run": link, "assert_no_compilers": lambda: None,
        "dynamic_exports": lambda *args: {"exported"},
        "smoke": lambda *args: {"status": "failed", "exit_code": -11},
    }
    with contextlib.ExitStack() as stack:
        for name, value in replacements.items():
            stack.enter_context(patch.object(runner, name, value))
        rejected, validated, receipts = runner.preflight_rivals(
            arms, root / "blender-debug", root, {}, {}, None,
            {"class": 2, "endianness": 1, "type": 3, "machine": 62}, {"exported"})
    with patch.object(runner, "assert_no_compilers", side_effect=RuntimeError("compiler interference")):
        try:
            interference = runner.preflight_rivals(arms, Path("workload"), Path("unused"), {}, {}, None, {}, set())
        except RuntimeError as error:
            interference = str(error)
    result = [sorted(rejected), validated, receipts, interference]
"#,
        json!({"root": root, "images": machine_images()}),
    );
    assert_eq!(result[0], json!(["wild"]));
    assert_eq!(result[1], json!({}));
    assert_eq!(result[2]["wild"]["scored"], false);
    assert_eq!(result[2]["wild"]["validation"]["runtime"]["exit_code"], -11);
    assert_eq!(result[2]["wild"]["validation"]["missing_exports"], json!([]));
    contains(&result[3], "compiler interference");
    assert!(!root.join("wild.preflight").exists());
}

#[test]
#[ignore = "requires managed Python"]
fn captured_flags_stage_and_reuse_the_correct_bald_driver_alias() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let bald = root.join("bin/bald");
    fs::create_dir(bald.parent().unwrap()).unwrap();
    fs::write(&bald, b"").unwrap();
    fs::write(root.join("lld.rsp"), "-z now --gc-sections --undefined-version -mllvm -x a.o\n").unwrap();
    fs::write(root.join("gnu.rsp"), "-plugin lto.so --push-state -z relro a.o\n").unwrap();
    let result = mold(
        r#"
    root = Path(data)
    binary = root / "bin/bald"
    result = [[corpus.captured_flavor(root / name) for name in ["lld.rsp", "gnu.rsp"]],
              [runner.bald_as(binary, flavor, root / "as") for flavor in ["ld", "ld.lld", "ld.lld"]]]
"#,
        json!(root),
    );
    assert_eq!(result[0], json!([["ld.lld", ["-mllvm"]], ["ld", []]]));
    let link = root.join("as/ld.lld");
    assert_eq!(result[1], json!([bald, link, link]));
    assert_eq!(link.canonicalize().unwrap(), bald.canonicalize().unwrap());
}

#[test]
#[ignore = "requires managed Python"]
fn file_digests_reuse_persisted_records_and_rehash_same_size_rewrites() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("input.o"), b"first").unwrap();
    fs::write(root.join("racy.o"), b"first").unwrap();
    let result = mold(
        r#"
    import bench_manifest as manifest
    root = Path(data)
    source, cache, racy = root / "input.o", root / "digests.json.gz", root / "racy.o"
    with patch.object(manifest, "_RACY_WINDOW_NS", 0):
        first = manifest.sha256(source)
    manifest.save_digest_cache(cache)
    manifest._FILE_DIGESTS.clear()
    manifest.load_digest_cache(cache)
    with patch.object(manifest.hashlib, "sha256", side_effect=AssertionError("expected a cached digest")):
        reused = manifest.sha256(source)
    source.write_bytes(b"second")
    changed = manifest.sha256(source)
    initial = manifest.sha256(racy)
    racy.write_bytes(b"third")
    rewritten = manifest.sha256(racy)
    result = [first, reused, changed, initial, rewritten]
"#,
        json!(root),
    );
    assert_eq!(result[0], result[1]);
    assert_ne!(result[0], result[2]);
    assert_eq!(result[0], result[3]);
    assert_ne!(result[3], result[4]);
}
