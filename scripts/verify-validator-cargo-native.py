#!/usr/bin/env python3
"""Validate a Cargo build script, its C archive and two Rust consumers on Linux."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

graph = load_script("verify-validator-cargo-graph.py")
cargo = graph.cargo
APPS = ("left", "right")
ARCHIVE = "libanswer.a"
BUILD = r'''
use std::{env, path::PathBuf, process::Command};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for file in ["answer", "other"] {
        let source = format!("{file}.c");
        println!("cargo:rerun-if-changed={source}");
        assert!(Command::new("cc").args(["-O2", "-fPIC", "-c", &source, "-o"])
            .arg(out.join(format!("{file}.o"))).status().unwrap().success());
    }
    assert!(Command::new("ar").current_dir(&out).args(["crsD", "libanswer.a", "answer.o", "other.o"])
        .status().unwrap().success());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=answer");
}
'''


def release_workspace(root, panic):
    # Exercise both a compile-time host dependency and a target library.
    with (root / "Cargo.toml").open("a") as f:
        f.write(f"""
[workspace]
members = ["ordinal", "consumer"]
[dependencies]
ordinal = {{ path = "ordinal" }}
consumer = {{ path = "consumer" }}
[profile.release]
panic = "{panic}"
codegen-units = 4
""")
    for name in ("ordinal", "consumer"):
        (root / name / "src").mkdir(parents=True)
        manifest = f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2024"\n'
        if name == "ordinal":
            manifest += '[lib]\nproc-macro=true\n'
        (root / name / "Cargo.toml").write_text(manifest)
    (root / "ordinal/src/lib.rs").write_text("""
use proc_macro::TokenStream;
#[proc_macro]
pub fn index(input: TokenStream) -> TokenStream {
    match input.to_string().as_str() {
        "left" => "0", "right" => "1", _ => panic!("unknown consumer")
    }.parse().unwrap()
}
""")
    (root / "consumer/src/lib.rs").write_text(
        "#[inline(never)] pub fn total(value: i32, index: i32) -> i32 { value + index }\n")


def project(root, env, panic):
    (root / "src/bin").mkdir(parents=True)
    shutil.copyfile(graph.ROOT / "rust-toolchain.toml", root / "rust-toolchain.toml")
    (root / "Cargo.toml").write_text('[package]\nname="native-pair"\nversion="0.1.0"\nedition="2024"\n')
    (root / "build.rs").write_text(BUILD)
    (root / "other.c").write_text("int other(void) { return 17; }\n")
    if panic:
        release_workspace(root, panic)
    for i, app in enumerate(APPS):
        value = "unsafe { answer() + other() }"
        result = f"consumer::total({value}, ordinal::index!({app}))" if panic else f"{value} + {i}"
        (root / f"src/bin/{app}.rs").write_text(
            'unsafe extern "C" { fn answer() -> i32; fn other() -> i32; }\n'
            'fn main() { println!("{}", ' + result + '); }\n')
    subprocess.run(["cargo", "generate-lockfile", "--offline"], env=env, cwd=root, check=True, timeout=60)


def exercise(app, name, value):
    output = subprocess.check_output([app], timeout=30)
    require(output == f"{value + 17 + APPS.index(name)}\n".encode(), f"{app} unexpected result {output}")


def archive_digest(manifest, path):
    row, = [r for r in manifest["files"] if r["path"] == str(path)]
    require(row["sha256"] and manifest["record"]["argv"].count("-lanswer") == 1, "missing C archive")
    return row["sha256"]


def builds(args, driver, root, env, report):
    previous = original = None
    histories = {name: {} for name in APPS}
    for label, value in [("cold", 7), ("noop", 7), ("dependency", 9), ("undo", 7), ("restart", 7)]:
        if label not in ("noop", "restart"):
            (root / "answer.c").write_text(f"int answer(void) {{ return {value}; }}\n")
        links = args.work / ("links-" + label)
        targets = ["--release", "--bins"] if args.release_workspace else ["--bins"]
        records = cargo.compile_targets(root, links, env, targets)
        programs = cargo.native_artifacts(records, previous)
        apps = {r["target"]: p for p, r in programs.items() if r["kind"] == "bin"}
        macros = [r["target"] for r in programs.values() if r["kind"] == "proc-macro"]
        require(macros == (["ordinal"] if args.release_workspace else []), "wrong proc-macro inventory")
        require(apps.keys() == set(APPS) and len(programs) == 3 + len(macros)
                and sum(r["kind"] == "custom-build" for r in programs.values()) == 1, "wrong native inventory")
        active = {p: r for p, r in programs.items() if not r["fresh"]}
        expected = programs.keys() if label == "cold" else set() if label in ("noop", "restart") else set(apps.values())
        require(active.keys() == expected, f"{label} unexpected rebuilt programs {active}")
        build, = [r for r in records if r["reason"] == "build-script-executed"]
        archive = Path(build["out_dir"]) / ARCHIVE
        digest = sha256_file(archive)
        other = sha256_file(archive.parent / "other.o")
        products = digest, other, {p: r["sha256"] for p, r in programs.items()}
        if label == "cold":
            original = products
        elif label == "dependency":
            require(digest != original[0] and other == original[1], "expected a one-member edit")
        else:
            require(products == original, f"{label} did not reproduce the cold build")
        stage = dict(stage=label, links=[], driver_sha256=report["driver_sha256"], archive_sha256=digest,
                     cached=sorted(r["target"] for r in programs.values() if r["fresh"]))
        captures = cargo.check(links, driver, active, stage, args)
        require(all(row.get("controls") for row in stage["links"]), f"{label} unchecked link")
        for name, path in apps.items():
            history = histories[name]
            prior = next(reversed(history.values())) if history else None
            current = captures.get(path, prior)
            manifest = graph.pinned(*current)
            require(archive_digest(manifest, archive) == digest, "archive does not match build script output")
            if args.release_workspace:
                files = {Path(f["path"]).name for f in manifest["files"] if f["sha256"]}
                units = sum(p.startswith(name + ".") and "-cgu." in p and p.endswith(".rcgu.o") for p in files)
                require(units >= 2 and any(p.startswith("libconsumer-") and p.endswith(".rlib") for p in files),
                        f"{name} missing codegen units or Rust dependency")
                stage.setdefault("observed_codegen_units", {})[name] = units
            if prior and path in captures:
                row, = [r for r in stage["links"] if r["target"] == name]
                row["stale_archive"] = graph.reject_old_input(args, prior, current, archive, "changed caller instructions")
            history[label] = current
            exercise(path, name, value)
        report["stages"].append(stage)
        previous = programs
    return histories


def publish(args, driver, outputs, histories, report):
    streams = {}
    for name, history in histories.items():
        sequence = list(history.items())
        if name == "right" and args.commit_crash:
            new = history["dependency"]
            sequence[2:3] = [("interrupted", new), ("recovery", new)]
        streams[name] = graph.publications(args, driver, outputs / name, name, sequence, interrupted_archive=ARCHIVE)
    latest = {}

    def advance(name, stage):
        row = next(streams[name])
        changed = stage in ("dependency", "interrupted", "undo")
        require(row["stage"] == stage and row["changed"] == ([ARCHIVE] if changed else []), str(row))
        if stage in ("dependency", "undo"):
            require(row["route"] in ("patch-link", "replace-link"), f"full fallback {row}")
        value = 9 if stage in ("dependency", "interrupted", "recovery") else 7
        if stage == "noop":
            value = latest[name][1]
        latest[name] = row["output_sha256"], value
        for app, (digest, result) in latest.items():
            require(sha256_file(outputs / app) == digest, f"{stage} changed {app}")
            exercise(outputs / app, app, result)
        report["incremental"].append(dict(row, consumer=name))

    for stage in ("cold", "noop", "dependency", "undo", "restart"):
        for name in APPS:
            if name == "right" and stage == "dependency" and args.commit_crash:
                for step in ("interrupted", "recovery"):
                    advance(name, step)
            else:
                advance(name, stage)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--release-workspace", choices=("abort", "unwind"),
                        help="check release-profile Cargo links with a proc macro and Rust library")
    parser.add_argument("--commit-crash", action="store_true", help="interrupt the second consumer with test hooks")
    parser.set_defaults(package="native-pair", timeout=600, runs=0, share_inputs=False, replay_only=False)
    args = parser.parse_args()
    args.snapshot = args.snapshot.resolve(strict=True)
    with tempfile.TemporaryDirectory() as tmp:
        args.work = Path(tmp).resolve()
        driver, env = cargo.setup(args.work, args)
        root, outputs = args.work / "project", args.work / "outputs"
        project(root, env, args.release_workspace)
        outputs.mkdir()
        report = dict(driver_sha256=sha256_file(driver), validator_sha256=sha256_file(args.validator),
                      stages=[], incremental=[])
        histories = builds(args, driver, root, env, report)
        if args.release_workspace:
            report["release"] = dict(panic=args.release_workspace, requested_codegen_units=4)
        publish(args, driver, outputs, histories, report)
        require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    save_json(args.json, report)
    print(sum(len(s["links"]) for s in report["stages"]), "Cargo links and",
          len(report["incremental"]), "incremental publications checked")


if __name__ == "__main__":
    main()
