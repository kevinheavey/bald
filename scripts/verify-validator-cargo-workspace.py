#!/usr/bin/env python3
"""Replay every final Rust link from the Cargo workspace benchmark's edits.

Keep Rust incremental compilation and debug information. Request full Bald
links. Only the application outputs, not Cargo's scheduling or rustc's
incremental code generation, receive validator verdicts.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

from script_support import load_script, positive_int, save_json, sha256_file
from static_elf_verification import require

bench = load_script("bench-cargo-workspace.py")
floors = load_script("verify-validator-floors.py")
survey = load_script("validator-corpus.py")
ROOT = Path(__file__).resolve().parents[1]


def build(root, env, stage, args, common, local):
    stamps = stage / "stamps"
    stamps.mkdir()
    cmd = ["cargo", "test", "--offline", "--no-run", "--tests", "--manifest-path", str(root / "Cargo.toml"),
           "-p", "suite", "-j", str(args.jobs), "--message-format=json-render-diagnostics"]
    lines = subprocess.check_output(cmd, cwd=ROOT, env=dict(env, STAGE=str(stage), BENCH_STAMPS=str(stamps)),
                                    text=True, timeout=300)
    # Execute every target including Cargo cache hits. Keep a separate
    # observation of which artifacts are fresh according to Cargo.
    artifacts = {}
    for row in map(json.loads, lines.splitlines()):
        if row.get("reason") != "compiler-artifact" or not row.get("executable"):
            continue
        name, app = row["target"]["name"], Path(row["executable"])
        index = int(name.removeprefix("target"))
        expected = index + common + (local if index == 0 else 0)
        value = subprocess.check_output([app], text=True, timeout=30)
        require(value == f"{expected}\n" and name not in artifacts, f"unexpected {name} output {value!r}")
        artifacts[name] = (app, row["fresh"])
    require(set(artifacts) == {f"target{i}" for i in range(args.targets)}, "incomplete executable set")
    return artifacts


def check(stage, args, driver, digest, artifacts, case, previous):
    expected = set(artifacts) if not case.startswith("local") else {"target0"}
    current = {name: app for name, (app, fresh) in artifacts.items() if not fresh}
    require(set(current) == expected, f"{case} rebuilt {list(current)}")
    pins = sorted(stage.glob("*.pin"))
    require(len(pins) == len(expected) == len(list((stage / "stamps").iterdir())), f"{case} link count")
    for name in set(artifacts) - expected:
        require(artifacts[name][0].read_bytes() == previous[name], f"{case} changed fresh {name}")
    items = []
    for path in pins:
        bundle, pin = path.with_suffix(""), path.read_text().strip()
        require(sha256_file(bundle / "manifest.json") == pin, "manifest pin mismatch")
        manifest = json.loads((bundle / "manifest.json").read_bytes())
        require(manifest["driver"] == str(driver) and manifest["driver_sha256"] == digest, "wrong linker")
        argv = manifest["record"]["argv"]
        name, = [name for name, app in current.items() if str(app) == argv[argv.index("-o") + 1]]
        app = current.pop(name)
        items.append((name, app, bundle, pin, manifest, previous.get(name)))

    def verify_one(item):
        name, app, bundle, pin, manifest, prev_bytes = item
        require(sha256_file(app) == manifest["output_sha256"], f"unsealed {name}")
        row = survey.replay(name, bundle, pin, args)
        require(row["status"] == "verified" and not row["blockers"], str(row))
        row.update(stage=case, controls=[])
        if prev_bytes is not None:
            # Give a stale output its own valid manifest digest against
            # current inputs. Never execute these negative controls.
            # A zero-valued return can use a shorter instruction. The
            # first shared edit can therefore change contribution sizes.
            reason = "contradiction:" if case == "shared1" else "unrelocated byte"
            cases = [("stale " + name, reason, prev_bytes)]
            row["controls"] = floors.controls(bundle, manifest, cases, args)
        return name, app.read_bytes(), row

    workers = min(args.jobs, len(items))
    if workers <= 1:
        results = [verify_one(item) for item in items]
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(verify_one, items))
    for name, app_bytes, row in results:
        previous[name] = app_bytes
        yield row


def verify(root, args):
    bench.fixture(root, args.targets)
    driver = root / "ld.bfd"
    driver.symlink_to(args.linker.resolve(strict=True))
    digest = sha256_file(driver)
    shim = root / "snapshot"
    shim.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$STAGE/$$" "$REAL" "$@" > "$STAGE/$$.pin"\n')
    shim.chmod(0o700)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("BALD_", "CARGO_PROFILE_"))}
    flags = ["-Clinker=" + str(root / "driver"), "-Clink-arg=-Wl,--no-incremental,--no-fork"]
    env.update(BENCH_LINKER=str(shim), SNAPSHOT=str(args.snapshot.resolve(strict=True)), REAL=str(driver),
               CARGO_TARGET_DIR=str(root / "target"), XDG_CACHE_HOME=str(root / "cache"),
               CARGO_INCREMENTAL="1", CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags))
    previous = {}
    rows = []
    for case, common, local in [("clean", 0, 0), ("local1", 0, 1), ("local2", 0, 2),
                                ("shared1", 1, 2), ("shared2", 2, 2)]:
        if case.startswith("local"):
            bench.target(root, 0, local)
        elif common:
            bench.shared(root, common)
        with tempfile.TemporaryDirectory(dir=root) as temp:
            stage = Path(temp)
            artifacts = build(root, env, stage, args, common, local)
            for row in check(stage, args, driver, digest, artifacts, case, previous):
                print(case, row["application"], row["diagnostic"].splitlines()[0],
                      "stale rejected" if row["controls"] else "", flush=True)
                rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True, help="link_snapshot example binary")
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--targets", type=positive_int, default=2)
    parser.add_argument("--jobs", type=positive_int, default=2)
    parser.add_argument("--json", type=Path)
    parser.set_defaults(timeout=300, runs=0)
    args = parser.parse_args()
    if args.targets < 2:
        parser.error("need at least two workspace binaries")
    digest = sha256_file(args.validator)
    with tempfile.TemporaryDirectory() as temp:
        rows = verify(Path(temp), args)
    require(digest == sha256_file(args.validator), "validator changed during replay")
    if args.json:
        save_json(args.json, dict(validator_sha256=digest, targets=args.targets, jobs=args.jobs, links=rows))


if __name__ == "__main__":
    main()
