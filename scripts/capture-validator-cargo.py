#!/usr/bin/env python3
"""Seal and replay a real Cargo binary's final x86-64 Linux link.

Builds and runs trusted workspace code offline. Only the application's final
link is captured. Optional bootstrap builds a Bald driver before the self-link.
Unsupported replay exits 2 and keeps the immutable inputs for further work.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from elf_facts import Elf
from script_support import load_script, save_json, sha256_file
from static_elf_verification import require, section

survey = load_script("validator-corpus.py")
ROOT = Path(__file__).resolve().parents[1]


def cargo(package, env, driver_flags=(), manifest=None, release=False):
    # cargo rustc passes the driver options only to this package's binary.
    # Dependency and build-script links do not go through the capture shim.
    binary = "rg" if package == "ripgrep" else package
    command = ["cargo", "rustc" if driver_flags else "build", "--locked", "--offline", "--quiet",
               "--message-format=json-render-diagnostics", "--package", package, "--bin", binary]
    if release:
        command.append("--release")
    if manifest:
        command.extend(["--manifest-path", str(manifest)])
    if driver_flags:
        command.extend(["--", *driver_flags])
    output = subprocess.check_output(command, cwd=ROOT, env=env, text=True, timeout=3600)
    records = map(json.loads, output.splitlines())
    app, = [Path(row["executable"]) for row in records if row["reason"] == "compiler-artifact"
            and row["target"]["name"] == binary and row["executable"]]
    return app


def std_fixture(work, env):
    # A standalone Cargo package with no registry or workspace dependencies.
    manifest = work / "Cargo.toml"
    manifest.write_text('[workspace]\n[package]\nname = "validator-std"\nversion = "0.1.0"\nedition = "2024"\n')
    (work / "src").mkdir()
    shutil.copyfile(ROOT / "crates/bald-validate/tests/fixtures/validator-std.rs", work / "src/main.rs")
    subprocess.run(["cargo", "generate-lockfile", "--offline", "--manifest-path", str(manifest)],
                   cwd=ROOT, env=env, check=True, timeout=60)
    return manifest


def ripgrep_manifest(work, crate):
    # Use the same published source and lockfile as the cross-link benchmarks.
    version, checksum = load_script("prepare-linux-cross.py").RIPGREP
    source = crate.read_bytes()
    require(hashlib.sha256(source).hexdigest() == checksum, "unexpected ripgrep crate checksum")
    with tarfile.open(fileobj=io.BytesIO(source), mode="r:gz") as archive:
        archive.extractall(work, filter="data")
    return work / f"ripgrep-{version}" / "Cargo.toml", checksum


def check_search(app):
    for pattern, expected in [("βeta", "βeta\n"), ("missing", "")]:
        result = subprocess.run([app, "--no-config", pattern, "-"], text=True, capture_output=True,
                                input="alpha\nβeta\n", timeout=30)
        require(result.returncode == (0 if expected else 1) and result.stdout == expected,
                f"unexpected ripgrep result {result}")


def rust_main_controls(args, pin):
    # Keep the executable, compiler arguments and build ID intact. Pair
    # them with a stale object in a separately pinned copy of the bundle.
    original = args.destination
    require(sha256_file(original / "manifest.json") == pin, "capture changed before controls")
    manifest = json.loads((original / "manifest.json").read_bytes())
    for row in manifest["files"]:
        if not row["sha256"] or not row["path"].endswith(".rcgu.o"):
            continue
        data = (original / row["sha256"]).read_bytes()
        elf = Elf(data)
        symbols = elf.symbols(section(elf, ".symtab"))
        main = [s for s in symbols if s["name"] == "main" and s["type"] == 2 and s["shndx"]]
        if main:
            entry, = main
            break
    else:
        raise ValueError("missing rustc main wrapper")
    # Locate the PC32 field passing the Rust entry point into the runtime.
    text = elf.sections[entry["shndx"]]
    start = entry["value"]
    targets = [table["offset"] + index * 24 + 16
               for table in elf.sections if table["type"] == 4 and table["info"] == entry["shndx"]
               for index, (at, kind, sym, addend) in enumerate(elf.relocations(table))
               if start <= at < start + entry["size"] and kind == 2 and addend == -4 and symbols[sym]["type"] == 2]
    field, = targets
    return stale_objects(args, manifest, [
        ("entry opcode", row, text["offset"] + start, "changed caller instructions"),
        ("entry pointer", row, field, "contradiction: "),
    ])


def stale_objects(args, manifest, controls):
    """Reseal each changed object independently against the original image."""
    original = args.destination
    checks = []
    with tempfile.TemporaryDirectory(dir=original.parent) as temp:
        damaged = Path(temp)
        for blob in original.iterdir():
            if blob.name != "manifest.json":
                os.link(blob, damaged / blob.name)
        for label, row, offset, reason in controls:
            digest = row["sha256"]
            altered = bytearray((original / digest).read_bytes())
            altered[offset] ^= 1
            row["sha256"] = hashlib.sha256(altered).hexdigest()
            with (damaged / row["sha256"]).open("xb") as f:
                f.write(altered)
            path = damaged / "manifest.json"
            path.write_text(json.dumps(manifest))
            row["sha256"] = digest
            result = survey.replay(label, damaged, sha256_file(path), args)
            require(result["status"] == "contradiction" and reason in result["diagnostic"], str(result))
            checks.append(label)
    return checks


def compare(work, driver, app):
    # This is a separate smoke check. Keep scripts/selfhost.sh as the
    # release comparison on hosts with the musl reference workload.
    stage = work / "linked"
    stage.mkdir()
    second = stage / "ld.bfd"
    second.symlink_to(app)
    subprocess.run(["as", "--64", "-o", "probe.o"], cwd=work, text=True, check=True, timeout=30,
                   input=".globl _start\n_start: mov $60,%eax\n mov $42,%edi\n syscall\n")
    for linker, output in [(driver, "first"), (second, "second")]:
        subprocess.run([linker, "--no-fork", "--no-incremental", "--build-id=none", "-static",
                        "-o", output, "probe.o"], cwd=work, check=True, timeout=120)
        require(subprocess.run([work / output], timeout=30).returncode == 42, f"{output}: bad probe")
    require((work / "first").read_bytes() == (work / "second").read_bytes(), "linked Bald disagrees on probe")
    return sha256_file(work / "first")


def capture(args):
    dest = args.destination.absolute()
    if dest.exists() or dest.is_symlink():
        raise ValueError(f"capture destination exists: {dest}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    env = {k: v for k, v in os.environ.items()
           if k not in ("CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS") and not k.startswith("BALD_")}
    if args.package == "ripgrep":
        env = {k: v for k, v in env.items() if not k.startswith("CARGO_PROFILE_") and k != "CARGO_INCREMENTAL"}
    else:
        env.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        env["CARGO_TARGET_DIR"] = str(args.target_dir.resolve() if args.target_dir else work / "target")
        driver = work / "ld.bfd"
        if args.linker:
            driver.symlink_to(args.linker.resolve(strict=True))
        else:
            # Cargo will replace target/debug/bald at the end of the next build.
            shutil.copy2(cargo("bald", env), driver)
        seed = sha256_file(driver)
        shim = work / "shim"
        shim.mkdir()
        wrapper = shim / "ld.bfd"
        wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$DEST" "$REAL" "$@" >"$PIN"\n')
        wrapper.chmod(0o700)
        frozen = work / "frozen"
        pin_file = work / "pin"
        env.update(SNAPSHOT=str(args.snapshot.resolve(strict=True)), DEST=str(frozen),
                   REAL=str(driver), PIN=str(pin_file))
        flags = ["-Clink-self-contained=-linker", "-Clinker=cc", "-Clink-arg=-B" + str(shim) + "/",
                 "-Clink-arg=-Wl,--no-incremental,--no-fork", "-Clink-arg=-fno-use-linker-plugin",
                 "-Clink-arg=-fuse-ld=bfd"]
        manifest = None
        if args.package == "validator-std":
            manifest = std_fixture(work, env)
            # Keep controls independent of the digest of the complete file.
            flags.append("-Clink-arg=-Wl,--build-id=0x1234abcd")
        if args.package == "ripgrep":
            manifest, source_sha256 = ripgrep_manifest(work, args.ripgrep_crate)
        app = cargo(args.package, env, flags, manifest, args.release)
        pin = pin_file.read_text().strip()
        require(pin == sha256_file(frozen / "manifest.json"), "manifest pin mismatch")
        saved = json.loads((frozen / "manifest.json").read_bytes())
        require(saved["driver_sha256"] == seed and saved["driver"] == str(driver), "unexpected final linker")
        require(saved["output_sha256"] == sha256_file(app), "Cargo output differs from sealed final link")
        std, = [f["sha256"] for f in saved["files"] if f["sha256"] and Path(f["path"]).match("libstd-*.rlib")]
        version = subprocess.check_output([app, "--version"], text=True, timeout=30).strip()
        require(args.package in version, version)
        evidence = dict(bootstrap=args.linker is None, std_sha256=std, version=version,
                        rustc=subprocess.check_output(["rustc", "-V"], cwd=ROOT, text=True).strip())
        if args.package == "validator-std":
            require(version == "validator-std 42", version)
            evidence["unwind"] = subprocess.check_output([app, "--panic"], text=True, timeout=30).strip()
            require(evidence["unwind"] == "caught panic", evidence["unwind"])
        if args.package == "ripgrep":
            check_search(app)
            evidence.update(profile="release" if args.release else "dev", crate_sha256=source_sha256)
        if args.package == "bald":
            require(sha256_file(driver) == seed, "seed changed before probe")
            evidence["probe_sha256"] = compare(work, driver, app)
            evidence["seed_matches_output"] = seed == saved["output_sha256"]
        frozen.rename(dest)
    return pin, evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", choices=["validator-std", "bald-lto-build", "bald", "ripgrep"], required=True)
    parser.add_argument("--ripgrep-crate", type=Path, help="published .crate archive with the benchmark checksum")
    parser.add_argument("--release", action="store_true", help="use ripgrep's release profile")
    parser.add_argument("--linker", type=Path, help="existing Bald binary, omit to bootstrap for --package bald")
    parser.add_argument("--target-dir", type=Path, help="reuse a dedicated scratch Cargo target between runs")
    parser.add_argument("--snapshot", type=Path, required=True, help="link_snapshot example binary")
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True, help="new directory for the sealed link")
    parser.add_argument("--json", type=Path, required=True, help="report including the separately retained pin")
    parser.add_argument("--runs", type=int, default=3, help="samples per metric, 0 to omit timing and GNU time")
    parser.set_defaults(timeout=300, max_ms=None, max_rss_kib=None)
    args = parser.parse_args()
    if (args.package == "ripgrep") != bool(args.ripgrep_crate):
        parser.error("--ripgrep-crate is required exactly for --package ripgrep")
    if args.release and args.package != "ripgrep":
        parser.error("--release requires --package ripgrep")
    if args.package != "bald" and not args.linker:
        parser.error("--linker required for non-bootstrap probes")
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    if args.json.resolve().is_relative_to(args.destination.resolve()):
        parser.error("keep the report and pin outside the frozen link")
    if args.target_dir and args.target_dir.resolve().is_relative_to(ROOT / "target"):
        parser.error("use an isolated scratch --target-dir")
    digest = sha256_file(args.validator)
    pin, evidence = capture(args)
    print("sealed", args.package, pin, flush=True)
    row = survey.replay(args.package, args.destination, pin, args)
    if args.package == "ripgrep" and row["status"] == "verified":
        row["controls"] = rust_main_controls(args, pin)
    require(digest == sha256_file(args.validator), "validator changed during measurement")
    row.update(validator_sha256=digest, final_link_only=True, **evidence)
    save_json(args.json, row)
    print(args.package, row["status"], row.get("diagnostic", row.get("error", "")), flush=True)
    if row["status"] == "unsupported" and "error" not in row:
        return 2
    return 0 if row["status"] == "verified" and not row["blockers"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
