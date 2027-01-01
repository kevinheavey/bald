"""Run the automatic bounded-reader rule against the release Zstd closure."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from measure import digest
import native_release
from research import bazel
import ruzstd_release as release
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash
import zstd_fallback_source as reader
import zstd_prefixes
import zstd_reader


CASE = Path(__file__).with_name("zstd_translation")


def original():
    statement = (reader.READ + reader.ERROR).removesuffix("?;")
    if reader.original()[1].count(statement) != 1:
        raise ValueError("different release read")
    code = (CASE / "library.rs.in").read_text()
    if code.count("@READ@") != 4:
        raise ValueError("review positive site and three negative controls")
    return code.replace("@READ@", statement)


def probe(root, expected, source):
    # Exercise the installed translator command on a small *real* Cargo
    # graph. Bind both selected registry units back to the Bald probe.
    repo = ROOT.parents[2]
    tool = root / "scripts/rattle/translator"
    tool.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, tool / name)
    for name in ("src", "compiler"):
        shutil.copytree(ROOT / name, tool / name)
    shutil.copyfile(repo / "rust-toolchain.toml", root / "rust-toolchain.toml")
    shutil.copyfile(repo / "Cargo.lock", root / "Cargo.lock")
    (root / "src").mkdir()
    (root / "src/lib.rs").write_text(source)
    profile = tomllib.loads((repo / "Cargo.toml").read_text())["profile"]["release"]
    settings = "".join(f"{k} = {json.dumps(v)}\n" for k, v in profile.items())
    lines = [native_release._requirement(key, expected[key]) for key in ("ruzstd", "twox_hash")]
    (root / "Cargo.toml").write_text(
        '[workspace]\nresolver="3"\n[package]\nname="reader"\nversion="0.1.0"\nedition="2024"\n'
        '[profile.release]\n' + settings + '[dependencies]\n' + "".join(lines))
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1", "--filter-platform", TARGET],
                   cwd=root, stdout=subprocess.DEVNULL, check=True)
    env = dict(os.environ, RATTLE_ROOT=str(WORKSPACE.resolve(strict=True)), CARGO_NET_OFFLINE="true",
               CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0")
    target = tool / "target"
    subprocess.run(["cargo", "build", "--quiet", "--locked", "--offline", "--target-dir", target],
                   cwd=tool, env=env, check=True)
    subprocess.run([target / "debug/bald-rattle", "probe", "reader", "--release"],
                   cwd=tool, env=env, check=True)
    return (target / "selection").resolve(strict=True)


def generated(run, reference, source):
    manifest, read = release_probe(run, "reader")
    packages = read("plan.json")["packages"]
    item = packages["reader"]
    label, _, dep, expected, *_ = reference
    wanted = {"ruzstd": label, "twox_hash": dep}
    if (manifest["status"] != "succeeded" or set(packages) != {*wanted, "reader"}
            or read("probes.json") != {k: {"stage": "passed MIR"} for k in packages}
            or item["features"] or item["dependencies"] != sorted(wanted)
            or item["cargo_profile"]["name"] != "release" or item["cargo_profile"]["opt_level"] != "3"):
        raise ValueError("need the complete release probe")
    for key, tag in wanted.items():
        if (packages[key]["label"] != tag or packages[key]["features"] != expected[key]["features"]
                or packages[key]["package_id"] != expected[key]["package_id"]):
            raise ValueError(("different decoder input", key))
        package(tag, key)
    change, = item["transformations"]
    helper = zstd_reader.TEMPLATE
    after = source.replace(".read_to_end(", ".__zstd_read(", 1) + "\n" + helper.read_text()
    path = package(item["label"], "reader")
    before = source.encode()
    at = before.index(b".read_to_end(") + 1

    def site(pos, what, old, new):
        return dict(file="lib.rs", byte=pos, kind=what, original=sha256(old).hexdigest(),
                    generated=sha256(new).hexdigest())

    if (change["rule"] != "bounded Zstd reads" or change["validated"] != ["library", "test"]
            or change["rustc_commit"] != "0ef1bc386059596dada8fb65b50425aab2ea637a"
            or change["decoder_sha256"] != "b2f1084f57256ca8ee5cd5782e52f4d541d19c52801429846121c0ef0f34b8cb"
            or change["helper_sha256"] != digest(helper)
            or change["edits"] != [site(len(before), "bounded read schedule", b"", b"\n" + helper.read_bytes()),
                                   site(at, "bounded read", b"read_to_end", b"__zstd_read")]
            or (path / "src/lib.rs").read_text() != after):
        raise ValueError("incorrect reader selection or changed helper")
    return item["label"], path


def controls(work, reference, original_path, staged_path):
    flags, _ = native_release.artifacts([release.REQUEST], ["ruzstd", "twox_hash"], expected=reference[3])
    base = flags[:flags.index("--extern")]
    programs = {}
    for name, path in (("original", original_path), ("staged", staged_path)):
        target = work / name
        target.mkdir()
        library = target / "libreader.rlib"
        subprocess.run([*flags, "--crate-name=reader", "--crate-type=rlib", "-Cembed-bitcode=yes",
                        path / "src/lib.rs", "-o", library], check=True)
        exe = target / "read"
        subprocess.run([*base, "--extern", f"reader={library}", CASE / "main.rs", "-o", exe], check=True)
        programs[name] = exe
    return programs


def stage(root, reader_label, path, source):
    # The unchanged control is identical except for restoring the input
    # library, including the standard Read::read_to_end call.
    library = root / "reader"
    shutil.copytree(path, library)
    (library / "src/lib.rs").write_text(source)
    for kind, label in (("selected", reader_label), ("stock", f"//{root.name}/reader")):
        app = root / kind
        (app / "src").mkdir(parents=True)
        shutil.copyfile(CASE / "main.rs", app / "src/main.rs")
        (app / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_binary")\n'
            f'rattle_binary(name="{kind}", crate_edition="2024", cc_deps=[], const_eval=True, '
            f'debug_assertions=False, proved=False, o3=True, fallback=False, deps=["//library/std","{label}"])\n')


def executable(root, kind):
    bazel(f"//{root.name}/{kind}")
    path = WORKSPACE / "bazel-bin" / root.name / kind / kind
    if (not path.with_suffix(".unproved").is_file() or path.with_suffix(".verdict").exists()
            or digest(path) != digest(path.with_suffix(".unproved"))):
        raise ValueError("unexpected proof status")
    return path


def run(report, gdb):
    reference = release.inputs(report)
    decoder, _, dep, expected, detector, _, _ = reference
    stamp = tree_hash(CASE)
    source = original()
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="automatic_reader_") as folder):
        work, root = Path(name), Path(folder)
        run = probe(work, expected, source)
        label, staged = generated(run, reference, source)
        proof = bazel(label, check=False)
        if not proof.returncode:
            raise ValueError("review new dependency proofs")
        evidence = release.diagnostics(proof.stderr, decoder, dep, detector)
        errors = {k: v["errors"] for k, v in evidence["actions"].items()}
        if errors != {"rt_cpu": 3, "ruzstd": 16, "ruzstd.tests": 6, "twox_hash": 16, "twox_hash.tests": 16}:
            raise ValueError(("unexpected decoder proof", errors))
        print("raw library theorem refused", json.dumps(evidence, sort_keys=True), flush=True)
        programs = controls(work, reference, work, staged)
        stage(root, label, staged, source)
        before = tree_hash(root)
        app = programs["rattle_unproved"] = executable(root, "selected")
        stock = executable(root, "stock")
        checks = {p: digest(p) for p in [stock, *programs.values()]}
        zstd_prefixes.regression(work, programs["original"], stock, app, gdb)
        totals, response_hash = zstd_prefixes.compare(programs)
        if (tree_hash(root) != before or stamp != tree_hash(CASE) or generated(run, reference, source) != (label, staged)
                or checks != {p: digest(p) for p in checks} or release.inputs(report) != reference
                or original() != source or (work / "src/lib.rs").read_text() != source):
            raise ValueError("changed reader inputs")
        print("matched release Rust, staged Rust and unproved Rattle twice", label, dict(totals), response_hash)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", type=Path, help="check the actual read requests in all five regressions")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
