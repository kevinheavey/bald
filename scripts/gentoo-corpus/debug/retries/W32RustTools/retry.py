"""Prepare and inspect W32 offline Rust retries. All state lives under WORK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
BASE = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/{REV}/"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01/build/"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
ROOT = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
INDEX = {
    "packages.parquet": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "invocations.parquet": "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5",
    "objects.parquet": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
}
PINS = {
    "app-shells/mcfly-0.9.3": "003e9c5400a0b2b70a5dec836e43d99373a3d5be5385f96d6ff66ac29905d15d",
    "app-text/mdbook-0.5.4-r1": "97b89380a448c4804c0ce9b87e593b9fee28ac295a18d417352047aec692af4e",
    "dev-python/minify-html-0.18.1": "8a12ae64a0f82febc127266d33e4a9d02b9de4182129834d3ae0610e967646d2",
    "dev-python/vcsgraph-0.3.3": "04e994c6a15773da274761a11ef3cce0fbe0e31186eb319baf6285bf646ad671",
    "dev-util/fj-cli-0.7.0": "950e567d7223902c2cc15be41bfbcdce07bfd11a8e8807c39421be9abf6aa4df",
    "dev-vcs/stgit-2.6.1": "195e72654ebbe6d0dec07808f0f1e7c9e693bb29a60a531b63448725b953cd7c",
    "media-sound/rescrobbled-0.10.1": "1389ca1d90fdfc431c00fc3bad22745341a155dc2131446a0756761230107cd1",
    "sys-apps/cyme-3.1.0": "a9017c5f24535d55b825bdedd9d4d21f21735a4b64d2de352ef5eec7ee78e129",
    "sys-fs/inotify-tools-4.26.291": "a8d68e818000acd730c8338844c39e6575fe1a4831588bd3cc14311f5a984054",
}
INPUTS = {name: sha for sha, name in (line.split() for line in
          (HERE / "inputs.sha256").read_text().splitlines())}


def check(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"digest mismatch: {path}")


def eligible(link):
    return (link["origin"] == "full-build" and link["machine"] == "x86-64"
            and link["argv0"] in ("ld", "ld.bfd") and link["exit"] == 0
            and link["role"] == "shipped" and link["ebuild_phase"] == "compile"
            and link["output_kind"] in ("dyn", "exec") and link["output"])


def release():
    for name in ("packages.parquet", "invocations.parquet"):
        check(Path(name), INDEX[name])
    filters = [("cpv", "in", list(PINS))]
    rows = pq.read_table("packages.parquet", filters=filters).to_pylist()
    columns = "cpv origin machine argv0 exit role ebuild_phase output_kind output case_id flavor cwd"
    links = pq.read_table("invocations.parquet", filters=filters, columns=columns.split()).to_pylist()
    if sorted(r["cpv"] for r in rows) != sorted(PINS):
        raise ValueError("missing or duplicate CPV")
    for row in rows:
        cpv = row["cpv"]
        targets = [r for r in links if r["cpv"] == cpv and eligible(r)]
        print(cpv, len(targets), [(r["flavor"], r["case_id"]) for r in targets], flush=True)
        if not targets or not row["build_ok"] or row["tree_commit"] != TREE:
            raise ValueError(f"ineligible: {cpv}")
        row["targets"] = targets
        row["dependencies"] = dict(json.loads(row["dependencies"]))
        if row["dependencies"]["dev-lang/rust-bin-1.99.1"]["BINPKGMD5"] != "95624cc25087e28e4dbec047c0023940":
            raise ValueError("Rust dependency drift")
    return rows


def overlay(row, stage, out):
    cpv = row["cpv"]
    manifest = stage / cpv / "recipe.json"
    check(manifest, PINS[cpv])
    recipe = json.loads(manifest.read_text())
    config, = [c for c in recipe["configurations"] if c["use"] == row["use"]]
    files = sorted(Path(f).name for f in config["files"])
    if files != sorted(a["file"] for a in recipe["archives"]):
        raise ValueError("unexpected archive union")
    out.mkdir(parents=True)
    for name, digest in recipe["files"].items():
        src = manifest.parent / "tree" / name
        check(src, digest)
        dst = out / "tree" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    (out / "packages").write_text(cpv + "\n")
    (out / "recipe").write_text(config["ebuild"].removeprefix("gentoo/") + "\n")
    flags = sorted({f.lstrip("+-") for f in row["iuse"].split()})
    switches = [f if f in row["use"].split() else "-" + f for f in flags]
    (out / "switches").write_text(" ".join(["=" + cpv, *switches]) + "\n")
    sums = [f"{sha}  /var/db/repos/gentoo/{f}\n" for f, sha in recipe["files"].items()]
    sums.extend(f"{INPUTS['distfiles/' + f]}  /var/cache/distfiles/{f}\n" for f in files)
    (out / "tree.sha256").write_text("".join(sums))
    (out / "plan.json").write_text(json.dumps(dict(release=REV, row=row, archives=files), indent=2))
    for f in ("compile.sh", "rustc-wrapper"):
        shutil.copy(HERE / f, out / f)


def download(path, url, digest):
    if not path.exists():
        subprocess.run(["curl", "-qfsSL", "--retry", "3", url, "-o", path], check=True)
    check(path, digest)


def unpack_object(path, sha):
    if not path.exists():
        row, = pq.read_table("objects.parquet", filters=[("sha256", "=", sha)]).to_pylist()
        start = row["offset"]
        size = row["stored_size"]
        tmp = Path(path.stem + ".zst")
        subprocess.run(["curl", "-qfsSL", "--retry", "3", "-r", f"{start}-{start + size - 1}",
                        BASE + row["pack"], "-o", tmp], check=True)
        if tmp.stat().st_size != size:
            raise ValueError("wrong range length")
        subprocess.run(["zstd", "-d", tmp, "-o", path], check=True)
    check(path, sha)


def fetch():
    for name, sha in INDEX.items():
        download(Path(name), BASE + name, sha)
    rows = release()
    subprocess.run([sys.executable, DEBUG / "sources.py", "--out", "all", "--cache", "cache",
                    *PINS], check=True)
    unpack_object(Path("base.tar"), ROOT)
    seed = Path("seed")
    (seed / "distfiles").mkdir(parents=True)
    unpack_object(seed / "dbus.gpkg", INPUTS["dbus.gpkg"])
    for name, sha in INPUTS.items():
        dest = seed / name
        if name.startswith("distfiles/"):
            src, = Path("all").glob("*/*/build/" + name)
            shutil.copyfile(src, dest)
        elif name.endswith(".py"):
            shutil.copyfile(DEBUG.parent / name, dest)
        elif name.endswith(".sh"):
            download(dest, BASE + PILOT + name, sha)
        elif name.endswith(".whl"):
            download(dest, WHEELS[name.split("-")[0]], sha)
        elif name == "tree.tar.gz":
            download(dest, "https://codeload.github.com/gentoo/gentoo/tar.gz/" + TREE, sha)
        elif name.endswith(".xz"):
            download(dest, "https://static.rust-lang.org/dist/2026-10-15/" + name, sha)
        check(dest, sha)
    for f in ("inputs.sha256", "setup.sh"):
        shutil.copyfile(HERE / f, seed / f)
    for row in rows:
        overlay(row, Path("all"), Path("plans") / row["cpv"])


WHEELS = {
    "maturin": "https://files.pythonhosted.org/packages/0a/dc/e77f490557cb5e045a75c3d18a7965425ac576235c970dfff4d903eb2c74/maturin-1.16.0-py3-none-manylinux2010_x86_64.manylinux_2_12_x86_64.musllinux_1_1_x86_64.whl",
    "semantic_version": "https://files.pythonhosted.org/packages/6a/23/8146aad7d88f4fcb3a6218f41a60f6c2d4e3a72de72da1825dc7c8f7877c/semantic_version-2.10.0-py2.py3-none-any.whl",
    "setuptools_rust": "https://files.pythonhosted.org/packages/0b/80/909e46e684e47b116ed145bf2a1a8f5f7c9d90e8c3f8f7fce6a529c0068d/setuptools_rust-1.13.0-py3-none-any.whl",
}


def verify_seed(rows):
    check(Path("objects.parquet"), INDEX["objects.parquet"])
    check(Path("base.tar"), ROOT)
    for name, sha in INPUTS.items():
        check(Path("seed") / name, sha)
    for name in ("inputs.sha256", "setup.sh"):
        if (Path("seed") / name).read_bytes() != (HERE / name).read_bytes():
            raise ValueError(f"stale {name}")
    if files(Path("seed")) != set(INPUTS) | {"inputs.sha256", "setup.sh"}:
        raise ValueError("unexpected seed file")
    with tempfile.TemporaryDirectory() as tmp:
        for row in rows:
            expected = Path(tmp) / row["cpv"]
            overlay(row, Path("all"), expected)
            plan = Path("plans") / row["cpv"]
            if files(expected) != files(plan):
                raise ValueError(f"unexpected files in {plan}")
            for name in files(expected):
                if (expected / name).read_bytes() != (plan / name).read_bytes():
                    raise ValueError(f"stale plan: {plan / name}")


def files(root):
    names = set()
    for p in root.rglob("*"):
        if p.is_symlink() or not (p.is_dir() or p.is_file()):
            raise ValueError(f"unexpected input {p}")
        if p.is_file():
            names.add(str(p.relative_to(root)))
    return names


def match(target, record):
    env = record["env"]
    cpv = target["cpv"]
    if (record["flavor"] != "bfd" or record.get("mode", "bfd") != "bfd"
            or record["exit"] != 0 or record.get("output_kind") != target["output_kind"]
            or not record.get("depfile") or record.get("output_error")
            or not re.fullmatch("[a-f0-9]{64}", record.get("output_sha256", ""))
            or env.get("EBUILD_PHASE") != "compile"
            or f"{env.get('CATEGORY')}/{env.get('PF')}" != cpv):
        return False
    expected = os.path.normpath(os.path.join(target["cwd"], target["output"]))
    actual = os.path.normpath(os.path.join(record["cwd"], record["output"]))
    # Cargo's extra-filename fingerprint changes with compiler flags.
    stem = re.sub(r"-[0-9a-f]{16}$", "", expected)
    return actual == expected if stem == expected else bool(re.fullmatch(re.escape(stem) + "-[0-9a-f]{16}", actual))


def verify_flags(plan, effective):
    row = plan["row"]
    if sorted(effective["A"].split()) != plan["archives"]:
        raise ValueError("effective A mismatch")
    if set(effective["USE"].split()) != set(row["use"].split()) or effective["LDFLAGS"] != row["ldflags"]:
        raise ValueError("USE or LDFLAGS mismatch")
    for name in ("CFLAGS", "CXXFLAGS"):
        if effective[name].split() != ["-O0", "-g", "-pipe"]:
            raise ValueError(name)


def compare_vdb(row, packages):
    installed = {p["cpv"]: p for p in packages}
    missing = []
    for name, expected in row["dependencies"].items():
        if name == row["cpv"]:
            continue
        if name not in installed:
            missing.append(name)
        elif any(installed[name].get(k) != v for k, v in expected.items()):
            raise ValueError(f"installed dependency mismatch: {name}")
    return sorted(missing)


def report(root):
    plan = json.loads((root / "plan.json").read_text())
    row = plan["row"]
    if (root / "status").read_text().strip() != "0":
        raise ValueError("failed compile")
    verify_flags(plan, json.loads((root / "effective.json").read_text()))
    packages = json.loads((root / "records/installed.json").read_text())["packages"]
    print("Release dependencies outside VDB", compare_vdb(row, packages))
    calls = list(root.glob("rustc.*"))
    crates = set()
    for call in calls:
        args = call.read_bytes().decode().rstrip("\0").split("\0")
        if args[-5:] != ["-Copt-level=0", "-Cdebuginfo=2", "-Cstrip=none",
                         "-Clinker-features=-lld", "-Clink-arg=-fuse-ld=bfd"]:
            raise ValueError("unexpected rustc flags")
        crates.add(args[args.index("--crate-name") + 1])
    records = [(p.name, json.loads(p.read_text())) for p in (root / "records/links-bfd").glob("*.json")]
    for target in row["targets"]:
        name = re.sub("-[0-9a-f]{16}$", "", Path(target["output"]).name)
        crate = name[3:-3] if name.endswith(".so") else name
        ids = [path for path, r in records if match(target, r)]
        if crate not in crates or not ids:
            raise ValueError(f"missing rustc or BFD evidence for {name}")
        print(row["cpv"], target["case_id"], name, ids, len(calls), "rustc calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["fetch", "release", "report", "verify"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cpv", choices=sorted(PINS), help="restrict runner input to a known CPV")
    args = parser.parse_args()
    if args.cpv and args.action != "verify":
        parser.error("--cpv is only for verify")
    if args.action == "report":
        report(args.directory)
    else:
        os.chdir(args.directory)
        if args.action == "fetch":
            fetch()
        else:
            rows = release()
            if args.action == "verify":
                verify_seed(rows)
