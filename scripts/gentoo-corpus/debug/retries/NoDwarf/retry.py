#!/usr/bin/env python3
"""Generate exact package.env entries and evidence offline from Source staging."""

import argparse
import hashlib
import json
from pathlib import Path

import pyarrow.parquet as pq

RELEASE = "ccdc15369331c3f30017552b19ee2e2250848f6e"
PACKAGES = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
BASE = "-O0 -g -pipe"
MALOC = "dev-libs/maloc-1.5-r1"
OPENLIBM = "sci-libs/openlibm-0.8.7"
# SHA256 of Source's recipe.json covers all file hashes and the configuration.
RECIPES = {
    "app-portage/cpuid2cpuflags-18": "54f142c473503e72ad02ebc0c7b7eb6963e50fe8176cf3c7159ccf5818ef7a8f",
    MALOC: "33bae03d188f945e19578918e969347c8896e0947bd2ab3cb2128bcfad47d29f",
    OPENLIBM: "e9d4b9c259eba4990c35b9d46dac3d55fa5b3f78ba1098eab50e78b7d7cbfcc4",
    "sys-apps/which-2.23": "d17d7d81cb944844e6104423505215ec863cedb8264c3a6a7dfde597fd4269ba",
    "sys-process/time-1.10": "6606a13847d7763310fa19e501ba56eb3f9f9cefc32a8f82793ceb8f581fadf9",
}


def verify(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA256 mismatch for {path}")
    return data


def inputs(stage, cpv):
    root = stage / cpv
    recipe = json.loads(verify(root / "recipe.json", RECIPES[cpv]))
    for subdir, hashes in [
        ("tree", recipe["files"]),
        ("build/distfiles", {a["file"]: a["sha256"] for a in recipe["archives"]}),
    ]:
        folder = root / subdir
        actual = set()
        for path in folder.rglob("*"):
            if path.is_symlink():
                raise ValueError(f"unexpected symlink {path}")
            if not path.is_dir():
                actual.add(str(path.relative_to(folder)))
        if actual != hashes.keys():
            raise ValueError(f"unexpected file set in {folder}")
        for name, digest in hashes.items():
            verify(folder / name, digest)
    return recipe


def settings(cpv, row):
    flags = BASE if cpv in (MALOC, OPENLIBM) else BASE + " -g3"
    env = {"CFLAGS": flags, "CXXFLAGS": flags, "LDFLAGS": row["ldflags"]}
    if cpv == MALOC:
        # Pass the convenience libraries' PIC objects directly through libtool.
        env["MAKEOPTS"] = "${MAKEOPTS}" + "".join(
            f" {name.upper()}_LIBS=../{name}/*.lo" for name in ("base", "vsys", "vsh", "psh")
        )
    if cpv == OPENLIBM:
        # Suppressing assembly duplicates lets src/Make.files supply the C functions.
        env["MAKEOPTS"] = "${MAKEOPTS} amd64_SRCS=fenv.c"
    return env


def generate(stage, packages, out):
    verify(packages, PACKAGES)
    rows = pq.read_table(packages, filters=[("cpv", "in", list(RECIPES))]).to_pylist()
    records = []
    entries = []
    for cpv in RECIPES:
        source = inputs(stage, cpv)
        row, = [r for r in rows if r["cpv"] == cpv]
        config, = source["configurations"]
        if not row["build_ok"] or row["deps_exit"] or row["use"] != config["use"]:
            raise ValueError(f"release configuration mismatch for {cpv}")
        dependencies = row.pop("dependencies")
        env = settings(cpv, row)
        records.append(dict(source=source, release=RELEASE, package=row,
                            dependencies=json.loads(dependencies),
                            dependencies_sha256=hashlib.sha256(dependencies.encode()).hexdigest(),
                            baseline=BASE, retry=env))
        entries.append(f"={cpv} nodwarf-{cpv.split('/')[1]}.conf\n")

    out.mkdir()
    (out / "env").mkdir()
    (out / "package.env").mkdir()
    for entry, record in zip(entries, records):
        content = "".join(f'{k}="{v}"\n' for k, v in record["retry"].items())
        (out / "env" / entry.split()[1]).write_text(content)
    (out / "package.env/zz-nodwarf").write_text("".join(entries))
    (out / "evidence.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("packages", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.stage, args.packages, args.out)
