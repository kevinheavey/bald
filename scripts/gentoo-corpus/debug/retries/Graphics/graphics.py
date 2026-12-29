"""Prepare one offline build from the pinned Source worker and release inputs."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

import pyarrow.parquet as pq

SOURCE = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
PACKAGES = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
SCRIPTS = {
    "configure.sh": "389ed4c2d5223bbc7ecd2a205ccd4aad78db23eb88008c315c3899ef4cbeab90",
    "capture.sh": "30e55b8f9265f1e0aa2eed974c5f679c5cb0aafe40bbe1ecf3819d67df206b9d",
    "compile.sh": "17de6068b048797e8996bcba560f26866984bfd0513fe49a6577ee1b0e0c6d62",
    "ld-capture.py": "cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80",
    "collect.py": "ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139",
}
PINS = json.loads(Path(__file__).with_name("targets.json").read_text())
TARGETS = tuple(PINS)


def check(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"checksum mismatch: {path}")


def release(path):
    check(path, PACKAGES)
    rows = pq.read_table(path, filters=[("cpv", "in", TARGETS)]).to_pylist()
    if len(rows) != len(TARGETS) or {r["cpv"] for r in rows} != set(TARGETS):
        raise ValueError("expected one release row per target")
    for row in rows:
        if row["tree_commit"] != TREE or row["deps_exit"] != 0:
            raise ValueError(row["cpv"])
        row["dependencies"] = dict(json.loads(row["dependencies"]))
    return {r["cpv"]: r for r in rows}


def prepare(root, cpv, out):
    rows = release(root / "packages.parquet")
    row = rows[cpv]
    # The installed inventory includes the base and sometimes the target itself.
    common = set.intersection(*(set(r["dependencies"]) for r in rows.values()))
    extra = sorted(row["dependencies"].keys() - common - {cpv})
    stage = root / "stage" / cpv
    pins = PINS[cpv]
    check(stage / "recipe.json", pins["recipe_sha256"])
    source = json.loads((stage / "recipe.json").read_text())
    config, = source["configurations"]
    archive, = source["archives"]
    if (source["revision"], source["cpv"], config["use"]) != (SOURCE, cpv, row["use"]):
        raise ValueError("wrong source configuration")
    if (config["ebuild"] != pins["ebuild"] or config["files"] != [pins["archive"]]
            or config["ebuild_sha256"] != pins["ebuild_sha256"]
            or archive["sha256"] != pins["archive_sha256"]):
        raise ValueError("wrong ebuild or distfile")
    for path, digest in source["files"].items():
        full = stage / "tree" / path
        thin = root / "tree" / path
        check(full, digest)
        if thin.name == "Manifest":
            entries = [line for line in full.read_bytes().splitlines() if line.startswith(b"DIST ")]
            if entries != thin.read_bytes().splitlines():
                raise ValueError("Manifest DIST mismatch")
        else:
            check(thin, digest)
    dist = stage / "build/distfiles" / archive["file"]
    check(dist, archive["sha256"])
    seed = out / "seed"
    seed.mkdir(parents=True, exist_ok=False)
    for name, digest in SCRIPTS.items():
        script = root / "build" / name
        check(script, digest)
        shutil.copyfile(script, seed / name)
    (seed / "distfiles").mkdir()
    shutil.copyfile(dist, seed / "distfiles" / dist.name)
    (seed / "packages").write_text(cpv + "\n")
    use = [f"={cpv} -* {row['use']}"]
    mask = []
    for dep in extra:
        use.append(f"={dep} -* {row['dependencies'][dep]['USE']}")
        mask.extend([f"<{dep}", f">{dep}"])
    (seed / "use").write_text("\n".join(use) + "\n")
    (seed / "mask").write_text("\n".join(mask) + "\n")
    (seed / "dependencies").write_text("".join(d + "\n" for d in extra))
    paths = []
    for dep in extra:
        directory = re.split(r"-[0-9]", dep, 1)[0]
        paths.append(f"{directory}/{dep.split('/')[1]}.ebuild")
    (out / "ebuilds").write_text("".join(p + "\n" for p in paths))
    adjustments = {}
    flags = "-O0 -g -pipe"
    if cpv == "media-gfx/jp2a-1.3.2":
        flags += " -g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types"
        (seed / "jp2a.env").write_text(f'CFLAGS="{flags}"\nCXXFLAGS="{flags}"\n')
    if cpv == "media-gfx/pdf2svg-0.2.3-r2":
        adjustments["exclude"] = "dev-lang/python:3.15"
    if cpv == "media-libs/allegro-4.4.3.1-r1":
        patch = Path(__file__).with_name("allegro-pkgconfig.patch")
        digest = "d46ff2411f33981360787891a42f0d862c85f9a5511df2d98b40c54ca182ec63"
        check(patch, digest)
        shutil.copyfile(patch, seed / patch.name)
        adjustments["user_patch"] = {patch.name: digest}
    if cpv == "media-libs/urt-3.2_rc1_p20250101":
        adjustments["MAKEOPTS"] = "-j4 OPTDIRS="
    plan = dict(source=source, release=row, additional_inventory=extra, adjustments=adjustments,
                requested_flags=flags)
    (out / "plan.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("cpv", choices=TARGETS)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.root, args.cpv, args.out)
