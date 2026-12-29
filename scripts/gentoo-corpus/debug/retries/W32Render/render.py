"""Validate exact source configurations and assemble offline Render inputs."""

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RELEASE = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"


def checked(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA256 mismatch: {path}")
    return data


def archive_for(recipe, row):
    cpv = row["cpv"]
    if recipe["cpv"] != cpv or row["tree_commit"] != TREE:
        raise ValueError(cpv)
    config, = (c for c in recipe["configurations"] if c["use"] == row["use"])
    archive, = recipe["archives"]
    source = archive["url"].split("/resolve/")[1].split("/", 1)[1]
    if (config["cpv"] != cpv or archive["cpv"] != cpv
            or [source] != config["files"] or Path(source).name != archive["file"]):
        raise ValueError(f"archive mismatch: {cpv}")
    return archive


def verify_pilot(archive, row, effective, archives):
    """Check both the compile hook and effective.json from pilot capture.sh."""
    expected = [archive["file"]]
    if archives.split() != expected or effective["A"].split() != expected:
        raise ValueError("wrong effective A")
    if set(effective["USE"].split()) != set(row["use"].split()):
        raise ValueError("wrong effective USE")
    for key in ("CFLAGS", "CXXFLAGS"):
        flags = effective[key].split()
        for prefix, want in (("-O", "-O0"), ("-g", "-g")):
            matches = [flag for flag in flags if flag.startswith(prefix)]
            if not matches or matches[-1] != want:
                raise ValueError(f"unexpected {key}")


def stage(work, pilot=None):
    import pyarrow.parquet as pq

    table = work / "packages.parquet"
    checked(table, RELEASE)
    found = False
    for line in (HERE / "recipes.sha256").read_text().splitlines():
        digest, relative = line.split()
        cpv = str(Path(relative).parent)
        if pilot and cpv != pilot[0]:
            continue
        found = True
        row, = pq.read_table(table, filters=[("cpv", "=", cpv)]).to_pylist()
        recipe = json.loads(checked(work / "stage" / relative, digest))
        archive = archive_for(recipe, row)
        if pilot:
            capture = Path(pilot[1])
            verify_pilot(archive, row, json.loads((capture / "effective.json").read_text()),
                         (capture / "archives").read_text())
            continue
        src = work / "stage" / cpv
        dest = work / "bundles" / cpv
        dest.mkdir(parents=True)
        dist = Path("distfiles") / archive["file"]
        inputs = {dist: (src / "build" / dist, archive["sha256"])}
        for name, sha in recipe["files"].items():
            inputs[Path(name).relative_to(row["cp"])] = (src / "tree" / name, sha)
        with (dest / "checksums").open("w") as out:
            for name, (path, sha) in inputs.items():
                (dest / name).parent.mkdir(exist_ok=True)
                (dest / name).write_bytes(checked(path, sha))
                print(sha, name, sep="  ", file=out)
        (dest / "archive").write_text(archive["file"] + "\n")
        row["dependencies"] = json.loads(row["dependencies"])
        (src / "release.json").write_text(json.dumps(row, indent=2))
        print(cpv, archive["file"], archive["sha256"], row["use"])
    if not found:
        raise ValueError("unknown Render CPV")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--pilot", nargs=2, metavar=("CPV", "CAPTURE"))
    args = parser.parse_args()
    stage(args.work, args.pilot)
