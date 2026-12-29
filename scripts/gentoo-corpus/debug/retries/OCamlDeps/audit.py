"""Recheck inputs.json against pinned public tables and sources.py output."""
import json
from pathlib import Path
import sys
import tarfile

import pyarrow.parquet as pq

from retry import LOCK, check, obtain, RELEASE


def audit(cache, stage):
    pins = {
        "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
        "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
        "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
    }
    tables = {}
    for name, digest in pins.items():
        file = name + ".parquet"
        tables[name] = obtain(cache / file, RELEASE + file, digest, True)
    check(cache / "base.tar", "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843")
    with tarfile.open(cache / "base.tar") as src:
        base = {m.name.removeprefix("./var/db/pkg/").removesuffix("/USE")
                for m in src if m.name.startswith("./var/db/pkg/") and m.name.endswith("/USE")}
    targets, deps = LOCK["packages"], LOCK["objects"]
    runtime = pq.read_table(tables["runtime"], columns=["dependencies"])
    available = {(i["cpv"], i["use"], i["sha256"]) for row in runtime.to_pylist()
                 for i in row["dependencies"] if i["cpv"] in deps}
    for name, keys in (("packages", targets), ("runtime", deps)):
        rows = pq.read_table(tables[name], filters=[("cpv", "in", list(keys))]).to_pylist()
        if sorted(r["cpv"] for r in rows) != sorted(keys):
            raise ValueError(name)
        for row in rows:
            cpv = row["cpv"]
            if name == "runtime":
                dep = deps[cpv]
                if dep.get("original"):
                    if (cpv, dep["use"], dep["sha256"]) not in available:
                        raise ValueError(cpv)
                elif row["target_binpkgs"] != [dep["sha256"]]:
                    raise ValueError(cpv)
                continue
            recipe = targets[cpv]
            installed = dict(json.loads(row["dependencies"]))
            if set(installed) != base | {cpv} | set(recipe["dependencies"]):
                raise ValueError(cpv)
            for key in recipe["dependencies"]:
                if (installed[key]["USE"] != deps[key]["use"] or
                        installed[key]["BINPKGMD5"] != deps[key]["build_md5"]):
                    raise ValueError((cpv, key))
            source = json.loads((stage / cpv / "recipe.json").read_bytes())
            configs = [c for c in source["configurations"] if c["use"] == row["use"]]
            if (recipe["use"] != row["use"] or recipe["ldflags"] != row["ldflags"] or
                    source["archives"] != [recipe["archive"]] or len(configs) != 1 or
                    [Path(f).name for f in configs[0]["files"]] != [recipe["archive"]["file"]]):
                raise ValueError(cpv)
    by_hash = {obj["sha256"]: obj for obj in deps.values()}
    rows = pq.read_table(tables["objects"], filters=[("sha256", "in", list(by_hash))])
    for row in rows.to_pylist():
        obj = by_hash.pop(row["sha256"])
        if (obj["pack"], obj["offset"], obj["size"]) != (
                row["pack"], row["offset"], row["stored_size"]):
            raise ValueError(row)
    if by_hash:
        raise ValueError(by_hash)
    print(len(base), "base packages,", len(deps), "dependency objects,", len(targets), "targets")


if __name__ == "__main__":
    audit(*map(Path, sys.argv[1:]))
