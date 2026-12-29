"""Compare inputs.json to the four public Parquet indexes in cwd."""
import hashlib
import json
import sys
from pathlib import Path

import pyarrow.parquet as pq

from stage import LOCK, check

HASHES = {
    "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
    "sources": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
}


def rows(index, key="cpv", values=LOCK):
    path = Path(index + ".parquet")
    check(path, HASHES[index])
    table = pq.read_table(path, filters=[(key, "in", list(values))])
    result = {row[key]: row for row in table.to_pylist()}
    if len(result) != len(table):
        raise ValueError(f"ambiguous {index}")
    return result


def audit():
    packages, runtime, sources = map(rows, ("packages", "runtime", "sources"))
    objects = rows("objects", "sha256", [d["sha256"] for r in runtime.values()
                                          for d in r["dependencies"]])
    snapshots = {c: dict(json.loads(p["dependencies"])) for c, p in packages.items()}
    common = set.intersection(*map(set, snapshots.values()))

    def check_base(installed):
        rows = sorted((k, installed[k].get("BINPKGMD5"), installed[k].get("USE")) for k in common)
        digest = hashlib.sha256(json.dumps(rows).encode()).hexdigest()
        if len(rows) != 304 or digest != "89564c818c4198a03e2b5ac74c0f4faa0f96413ee100121b03fc88ff4a51668b":
            raise ValueError("unexpected base package, binary or USE")

    for filename in sys.argv[1:]:
        record = json.loads(Path(filename).read_bytes())
        check_base({p["cpv"]: p for p in record["packages"]})
        print(record["target"], "304 base packages matched")

    for cpv, recipe in LOCK.items():
        package = packages[cpv]
        if package["tree_commit"] != "57dec8dc002a965c647f8d7acd4ffb459e7a31fc":
            raise ValueError(cpv)
        installed = snapshots[cpv]
        check_base(installed)
        deps = {}
        for d in runtime.get(cpv, {}).get("dependencies", []):
            meta = installed[d["cpv"]]
            if d["use"] != meta["USE"]:
                raise ValueError(d["cpv"])
            obj = objects[d["sha256"]]
            deps[d["cpv"]] = dict(sha256=d["sha256"], md5=meta["BINPKGMD5"],
                                  pack=obj["pack"], offset=obj["offset"], size=obj["stored_size"])
        if recipe != dict(archive=sources[cpv], use=package["use"], deps=deps):
            raise ValueError(cpv)
        print(cpv, len(deps), "runtime binaries")


if __name__ == "__main__":
    audit()
