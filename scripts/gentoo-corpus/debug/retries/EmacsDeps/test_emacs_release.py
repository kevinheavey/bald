"""Cross-check the offline plans against downloaded, pinned release indexes."""
import json
from pathlib import Path
import sys

import pyarrow.parquet as pq

from stage import LOCK, check
from verify import LDFLAGS, require

HASHES = {
    "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
}


def validate(directory, sources, stage):
    def rows(name, key, values):
        path = directory / (name + ".parquet")
        check(path, HASHES[name])
        data = pq.read_table(path, filters=[(key, "in", list(values))]).to_pylist()
        require(len(data) == len(values) and {r[key] for r in data} == set(values), name)
        return {r[key]: r for r in data}

    targets = LOCK["targets"]
    packages = rows("packages", "cpv", targets)
    runtime = rows("runtime", "cpv", targets)
    objects = rows("objects", "sha256", [o["sha256"] for o in LOCK["binary"].values()])
    for cpv, target in targets.items():
        row = packages[cpv]
        require(row["use"] == target["use"] and row["ldflags"] == LDFLAGS, cpv)
        require(row["tree_commit"] == "57dec8dc002a965c647f8d7acd4ffb459e7a31fc", cpv)
        recipe = json.loads((sources / cpv / "recipe.json").read_text())
        require([a["file"] for a in recipe["archives"]] == target["archives"], cpv)
        for archive in recipe["archives"]:
            require(LOCK["sources"][archive["file"]] == [archive["sha256"], archive["url"]], cpv)
        for path, digest in recipe["files"].items():
            # The source mirror has full Manifests, the Git tree has thin ones.
            if not path.endswith("/Manifest"):
                check(stage / "tree" / path, digest)
        deps = dict(json.loads(row["dependencies"]))
        for name, expected in (LOCK["common"] | target["extras"]).items():
            require(deps[name] == expected, f"{cpv}: {name}")
        require({d["cpv"] for d in runtime[cpv]["dependencies"]} ==
                target["extras"].keys() & LOCK["binary"].keys(), cpv)
        for dep in runtime[cpv]["dependencies"]:
            name = dep["cpv"]
            require(dep["use"] == target["extras"][name]["USE"], name)
            obj = objects[dep["sha256"]]
            require(all(obj[k] == v for k, v in LOCK["binary"][name].items()), name)
        print(cpv, "release metadata matches")


if __name__ == "__main__":
    validate(*map(Path, sys.argv[1:]))
