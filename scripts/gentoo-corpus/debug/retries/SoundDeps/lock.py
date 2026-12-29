"""Reconstruct the small SoundDeps lock from verified public indexes."""
import hashlib
import json
from pathlib import Path
import sys

import pyarrow.parquet as pq

TARGETS = "media-libs/freeverb3-3.2.1-r4 media-libs/smpeg2-2.0.0-r4 media-sound/jack-audio-connection-kit-0.125.0-r1 media-sound/jack_capture-0.9.73-r1 media-sound/moc-2.6_alpha3-r8 media-sound/ncmpcpp-0.10.1-r1".split()
SUMS = {
    "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
    "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "src/configurations": "2f86eeb062d831007f9f3ba6cd129f72691986908936dfe891e9d452863756e1",
    "src/sources": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
}
BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"


def generate(root):
    def rows(name, **kwargs):
        path = root / (name + ".parquet")
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != SUMS[name]:
                raise ValueError(name)
        return pq.read_table(path, **kwargs).to_pylist()

    def selected(name):
        data = rows(name, filters=[("cpv", "in", TARGETS)])
        if sorted(r["cpv"] for r in data) != sorted(TARGETS):
            raise ValueError(name)
        return {r["cpv"]: r for r in data}

    configs = selected("src/configurations")
    archives = selected("src/sources")
    runtime = {}
    variants = {}
    for row in rows("runtime", columns=["cpv", "base_sha256", "dependencies"]):
        if row["base_sha256"] == BASE:
            runtime[row["cpv"]] = [d["cpv"] for d in row["dependencies"]]
            for d in row["dependencies"]:
                variants.setdefault((d["cpv"], d["use"]), set()).add(d["sha256"])
    objects = {}
    packages = {}
    for cpv, package in selected("packages").items():
        deps = dict(json.loads(package["dependencies"]))
        if cpv == "media-sound/jack-audio-connection-kit-0.125.0-r1":
            names = [n for n in deps if n.startswith(("media-libs/", "media-sound/", "sys-libs/db-"))]
        else:
            names = runtime[cpv]
        for name in names:
            info = deps[name]
            digest, = variants[name, info["USE"]]
            item = dict(sha256=digest, md5=info["BINPKGMD5"], use=info["USE"])
            if objects.setdefault(name, item) != item:
                raise ValueError(name)
        config = configs[cpv]
        archive = archives[cpv]
        if config["use"] != package["use"] or config["files"] != [archive["file"]]:
            raise ValueError(cpv)
        packages[cpv] = dict(config, archive=archive, dependencies=sorted(names),
                             ldflags=package["ldflags"], package_use=package["package_use"])
    locs = rows("objects", filters=[("sha256", "in", [d["sha256"] for d in objects.values()])])
    for item in objects.values():
        loc, = [r for r in locs if r["sha256"] == item["sha256"]]
        item.update(pack=loc["pack"], offset=loc["offset"], size=loc["stored_size"])
    return dict(objects=objects, packages=packages)


if __name__ == "__main__":
    print(json.dumps(generate(Path(sys.argv[1])), indent=2, sort_keys=True))
