"""Rebuild the compact input lock from verified sources.py output and release indexes."""
import hashlib
import json
from pathlib import Path
import sys

import pyarrow.parquet as pq

INDEX = {
    "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
}
DUC = "sys-apps/duc-1.4.5"
TARGETS = {
    "dev-db/libiodbc-3.52.15-r1": None,
    "mail-filter/spamprobe-1.4d-r3": ("app-crypt/heimdal-7.8.0-r3", "sys-libs/db-5.3.28-r11"),
    DUC: (DUC, "dev-db/tokyocabinet-1.4.48-r3"),
}


def generate(work):
    def one(table, value):
        key = "sha256" if table == "objects" else "cpv"
        row, = pq.read_table(work / (table + ".parquet"), filters=[(key, "=", value)]).to_pylist()
        return row

    for name, digest in INDEX.items():
        with (work / (name + ".parquet")).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(name)
    result = {}
    for cpv, provider in TARGETS.items():
        src = work / "src" / cpv
        recipe = json.loads((src / "recipe.json").read_bytes())
        config, = recipe["configurations"]
        archive, = recipe["archives"]
        build = one("packages", cpv)
        if config["use"] != build["use"] or archive["cpv"] != cpv:
            raise ValueError(cpv)
        files = recipe["files"]
        manifest, = [k for k in files if k.endswith("/Manifest")]
        data = (src / "tree" / manifest).read_bytes()
        if hashlib.sha256(data).hexdigest() != files[manifest]:
            raise ValueError(manifest)
        dist = b"".join(line for line in data.splitlines(True) if line.startswith(b"DIST "))
        files[manifest] = hashlib.sha256(dist).hexdigest()
        row = result[cpv] = dict(archive=archive, files=files, release_use=config["use"])
        if provider:
            donor, name = provider
            dep, = [d for d in one("runtime", donor)["dependencies"] if d["cpv"] == name]
            meta = dict(json.loads(one("packages", donor)["dependencies"]))[name]
            obj = one("objects", dep["sha256"])
            if meta["USE"] != dep["use"]:
                raise ValueError(name)
            row["binary"] = dict(dep, donor=donor, md5=meta["BINPKGMD5"], pack=obj["pack"],
                                 offset=obj["offset"], length=obj["stored_size"])
    return result


if __name__ == "__main__":
    print(json.dumps(generate(Path(sys.argv[1])), indent=2, sort_keys=True))
