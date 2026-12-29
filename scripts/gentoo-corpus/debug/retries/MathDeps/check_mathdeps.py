"""Check the primary raw captures without extracting or executing package files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

TARGETS = {
    "sci-libs/btf-1.2.6": ["libbtf.so.0.0.0"],
    "sci-libs/ldl-2.2.6-r1": ["libldl.so.0.0.0"],
    "sci-libs/cgcode-1.0-r2": ["libcgcode.so.1.0", "goos", "good"],
    "sci-mathematics/calc-2.13.0.1": ["calc", "libcalc.so.2.13.0.1", "libcustcalc.so.2.13.0.1"],
}


def check(root, cpv):
    log = (root / cpv / "build.log").read_text(errors="replace")
    seen = set()
    with tarfile.open(root / cpv / "raw.tar") as archive:
        for member in archive:
            if not member.name.startswith("records/links/") or not member.name.endswith(".json"):
                continue
            record = json.load(archive.extractfile(member))
            name = Path(record.get("output") or "").name
            if record["exit"] or name not in TARGETS[cpv]:
                continue
            digest = record["output_sha256"]
            if record["flavor"] != "bfd" or not any(
                line.startswith(digest + "  ") and Path(line[66:]).name == name
                for line in log.splitlines()
            ):
                raise ValueError(f"{cpv}: wrong linker or output digest for {name}")
            direct = 0
            for item in record["inputs"]:
                sha = item["sha256"]
                blob = archive.extractfile(f"store/{sha[:2]}/{sha}.zst").read()
                raw = subprocess.check_output(["zstd", "-dc"], input=blob)
                if hashlib.sha256(raw).hexdigest() != sha:
                    raise ValueError(f"{cpv}: corrupt input {sha}")
                path = Path(item["path"])
                if path.suffix == ".o" and not path.is_relative_to("/usr"):
                    if b".debug_info\0" not in raw:
                        raise ValueError(f"{cpv}: no debug info marker in {path}")
                    direct += 1
            if not direct:
                raise ValueError(f"{cpv}: no direct package objects for {name}")
            seen.add(name)
            print(cpv, name, digest, direct)
    if missing := set(TARGETS[cpv]) - seen:
        raise ValueError(f"{cpv}: missing {sorted(missing)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("cpv", nargs="?", choices=TARGETS)
    args = parser.parse_args()
    for package in [args.cpv] if args.cpv else TARGETS:
        check(args.results, package)
