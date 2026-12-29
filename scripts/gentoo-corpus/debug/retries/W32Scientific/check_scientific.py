"""Match native output digests and source evidence without extracting raw.tar."""
import argparse
import json
from pathlib import Path
import tarfile

from retry import LOCK

OUTPUTS = {
    "app-misc/gcal-4.1-r3": ["src/gcal", "src/tcal", "src/gcal2txt", "src/txt2gcal"],
    "dev-scheme/skribilo-0.10.0-r101": [],
    "sci-electronics/ghdl-6.0.0": ["ghdl_mcode"],
    "sci-libs/punc-1.5-r1": ["src/aaa_lib/.libs/libpunc.so", "src/aaa_lib/.libs/libvf2c.so"],
    "sci-physics/reduze-2.4-r1": ["build/reduze/reduze"],
}


def check(root, cpv):
    path = root / cpv
    lines = (path / "build.log").read_text(errors="replace").splitlines()
    spec = LOCK[cpv]
    if lines[:2] != ["A=" + spec["A"], spec["sha256"] + "  build/distfiles/" + spec["A"]]:
        raise ValueError(f"{cpv}: incorrect archive")
    if not OUTPUTS[cpv]:
        if "Guile bytecode only, no native candidate" not in lines:
            raise ValueError("incomplete Guile build")
        print(cpv, "bytecode only")
        return
    records = {}
    with tarfile.open(path / "raw.tar") as tar:
        for member in tar:
            if member.isfile() and member.name.startswith("records/links/") and member.name.endswith(".json"):
                record = json.load(tar.extractfile(member))
                if record["exit"] == 0 and record["flavor"] == "bfd":
                    records[record["output_sha256"]] = record
    for target in OUTPUTS[cpv]:
        digest, = [line[:64] for line in lines if line[64:] == "  " + target]
        record = records[digest]
        name = Path(record["output"]).name
        expected = Path(target).name
        if name != expected and not (expected.endswith(".so") and name.startswith(expected + ".")):
            raise ValueError(name)
        print(cpv, name, digest, len(record["inputs"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("cpv", nargs="?", choices=OUTPUTS)
    args = parser.parse_args()
    for cpv in [args.cpv] if args.cpv else OUTPUTS:
        check(args.root, cpv)
