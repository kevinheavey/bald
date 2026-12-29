"""Exercise generated environments against staged sources, without host builds."""

import argparse
import io
import json
from pathlib import Path
import runpy
import subprocess
import tarfile
import tempfile

import retry

IMAGE = "buildpack-deps@sha256:7b33840603e93b1a5ce7bcca1ea536e8bfcc2c2916f176a361641678fb125e4a"
VALIDATOR = "fc1fe145623a541959a03985d09a82a5ef41fb960f98388083360ad4304fb4eb"


def probe(root, conf, dwarf):
    command = [
        "docker", "run", "--rm", "-i", "--pull=never", "--network=none",
        "--cap-drop=ALL", "--security-opt=no-new-privileges", "--user=65534:65534",
        "--read-only", "--tmpfs=/tmp:exec,size=512m", "--pids-limit=256",
        "--memory=2g", "-e", "MAKEOPTS=-j4", IMAGE, "bash", "-c",
        Path(__file__).with_name("probe.sh").read_text(),
    ]
    payload = io.BytesIO()
    with tarfile.open(fileobj=payload, mode="w") as tar:
        for name in ("tree", "build/distfiles"):
            tar.add(root / name, arcname=name)
        tar.add(conf, arcname="env.conf")
    result = subprocess.run(command, input=payload.getvalue(), stdout=subprocess.PIPE, check=True)
    with tarfile.open(fileobj=io.BytesIO(result.stdout), mode="r:") as objects:
        names = set()
        for item in objects:
            if not item.isfile() or item.name in names:
                raise ValueError(item.name)
            names.add(item.name)
            size, _ = dwarf(objects.extractfile(item).read())
            if size <= 0:
                raise ValueError(item.name)
        return len(names)


def test(args, temp):
    out = temp / "plan"
    retry.generate(args.stage, args.packages, out)
    records = json.loads((out / "evidence.json").read_text())
    lines = (out / "package.env/zz-nodwarf").read_text().splitlines()
    counts = [6, 16, 256, 5, 2]
    if args.validator:
        retry.verify(args.validator, VALIDATOR)
        dwarf = runpy.run_path(str(args.validator))["dwarf"]
    for record, line, count, cpv in zip(records, lines, counts, retry.RECIPES, strict=True):
        atom, name = line.split()
        conf = out / "env" / name
        if atom != "=" + cpv or record["package"]["cpv"] != cpv:
            raise ValueError(line)
        flags = retry.BASE if count in (16, 256) else retry.BASE + " -g3"
        for key in ("CFLAGS", "CXXFLAGS"):
            if f'{key}="{flags}"' not in conf.read_text().splitlines():
                raise ValueError(conf)
        if args.validator:
            actual = probe(args.stage / cpv, conf, dwarf)
            if actual != count:
                raise ValueError(f"{cpv}: expected {count} objects, saw {actual}")
            print(cpv, actual, "objects passed", flush=True)
    for path, digest in [(out / "evidence.json", retry.PACKAGES), (args.packages, "0" * 64)]:
        try:
            retry.verify(path, digest)
        except ValueError:
            continue
        raise AssertionError("accepted wrong digest")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("packages", type=Path)
    parser.add_argument("--validator", type=Path, help="also run the offline Docker builds")
    with tempfile.TemporaryDirectory() as work:
        test(parser.parse_args(), Path(work))
