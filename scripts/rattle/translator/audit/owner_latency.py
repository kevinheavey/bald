"""Pair startup with small and large links using the same options and images."""
import argparse
import json
from pathlib import Path
import tempfile

import exports
import link_workload as link
import owners
import owner_workload as dso
from link_latency import interleaved
from measure import digest, monitor, observed, sample
from processes import subreaper


SIZES = {"small": 256, "large": 8192}
MODES = ("version", *SIZES)
FLAVORS = ("ld.bfd", "ld.lld")


def version(root, work, flavor, coverage):
    banners = {}
    for image in link.ALL:
        link.clean(work)
        env = link.environment(work)
        if image == "trace":
            env["BALD_AUDIT_EVENTS"] = str(work / "events")
        out, _ = observed([root / image / "bald", "-flavor", flavor, "--version"], cwd=work, env=env)
        if out.returncode or not out.stdout or out.stderr or (work / "app").exists() or coverage(work / "events"):
            raise ValueError(("invalid no-call control", flavor, image, out))
        banners[image] = out.stdout
    if len(set(banners.values())) != 1:
        raise ValueError(("different banners", banners))
    return banners["native"]


def measure(root, scratch, tool, workers, flavor, outputs, banner):
    def observe(mode, image):
        work = scratch / mode
        link.clean(work)
        if mode == "version":
            command = [root / image / "bald", "-flavor", flavor, "--version"]
        else:
            command = dso.dso_command(root, image, workers, flavor, "both", False)
        out, stats = sample(tool, command, cwd=work, env=link.environment(work))
        if out.returncode or out.stderr or out.stdout != (banner if mode == "version" else b""):
            raise ValueError((image, mode, out))
        if mode == "version":
            if (work / "app").exists():
                raise ValueError("startup control linked an output")
        elif dso.dso_verify(work, SIZES[mode]) != outputs[mode]["sha256"]:
            raise ValueError(("DSO changed", flavor, image, mode))
        return stats

    return interleaved(workers, MODES, observe)


def run(root, output):
    selected = owners.verify(root)
    operations = exports.operations(selected)
    coverage = dso.Coverage(operations.values())
    output.mkdir(mode=0o700)

    def write(name, data):
        (output / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")

    write("inputs", dict(selected, operations=operations))
    with tempfile.TemporaryDirectory(dir=root) as tmp, subreaper():
        scratch = Path(tmp)
        tool = monitor(scratch)
        for mode in MODES:
            work = scratch / mode
            work.mkdir()
            if mode != "version":
                dso.loader(work)
                dso.symbols(work, SIZES[mode])
        for flavor in FLAVORS:
            banner = version(root, scratch / "version", flavor, coverage)
            outputs = {mode: dso.library(scratch / mode, root, count, flavor, "both", False, coverage)
                       for mode, count in SIZES.items()}
            for mode, case in outputs.items():
                if not {"elf_hash", "array_type", "default_order"} <= set(case["trace"]):
                    raise ValueError(("missing live calls", flavor, mode, case))
            for workers in (1, 4):
                data = measure(root, scratch, tool, workers, flavor, outputs, banner)
                for mode, case in outputs.items():
                    if digest(scratch / mode / "entries.o") != case["object_sha256"]:
                        raise ValueError("changed benchmark input")
                write(f"{flavor}-{workers}", dict(data, outputs=outputs, banner=banner.decode()))
                print(flavor, workers, len(data["samples"]), "paired observations", flush=True)
    if selected != owners.verify(root):
        raise ValueError("input changed during measurement")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run(args.images.resolve(strict=True), args.output.resolve())
