"""Check generated calls on real inputs and time the uninstrumented linkers."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import exports
import link_workload as linker
import owners
from measure import digest, monitor, observed
from processes import subreaper

LOADER = Path(__file__).parent.resolve() / "exports/loader.c"


class Coverage:
    def __init__(self, expected):
        self.expected = set(expected)
        self.seen = set()

    def __call__(self, path, _count=None, _width=None, _words=None):
        if not path.exists():
            return []
        lines = path.read_text().splitlines()
        hits = exports.events(lines, self.expected, single_process=True)
        self.seen.update(hits)
        return sorted(hits)

    def complete(self):
        if self.expected - self.seen:
            raise ValueError(("untested public operations", sorted(self.expected - self.seen)))


def symbols(work, count):
    # Keep the hash input on both sides of Bald's 4096-symbol cache threshold.
    body = """
.section .bss,"aw",@nobits
initialized: .zero 4
.section .rodata,"a",@progbits
seed: .long 238
.section .piece,"a",@progbits
extra: .long 1
.section .init_array,"aw",@init_array
.balign 8
.quad init
.section .note.GNU-stack,"",@progbits
.text
init:
    mov seed(%rip),%eax
    add extra(%rip),%eax
    mov %eax,initialized(%rip)
    ret
"""
    bodies = [body]
    for i in range(count):
        name = f"entry_{i:06d}"
        bodies.append(f"""
.globl {name}
.type {name},@function
{name}:
    mov initialized(%rip),%eax
    add ${i},%eax
    ret
.size {name},.-{name}
""")
    subprocess.run(["as", "--64", "-g", "--debug-prefix-map", f"{work}=.", "-o", "entries.o", "-"], cwd=work,
                   input="".join(bodies), text=True, check=True)
    (work / "versions").write_text("EXPORTS_1 { global: entry_*; local: *; };\n")
    (work / "insert").write_text("SECTIONS { .audit : { KEEP(*(.piece)) } } INSERT AFTER .rodata;\n")


def dso_command(root, image, workers, flavor, style, script):
    return [root / image / "bald", "-flavor", flavor, "--no-fork", "--no-quick-exit",
            "--no-incremental", f"--threads={workers}", "-shared", "--no-undefined", "--build-id=sha1",
            "--hash-style=" + style, "--version-script=versions", "-soname", "libentries.so",
            *(["-T", "insert"] if script else []), "entries.o", "-o", "app"]


def dso_verify(folder, count):
    out, _ = observed([folder / "loader", str(count)], cwd=folder, env=linker.environment(folder))
    if out.returncode or out.stdout or out.stderr:
        raise ValueError(("wrong dynamic symbol lookup or initialization", out))
    return digest(folder / "app")


def library(work, root, count, flavor, style, script, coverage, tool=None):
    def command(folder, image, workers):
        return dso_command(folder, image, workers, flavor, style, script)

    def verify(folder):
        return dso_verify(folder, count)

    outputs = {}
    for name in linker.ALL:
        linker.clean(work)
        env = linker.environment(work)
        if name == "trace":
            env["BALD_AUDIT_EVENTS"] = str(work / "events")
        result, _ = observed(command(root, name, 2), cwd=work, env=env)
        if result.returncode or result.stdout or result.stderr:
            raise ValueError(("failed DSO link", result))
        outputs[name] = verify(work)
    if len(set(outputs.values())) != 1:
        raise ValueError(("different DSO output bytes", outputs))
    dynamic = subprocess.check_output(["readelf", "-Wd", "app"], text=True, cwd=work)
    sections = subprocess.check_output(["readelf", "-SW", "app"], text=True, cwd=work)
    if (("(HASH)" in dynamic) != (style != "gnu") or ("(GNU_HASH)" in dynamic) != (style != "sysv")
            or "(INIT_ARRAY)" not in dynamic or (" .audit " in sections) != script):
        raise ValueError(("wrong DSO tables or section script", dynamic))
    expected = outputs["native"]
    result = dict(sha256=expected, trace=coverage(work / "events"), symbols=count,
                  object_sha256=digest(work / "entries.o"))
    if tool is not None:
        for workers in (1, 2, 4):
            result[str(workers)] = linker.measure(tool, work, root, expected, workers, make=command, finish=verify)
        result["mappings"] = linker.maps(work, root, expected, make=command, finish=verify)
    return result


DSOS = [(256, "ld.bfd", "both", False), (256, "ld.bfd", "both", True), (256, "ld.lld", "both", False),
        (8192, "ld.lld", "gnu", False), (8192, "ld.bfd", "sysv", False)]


def dso_name(n, flavor, style, script):
    return f"{n}-{flavor}-{style}" + ("-insert" if script else "")


def loader(work):
    subprocess.run(["cc", "-O2", "-Wall", "-Werror", LOADER, "-ldl", "-o", "loader"], cwd=work, check=True)


def shared(work, root, coverage, tool=None):
    loader(work)
    result = {}
    size = None
    for case in DSOS:
        if size != case[0]:
            size = case[0]
            symbols(work, size)
        key = dso_name(*case)
        result[key] = library(work, root, *case, coverage, tool)
        print(key, result[key]["trace"], result[key]["sha256"], flush=True)
    return result


def run(root, output):
    selected = owners.verify(root)
    operations = exports.operations(selected)
    coverage = Coverage(operations.values())
    output.mkdir(mode=0o700)

    def write(name, value):
        (output / (name + ".json")).write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")

    write("inputs", dict(selected, operations=operations))
    with tempfile.TemporaryDirectory(dir=root) as tmp, subreaper():
        write("exports", shared(Path(tmp), root, coverage, monitor(Path(tmp))))
    for label, members, rows, gap in linker.CASES:
        with tempfile.TemporaryDirectory(dir=root) as tmp, subreaper():
            work = Path(tmp) / label
            tool = monitor(Path(tmp))
            n = linker.compile_fixture(work, members, rows, gap)
            case = linker.compare(work, root, n, event_check=coverage)
            result = dict(output=case, sites=n, members=members, gap=gap)
            if label == "small":
                result["other"] = linker.variants(work, root, n, coverage)
                result["errors"] = linker.failures(work, root, coverage)
                coverage.complete()
                print("Compared both libraries on live inputs", sorted(coverage.seen), flush=True)
            for workers in (1, 2, 4):
                obs = linker.measure(tool, work, root, case["sha256"], workers)
                print(label, workers, "ratios", obs["paired_vs_native"], flush=True)
                result[str(workers)] = obs
            result["mappings"] = linker.maps(work, root, case["sha256"])
            write(label, result)
    if owners.verify(root) != selected:
        raise ValueError("release consumers changed during comparison")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    run(options.images.resolve(strict=True), options.output.resolve())
