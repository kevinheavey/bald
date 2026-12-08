#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Synthetic links that isolate one front-end or write cost at a time.

Each shape is C source generated to look like a large Rust link where it
matters to a linker: long v0-mangled names, one section per function,
archives of many members of which only some are needed, version scripts
listing thousands of exports. A shape amplifies one cost (archive member
scanning, version-script classification, resolution, section headers,
write) so that a change worth 1 ms on a real link shows clearly.

  bench-synth.py gen [--shapes a,b] [--scales 1,4,16] [--root DIR]
  bench-synth.py run [--shapes a,b] [--scales 1,4,16] [--pairs N] [--bald BIN]
                     [--wild BIN] [--wild-cpus LIST] [--b-bald BIN] [--root DIR]
                     [--phases]

`gen` compiles each shape at each scale into ROOT/SHAPE (scale 1) or
ROOT/SHAPE-xN (default root /root/scratch/synth; keep it out of Git). The
`stage-*` shapes each make one stage dominate; run them across scales to see
how a cost grows from cache-resident to Zed-sized, and judge a change by the
whole curve, not one point.

`run` links each shape with paired, order-alternated fresh-output runs,
timed to the original process's exit (forked teardown excluded), and prints
medians and each side's paired difference from the first. Against Wild it
runs Wild twice: as configured, and pinned to the same CPUs Bald uses on a
host with several last-level-cache domains (`--wild-cpus`, default the
largest domain; `none` skips it), which compares the linkers on equal
hardware. --b-bald compares two Bald builds instead. --phases adds Bald's
--stats and Wild's --time phase medians from separate runs: Wild's --time
reads the clock often, which is slow on some hosts, so use phases for where
the time goes and the plain runs for totals.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import random
import statistics
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_env  # noqa: E402
import bench_exec  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_ROOT = Path("/root/scratch/synth")
WILD = Path("/home/user/reference/wild/target/release/wild")
ALPHA = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"


def shape_dir(name: str, scale: int) -> str:
    return name if scale == 1 else f"{name}-x{scale}"


def largest_cache_cpus() -> str | None:
    """The CPU list of the largest last-level-cache domain when the host has
    several (as Bald restricts itself to one), else None."""
    domains: dict[str, int] = {}
    for cache in Path("/sys/devices/system/cpu").glob("cpu[0-9]*/cache/index3"):
        try:
            cpus = (cache / "shared_cpu_list").read_text().strip()
            size = (cache / "size").read_text().strip()
        except OSError:
            continue
        domains[cpus] = int(size.rstrip("KMG")) << {"K": 10, "M": 20, "G": 30}.get(size[-1:], 0)
    if len(domains) < 2:
        return None
    return max(domains, key=lambda cpus: (domains[cpus], cpus))


def cpu_count(cpus: str) -> int:
    total = 0
    for part in cpus.split(","):
        first, _, last = part.partition("-")
        total += int(last or first) - int(first) + 1
    return total


def mangled(rng: random.Random, crate: int, path: str, index: int, length: int) -> str:
    """A Rust v0-style symbol name of roughly `length` bytes."""
    disambiguator = "".join(rng.choice(ALPHA) for _ in range(11))
    segments = []
    while sum(len(s) for s in segments) < length - 40:
        word = "".join(rng.choice("abcdefghijklmnopqrstuvwxyz_") for _ in range(rng.randint(4, 14)))
        segments.append(f"{len(word)}{word}")
    name = f"{path}{index}"
    return f"_RNvNtCs{disambiguator}_{len('crate') + len(str(crate))}crate{crate}{''.join(segments)}{len(name)}{name}"


class Shape:
    """Knobs of one synthetic link; `scale` multiplies the object counts."""

    def __init__(self, name: str, *, archives: int, members: int, objects: int = 0,
                 globals_: int, locals_: int, calls: int, name_len: int, live: float,
                 shared: bool = False, exported: float = 0.0, debug: bool = False,
                 data: int = 0, local_data: bool = False, hot: int = 0, strip: bool = False,
                 dead_calls: bool = False, purpose: str = ""):
        self.name, self.archives, self.members, self.objects = name, archives, members, objects
        self.globals, self.locals, self.calls, self.name_len = globals_, locals_, calls, name_len
        self.live, self.shared, self.exported, self.debug = live, shared, exported, debug
        self.data, self.hot, self.strip, self.purpose = data, hot, strip, purpose
        self.local_data = local_data
        # Calls stay inside the unit and never reach its first function,
        # the only one referenced from outside: the rest is garbage.
        self.dead_calls = dead_calls


SHAPES = {
    shape.name: shape
    for shape in (
        # Expand/extract: thousands of archive members, half of them never
        # needed, each with long global and local names.
        Shape("archive-scan", archives=200, members=10, globals_=40, locals_=80, calls=6,
              name_len=120, live=0.5, purpose="member scan, lazy table, member parse"),
        # A dylib exporting a tenth of its globals by exact name, `local: *`
        # for the rest: every global is classified against the script.
        Shape("version-classify", archives=0, members=0, objects=400, globals_=300, locals_=10,
              calls=3, name_len=110, live=1.0, shared=True, exported=0.1,
              purpose="version-script parse and classification"),
        # Every object references the same few thousand hot names.
        Shape("resolve-heavy", archives=0, members=0, objects=600, globals_=60, locals_=10,
              calls=4, name_len=100, live=1.0, hot=3000,
              purpose="symbol resolution of widely shared references"),
        # Many small sections with long names, mostly data.
        Shape("sections", archives=100, members=10, globals_=20, locals_=20, calls=2,
              name_len=110, live=0.6, data=200, purpose="section headers and names"),
        # Front end alone: little to lay out or write (tiny bodies, no symbol
        # table), so the write phase, where Bald leads, cannot hide it.
        # Archive scanning and extraction: a twentieth of the members load.
        Shape("front-scan", archives=400, members=10, globals_=60, locals_=60, calls=2,
              name_len=120, live=0.05, strip=True, purpose="front end: member scan and extraction"),
        # Loading and resolving: nearly every member loads, as in Zed.
        Shape("front-load", archives=300, members=10, globals_=60, locals_=40, calls=2,
              name_len=120, live=0.95, strip=True, purpose="front end: member load, parse and resolution"),
        # Debug info: a write-heavy output.
        Shape("debug", archives=100, members=10, globals_=40, locals_=20, calls=6,
              name_len=110, live=0.7, debug=True, purpose="debug sections, relocations, write"),
        # One stage each. Small at scale 1 (caches hold everything); sweep
        # the scale to reach real-link sizes.
        # Per-input fixed costs: many inputs with nearly nothing in them.
        Shape("stage-startup", archives=0, members=0, objects=300, globals_=1, locals_=0, calls=0,
              name_len=24, live=1.0, strip=True, purpose="startup and per-input costs"),
        # Archive scanning: no member is needed.
        Shape("stage-scan", archives=50, members=20, globals_=60, locals_=20, calls=0,
              name_len=100, live=0.0, strip=True, purpose="archive member scan only"),
        # Member selection: every member loads through references from others.
        Shape("stage-select", archives=50, members=20, globals_=8, locals_=0, calls=2,
              name_len=60, live=1.0, strip=True, purpose="member selection and loading"),
        # The same names and references as stage-select in a quarter as many
        # members: against stage-select, it separates per-member costs from
        # per-name ones.
        Shape("stage-select-wide", archives=50, members=5, globals_=32, locals_=0, calls=2,
              name_len=60, live=1.0, strip=True, purpose="member selection, fewer and larger members"),
        # Collection: every member loads for its first function, but the
        # rest of its functions only call each other, so most sections and
        # their relocations are garbage: work done on them before GC is waste.
        Shape("stage-gc", archives=50, members=20, globals_=64, locals_=0, calls=2,
              name_len=60, live=1.0, strip=True, dead_calls=True,
              purpose="per-section work on sections GC removes"),
        # Section handling: few symbols, many small sections per object.
        Shape("stage-sections", archives=0, members=0, objects=100, globals_=2, locals_=0, calls=1,
              name_len=60, live=1.0, data=300, local_data=True, strip=True,
              purpose="section headers, names, classification"),
        # Symbol numbering and resolution: objects only, many distinct names,
        # each defined once and referenced a few times.
        Shape("stage-resolve", archives=0, members=0, objects=100, globals_=200, locals_=0, calls=2,
              name_len=60, live=1.0, strip=True, purpose="symbol numbering and resolution"),
    )
}


def member_source(shape: Shape, rng: random.Random, unit: int, names: list[list[str]],
                  live_units: list[int], hot: list[str]) -> str:
    """One translation unit: `globals` functions calling into other units."""
    out = ["typedef long L;"]
    own = names[unit]
    pool = live_units if unit in set(live_units) else range(len(names))
    pool = list(pool)
    callees: list[str] = []
    for index in range(len(own)):
        picked = []
        for _ in range(shape.calls):
            if shape.dead_calls:
                if index > 0 and len(own) > 1:
                    picked.append(rng.choice(own[1:]))
                continue
            target = rng.choice(pool)
            picked.append(rng.choice(names[target]))
        if hot:
            picked.extend(rng.sample(hot, min(len(hot), 8)))
        callees.append(picked)
    declared = sorted({callee for picked in callees for callee in picked} | set(own))
    out += [f"L {name}(L);" for name in declared]
    locals_ = [mangled(rng, unit, "local", index, shape.name_len) for index in range(shape.locals)]
    for index, name in enumerate(locals_):
        out.append(f"static __attribute__((noinline,used)) L {name}(L x) {{ return x * {index + 3} ^ {unit}; }}")
    for index in range(shape.data):
        data = mangled(rng, unit, "DATA", index, shape.name_len)
        linkage = "static " if shape.local_data else ""
        out.append(f"{linkage}__attribute__((used)) const L {data}[4] = {{{index}, {unit}, {index ^ unit}, 7}};")
    for index, name in enumerate(own):
        body = " + ".join(f"{callee}(x + {k})" for k, callee in enumerate(callees[index]))
        local = locals_[index % len(locals_)] if locals_ else None
        extra = f" + {local}(x)" if local else ""
        out.append(f"__attribute__((noinline)) L {name}(L x) {{ if (x != 12345) return x; return {body or '0'}{extra}; }}")
    return "\n".join(out) + "\n"


def compile_unit(args: tuple[Path, str, list[str]]) -> None:
    source, text, flags = args
    if source.with_suffix(".o").exists() and source.exists() and source.read_text() == text:
        return
    source.write_text(text)
    subprocess.run(["clang", "-c", "-O1", "-fPIC", "-ffunction-sections", "-fdata-sections",
                    "-fno-asynchronous-unwind-tables", *flags, str(source), "-o", str(source.with_suffix(".o"))],
                   check=True)


def generate(shape: Shape, scale: int, root: Path) -> Path:
    rng = random.Random(int(hashlib.sha256(shape.name.encode()).hexdigest()[:8], 16))
    directory = root / shape_dir(shape.name, scale)
    (directory / "src").mkdir(parents=True, exist_ok=True)
    in_archives = shape.archives * shape.members * scale
    units = in_archives + shape.objects * scale
    names = [[mangled(rng, unit, "f", index, shape.name_len) for index in range(shape.globals)]
             for unit in range(units)]
    hot = [name for unit in rng.sample(range(units), min(units, max(1, shape.hot // max(1, shape.globals))))
           for name in names[unit]][: shape.hot]
    live_units = sorted(rng.sample(range(units), max(1, int(units * shape.live)))) if shape.live else []
    flags = ["-g"] if shape.debug else []
    jobs = []
    for unit in range(units):
        jobs.append((directory / "src" / f"u{unit:05}.c",
                     member_source(shape, rng, unit, names, live_units, hot), flags))
    roots = [names[unit][0] for unit in live_units]
    entry = ["typedef long L;"] + [f"L {name}(L);" for name in roots]
    entry.append("void _start(void) { L s = 0;")
    entry += [f"  s += {name}(s & 1);" for name in roots]
    entry.append('  __asm__ volatile("mov $60, %%eax\\n xor %%edi, %%edi\\n syscall" :: "r"(s) : "rax", "rdi");')
    entry.append("}")
    jobs.append((directory / "src" / "entry.c", "\n".join(entry) + "\n", flags))
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(compile_unit, jobs))
    inputs = [str(directory / "src" / "entry.o")]
    per_archive = shape.members * scale
    for archive in range(shape.archives):
        path = directory / f"lib{archive:04}.a"
        members = [str(directory / "src" / f"u{unit:05}.o")
                   for unit in range(archive * per_archive, (archive + 1) * per_archive)]
        path.unlink(missing_ok=True)
        subprocess.run(["llvm-ar", "rcs", str(path), *members], check=True)
        inputs.append(str(path))
    inputs += [str(directory / "src" / f"u{unit:05}.o") for unit in range(in_archives, units)]
    # As rustc passes it; Wild collects sections by default, so say it to both.
    args = ["-m", "elf_x86_64", "--hash-style=gnu", "--build-id", "-z", "relro", "-z", "now", "--gc-sections"]
    if shape.strip:
        args.append("--strip-all")
    if shape.shared:
        exported = [name for unit in names for name in unit if rng.random() < shape.exported]
        script = directory / "exports.map"
        script.write_text("{\n  global:\n" + "".join(f"    {name};\n" for name in exported) + "\n  local:\n    *;\n};\n")
        args += ["-shared", f"--version-script={script}", "-soname", f"lib{shape.name}.so"]
    else:
        args += ["-static", "-e", "_start"]
    # Groups keep archives order-independent, as rustc's do not need to be.
    args += ["--start-group", *inputs[1:], "--end-group"] if shape.archives else inputs[1:]
    args.insert(0, inputs[0])
    (directory / "link.json").write_text(json.dumps({"args": args, "shared": shape.shared}, indent=1))
    size = sum(os.path.getsize(path) for path in inputs if os.path.exists(path))
    print(f"{shape.name}: {units} units, {size >> 20} MiB of inputs ({shape.purpose})")
    return directory


def link_command(binary: str, kind: str, args: list[str], out: Path, phases: bool) -> list[str]:
    command = [binary]
    if kind.startswith("wild@"):
        cpus = kind.removeprefix("wild@")
        command = ["taskset", "-c", cpus, binary, f"--threads={cpu_count(cpus)}"]
    if kind == "bald":
        command += ["--no-incremental"] + (["--stats"] if phases else [])
    elif phases:
        command += ["--time"]
    return command + args + ["-o", str(out)]


def phase_times(kind: str, stderr: str) -> dict[str, float]:
    kind = "bald" if kind == "bald" else "wild"
    import re
    times: dict[str, float] = {}
    if kind == "bald":
        for match in re.finditer(r"bald:\s+([\w-]+):\s+([\d.]+) ms", stderr):
            times[match[1]] = float(match[2])
    else:
        # Wild's --time prints a tree; top-level phases start in column 0.
        for match in re.finditer(r"^[\u251c\u250c\u2514]\S*\s+(\d+\.\d+)\s+(.*)$", stderr, re.M):
            times[match[2].strip()] = float(match[1])
    return times


def phase_groups(kind: str, times: dict[str, float]) -> dict[str, float]:
    kind = "bald" if kind == "bald" else "wild"
    """Front end (inputs to resolved sections), layout and write, as close as
    the two linkers' phases allow: Wild's garbage collection runs inside its
    layout, Bald's in its front end."""
    groups = {"front": 0.0, "layout": 0.0, "write": 0.0}
    group = "front"
    for stage, ms in times.items():
        if kind == "bald":
            group = "layout" if stage == "layout" else "write" if stage in ("write", "compress-debug") else "front"
        elif stage == "Layout":
            group = "layout"
        elif stage.startswith("Write output"):
            group = "write"
        elif group == "layout":
            group = "write"
        groups[group] += ms
    return groups


def compare(shape: str, root: Path, pairs: int, sides: list[tuple[str, str, str]], phases: bool) -> None:
    if not (root / shape / "link.json").exists():
        raise SystemExit(f"{root / shape} is not generated; run `gen` with the same --shapes and --scales")
    link = json.loads((root / shape / "link.json").read_text())
    out_dir = ROOT / "target" / "synth-out"
    out_dir.mkdir(parents=True, exist_ok=True)
    environment = bench_env.cold_link_environment()
    samples: dict[str, list[float]] = {label: [] for label, _, _ in sides}
    stages: dict[str, dict[str, list[float]]] = {label: {} for label, _, _ in sides}

    def once(label: str, binary: str, kind: str, record: bool) -> None:
        out = out_dir / f"{shape}-{label}.out"
        bench_exec.remove_output(out)
        ms, code, drained, err = bench_exec.run(link_command(binary, kind, link["args"], out, False),
                                                cwd=root / shape, environment=environment, timeout=600)
        if code != 0 or not drained:
            raise SystemExit(f"{label} failed on {shape} ({code}): {err[-800:]}")
        if not link["shared"] and record and subprocess.run([str(out)]).returncode != 0:
            raise SystemExit(f"{label}'s {shape} output did not exit 0")
        if record:
            samples[label].append(ms)
        if phases and record:
            bench_exec.remove_output(out)
            run = subprocess.run(link_command(binary, kind, link["args"], out, True), cwd=root / shape,
                                 env=environment, capture_output=True, text=True)
            times = phase_times(kind, run.stdout + run.stderr)
            for stage, value in (times | phase_groups(kind, times)).items():
                stages[label].setdefault(stage, []).append(value)
        bench_exec.remove_output(out)

    for label, binary, kind in sides:
        once(label, binary, kind, False)
    for pair in range(pairs):
        order = sides if pair % 2 == 0 else list(reversed(sides))
        for label, binary, kind in order:
            once(label, binary, kind, True)
    a = sides[0][0]
    median_a = statistics.median(samples[a])
    parts = [f"{a} {median_a:.2f} ms"]
    for b, _, _ in sides[1:]:
        deltas = [y - x for x, y in zip(samples[a], samples[b])]
        rng = random.Random(1)
        boots = sorted(statistics.mean(rng.choices(deltas, k=len(deltas))) for _ in range(2000))
        median_b = statistics.median(samples[b])
        parts.append(f"{b} {median_b:.2f} ms ({b}/{a} {median_b / median_a:.3f}, "
                     f"{statistics.mean(deltas):+.2f} ms, 95% CI {boots[50]:+.2f}..{boots[1949]:+.2f})")
    print(f"{shape}: " + "; ".join(parts))
    if phases:
        for label, _, _ in sides:
            grouped = "  ".join(f"{group} {statistics.median(stages[label][group]):.1f}"
                                for group in ("front", "layout", "write"))
            text = "  ".join(f"{stage} {statistics.median(values):.1f}" for stage, values in stages[label].items()
                             if stage not in ("front", "layout", "write") and statistics.median(values) >= 0.3)
            print(f"  {label}: [{grouped}]  {text}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("gen", "run"))
    parser.add_argument("--shapes", default=",".join(SHAPES))
    parser.add_argument("--scales", default="1", help="comma-separated object-count multipliers")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    parser.add_argument("--pairs", type=int, default=15)
    parser.add_argument("--bald", default=str(ROOT / "target" / "release" / "bald"))
    parser.add_argument("--b-bald", help="compare against this Bald build instead of Wild")
    parser.add_argument("--wild", default=str(WILD))
    parser.add_argument("--wild-cpus", default="auto",
                        help="also run Wild pinned to these CPUs (auto: the largest cache domain; none: skip)")
    parser.add_argument("--phases", action="store_true")
    options = parser.parse_args()
    shapes = [name for name in options.shapes.split(",") if name]
    for name in shapes:
        if name not in SHAPES:
            raise SystemExit(f"unknown shape {name}; shapes: {', '.join(SHAPES)}")
    scales = [int(scale) for scale in options.scales.split(",") if scale]
    if options.command == "gen":
        for scale in scales:
            for name in shapes:
                generate(SHAPES[name], scale, options.root)
        return
    if options.b_bald:
        sides = [("A", options.bald, "bald"), ("B", options.b_bald, "bald")]
    else:
        sides = [("bald", options.bald, "bald"), ("wild", options.wild, "wild")]
        cpus = largest_cache_cpus() if options.wild_cpus == "auto" else options.wild_cpus
        if cpus and cpus != "none":
            sides.append(("wild-pinned", options.wild, f"wild@{cpus}"))
    for scale in scales:
        for name in shapes:
            compare(shape_dir(name, scale), options.root, options.pairs, sides, options.phases)


if __name__ == "__main__":
    main()
