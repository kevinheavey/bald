"""Link real archives and PIEs, check all relocated pointers and compare each output."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import tempfile

from link_build import IMAGES, file_hash, verify
from measure import monitor, observed, sample
from processes import subreaper

INTERPRETER = "/lib64/ld-linux-x86-64.so.2"
DYNAMIC = ("native", "rust", "rattle")
TIMED = (*DYNAMIC, "joined")
ALL = (*TIMED, "trace")
ASM = """
.text
.globl _start
_start:
    xor %ebp,%ebp
    and $-16,%rsp
    call verify
    mov %eax,%edi
    mov $60,%eax
    syscall
    ud2
.section .note.GNU-stack,"",@progbits
"""


def compile_fixture(folder, members, rows, gap):
    folder.mkdir()
    objects = []
    headers = []
    check = []
    for i in range(members):
        # The link must extract every referenced member from the archives.
        # Alternate the input ordering between them. Leave one unused.
        member = f"part{i:04d}.o"
        program = f"""
.section .rodata,"a",@progbits
.globl symbol{i}
.hidden symbol{i}
.p2align 3
symbol{i}: .quad {i + 101}
.section .data.rel.ro,"aw",@progbits
.globl refs{i}
.hidden refs{i}
.p2align 3
refs{i}:
.rept {rows}
    .quad symbol{i}
    {".zero " + str(gap * 8) if gap else ""}
.endr
.section .note.GNU-stack,"",@progbits
"""
        subprocess.run(["as", "--64", "-o", member, "-"], cwd=folder, input=program,
                       text=True, check=True)
        objects.append(member)
        headers.append(f"extern const unsigned long symbol{i}; extern const unsigned long *refs{i}[];")
        check.append(f"if (!valid(refs{i}, &symbol{i}, {i + 101})) return 1;")
    source = "\n".join(headers) + f"""
__attribute__((noinline))
static int valid(const unsigned long *const *rows, const unsigned long *value, unsigned long expected) {{
    for (int j = 0; j < {rows}; ++j) {{
        const unsigned long *p = rows[j * {gap + 1}];
        if (p != value || *p != expected) return 0;
    }}
    return 1;
}}
int verify(void) {{
    {chr(10).join(check)}
    return 42;
}}
"""
    (folder / "verify.c").write_text(source)
    subprocess.run(["as", "--64", "-o", "start.o", "-"], input=ASM, cwd=folder, text=True, check=True)
    # Extracting an unused archive member would introduce an undefined name.
    subprocess.run(["as", "--64", "-o", "unused.o", "-"], cwd=folder, text=True, check=True,
                   input='.globl unused\nunused: .quad absent\n.section .note.GNU-stack,"",@progbits\n')
    for i in range(2):
        group = objects[i::2]
        subprocess.run(["ar", "rcsD", f"lib{i}.a", *(group if i else reversed(group)), "unused.o"],
                       cwd=folder, check=True)
    subprocess.run(["cc", "-O2", "-fPIE", "-fno-stack-protector", "-g",
                    f"-ffile-prefix-map={folder}=.", "-c", "verify.c", "-o", "verify.o"],
                   cwd=folder, check=True)
    return members * rows


def command(folder, image, workers, *, main="verify.o", options=(), inputs=None):
    objects = inputs if inputs is not None else ["start.o", main, "lib0.a", "lib1.a"]
    return [folder / image / "bald", "-flavor", "ld.lld", "--no-fork", "--no-quick-exit",
            "--no-incremental", f"--threads={workers}", "--build-id=sha1", "-pie",
            "--dynamic-linker", INTERPRETER, "-z", "pack-relative-relocs", "--no-undefined",
            *options, *objects, "-o", "app"]


def environment(work):
    env = dict(os.environ, BALD_CACHE="0", BALD_INCREMENTAL="0", TMPDIR=str(work), LC_ALL="C")
    env.pop("LD_PRELOAD", None)
    env.pop("LD_LIBRARY_PATH", None)
    env.pop("BALD_AUDIT_EMBEDDED", None)
    env.pop("BALD_AUDIT_EVENTS", None)
    return env


def execute(work):
    app = work / "app"
    out = subprocess.run([app], cwd=work, timeout=15, capture_output=True)
    if (out.returncode, out.stdout, out.stderr) != (42, b"", b""):
        raise RuntimeError("bad relocation result", out)
    return file_hash(app)


def events(path, count, *, width=8, embedded=0):
    """Check retries, final reads, and either scoped or CLI exit ownership."""
    # Generation::finish drops every provisional table before the next pass.
    # bald-elf-finish retains the settled Layout inside ProcessLifetime on
    # one-shot CLI links, independently of --no-quick-exit. Embedded links
    # have scoped storage and must free the last generation too.
    seen = Counter()
    process = live = None
    reads = settled = 0
    words = None
    for line in path.read_text().splitlines():
        kind, pid, address, size, inputs, step = line.split()
        process = process or pid
        key = (address, int(size))
        if process != pid or not int(address, 16) or int(address, 16) % 8:
            raise ValueError(("unexpected process or storage", line))
        if kind == "encode":
            if live or int(inputs) != count or int(step) != width or int(size) <= 0:
                raise ValueError(("unexpected input or live previous table", line, count))
            live = key
            reads = 0
        elif kind in ("view", "release"):
            if live != key or inputs != "0" or step != "0":
                raise ValueError(("invalid use, release or stale pointer", line))
            if kind == "view":
                reads += 1
                if reads == 2:
                    # First the layout size check, then the output writer.
                    settled += 1
                    words = live[1]
            else:
                if reads not in (1, 2):
                    raise ValueError(("unexpected view count", reads))
                live = None
        else:
            raise ValueError("unknown observation")
        seen[kind] += 1
    if (not seen["encode"] or settled != (embedded or 1) or reads != 2
            or bool(live) != (embedded == 0)):
        raise ValueError(("unexpected final ownership", seen, settled, live, reads))
    return dict(seen, words=words, retained_at_exit=int(live is not None), settled=settled)


def inspect(work, width=8, packed=True):
    dynamic = subprocess.check_output(["readelf", "-Wd", "app"], cwd=work, text=True)
    sizes = re.findall(r"\(RELRSZ\)\s+(\d+) \(bytes\)", dynamic)
    if not packed:
        if sizes or "(RELASZ)" not in dynamic:
            raise ValueError("expected uncompressed relocations only")
        return 0
    entries = re.findall(r"\(RELRENT\)\s+(\d+) \(bytes\)", dynamic)
    if len(sizes) != 1 or entries != [str(width)] or "(RELR)" not in dynamic:
        raise ValueError("bad RELR dynamic tags")
    if not int(sizes[0]) or int(sizes[0]) % width:
        raise ValueError("invalid packed relocation size")
    return int(sizes[0]) // width


def clean(work):
    for f in ["app", "events"]:
        (work / f).unlink(missing_ok=True)


def relocations(path, count, width, words):
    if not words:
        if path.exists():
            raise ValueError("negative control used the encoder")
        return {}
    calls = events(path, count, width=width)
    if calls["words"] != words:
        raise ValueError("actual dynamic table size differs")
    return calls


def compare(work, root, count, *, width=8, finish=execute, packed=True, make=None,
            event_check=relocations, **kwargs):
    outputs = {}
    for name in ALL:
        clean(work)
        cmd = make(name) if make else command(root, name, 2, **kwargs)
        env = environment(work)
        if name == "trace":
            env["BALD_AUDIT_EVENTS"] = str(work / "events")
        out, _ = observed(cmd, cwd=work, env=env)
        if out.returncode or out.stderr or out.stdout:
            raise ValueError(("failed link", out))
        outputs[name] = finish(work)
    if len(set(outputs.values())) != 1:
        raise ValueError(("different output bytes", outputs))
    words = inspect(work, width, packed)
    calls = event_check(work / "events", count, width, words)
    return {"sha256": outputs["native"], "bytes": (work / "app").stat().st_size, "trace": calls}


def check_i386(work, root, event_check=relocations):
    # Exercise the 4-byte target on the same x86-64 host. A section whose
    # only alignment is 1 is ineligible for packing. Request 8 explicitly.
    asm = """.section .data,"aw",@progbits
.p2align 3
local: .long 45
.globl refs
refs: .rept 100
.long local
.endr
.section .note.GNU-stack,"",@progbits
"""
    subprocess.run(["as", "--32", "-o", "i386.o", "-"], input=asm, cwd=work, text=True, check=True)

    def make(name):
        return [root / name / "bald", "-flavor", "ld.lld", "--no-fork", "--no-quick-exit",
                "--no-incremental", "-m", "elf_i386", "-shared", "-z", "pack-relative-relocs",
                "i386.o", "-o", "app"]

    def finish(path):
        rows = subprocess.check_output(["readelf", "-Wr", "app"], cwd=path, text=True)
        # binutils may show just offsets, or an index, raw entry and symbol.
        line = r"^(?:[0-9a-f]+:[ \t]+[0-9a-f]{8}[ \t]+|[ \t]*)([0-9a-f]{8})(?:[ \t]+refs\b.*)?[ \t]*$"
        addresses = [int(x, 16) for x in re.findall(line, rows, re.M)]
        symbols = subprocess.check_output(["readelf", "-Ws", "app"], cwd=path, text=True)
        start = int(re.search(r"\d+:\s+([0-9a-f]+)\s+.*\brefs$", symbols, re.M)[1], 16)
        if addresses != list(range(start, start + 4 * 100, 4)):
            raise ValueError(("wrong i386 relocation sites", addresses[:4], rows[:192]))
        return file_hash(path / "app")

    return compare(work, root, 100, width=4, finish=finish, make=make, event_check=event_check)


def variants(work, root, count, event_check=relocations):
    report = {}
    for option in ("zlib", "zstd"):
        report[option] = compare(work, root, count, options=["--compress-debug-sections=" + option],
                                 event_check=event_check)
        sections = subprocess.check_output(["readelf", "-SW", "app"], cwd=work, text=True)
        info, = [x for x in sections.splitlines() if " .debug_info " in x]
        if "C" not in info.split():
            raise ValueError("uncompressed debug information")
        # ELF64_Chdr starts with the algorithm identifier.
        offset = int(info.split(".debug_info")[1].split()[2], 16)
        with (work / "app").open("rb") as app:
            app.seek(offset)
            if int.from_bytes(app.read(4), "little") != {"zlib": 1, "zstd": 2}[option]:
                raise ValueError("different compression algorithm")
    for mode in ("thin", "full"):
        subprocess.run(["clang", "-flto=" + mode, "-O2", "-fPIE", "-fno-stack-protector", "-g",
                        f"-ffile-prefix-map={work}=.", "-c", "verify.c", "-o", "bitcode.o"],
                       cwd=work, check=True)
        if (work / "bitcode.o").read_bytes()[:4] != b"BC\xc0\xde":
            raise ValueError("expected LLVM bitcode")
        report[mode] = compare(work, root, count, main="bitcode.o", event_check=event_check)
    report["rela"] = compare(work, root, count, options=["-z", "nopack-relative-relocs"], packed=False,
                             event_check=event_check)
    report["i386"] = check_i386(work, root, event_check)
    return report


def failures(work, root, event_check=relocations):
    tests = [
        (b"duplicate symbol", dict(inputs=["start.o", "start.o", "verify.o", "lib0.a", "lib1.a"])),
        (b"undefined symbol", dict(inputs=["start.o", "verify.o", "lib0.a"])),
        (b"cannot open missing.o", dict(inputs=["start.o", "missing.o"])),
        (b"unknown argument", dict(options=["--definitely-unknown"])),
        (b"bad.o", dict(inputs=["start.o", "bad.o"])),
    ]
    (work / "bad.o").write_bytes(b"\x7fELF\x02\x01\x01")
    report = {}
    for match, kwargs in tests:
        errors = {}
        for name in ALL:
            clean(work)
            env = environment(work)
            env["BALD_AUDIT_EVENTS"] = str(work / "events")
            out, _ = observed(command(root, name, 1, **kwargs), cwd=work, env=env)
            if (out.returncode != 1 or out.stdout or match not in out.stderr or (work / "app").exists()
                    or name != "trace" and (work / "events").exists()):
                raise ValueError(("wrong failed link", out))
            if name == "trace":
                event_check(work / "events", 0, 0, 0)
            errors[name] = out.stderr
        if len(set(errors.values())) != 1:
            raise ValueError(("different errors", match, errors))
        report[match.decode()] = errors["native"].decode()
    return report


def map_records(directory):
    calls, errors, mapped, advice = Counter(), Counter(), Counter(), Counter()
    incomplete = False
    for path in Path(directory).glob("map.*"):
        lines = path.read_text().splitlines()
        for position, line in enumerate(lines):
            if line.startswith("--- "):
                continue
            # At group exit strace 6.13 can leave an incomplete record for
            # a detached thread. Reject the whole observation and repeat
            # it. Never guess which call it was or whether it succeeded.
            if position + 1 == len(lines) and (line == "???(" or re.fullmatch(
                    r"(?:\?\?\?|mmap|munmap|mremap|madvise|mprotect)\(.*"
                    r"(?: <detached \.\.\.>|\)\s+= \?(?: <unavailable>)?)", line)):
                incomplete = True
                continue
            match = re.fullmatch(r"(mmap|munmap|mremap|madvise|mprotect)\(.*\)\s+= (0x[0-9a-f]+|0|-1 \w+ .+)", line)
            if not match:
                raise ValueError(("unknown strace record", line))
            kind, result = match.groups()
            calls[kind] += 1
            if result.startswith("-1 "):
                errors[kind + " " + result.split()[1]] += 1
            elif kind == "mmap":
                file = re.search(r"<([^<>]+)>", line)
                if file:
                    mapped[Path(file[1]).name] += 1
            elif kind == "madvise":
                for flag in re.findall(r"\bMADV_\w+\b", line):
                    advice[flag] += 1
    if not calls["mmap"] or not calls["munmap"]:
        raise ValueError("no mmap lifecycle observed")
    if incomplete:
        return None
    return {"syscalls": dict(calls), "errors": dict(errors), "files": dict(mapped), "advice": dict(advice)}


MAX_MAP_ATTEMPTS = 12


def maps(work, root, expected, *, make=command, finish=execute):
    """Count successful, failed and file-backed operations outside timed runs."""
    report = {}
    for name in TIMED:
        for attempt in range(MAX_MAP_ATTEMPTS):
            clean(work)
            with tempfile.TemporaryDirectory(dir=work) as d:
                cmd = ["strace", "--seccomp-bpf", "--kill-on-exit", "-qq", "-yy", "-ff",
                       "-e", "trace=mmap,munmap,mremap,madvise,mprotect", "-o", Path(d) / "map",
                       *make(root, name, 2)]
                out, _ = observed(cmd, cwd=work, env=environment(work))
                if out.returncode or out.stderr or out.stdout or finish(work) != expected:
                    raise ValueError(("mapping trace changed the link", out))
                observation = map_records(d)
            if observation is not None:
                report[name] = dict(observation, discarded_incomplete=attempt)
                break
            print("Incomplete mapping trace, discarding sample", name, attempt + 1, flush=True)
        else:
            raise ValueError(("incomplete mapping traces", name))
    return report


def allocations(work, root, expected, workers):
    from allocator_meter import counters
    report = {}
    for name in DYNAMIC:
        rows = []
        for _ in range(3):
            clean(work)
            cmd = command(root, name, workers)
            cmd[0] = root / name / "meter"
            out, _ = observed(cmd, cwd=work, env=environment(work))
            row, = counters(out)
            calls = row["producer"]
            if ((name == "native") == bool(sum(calls.values()))
                    or (name != "native" and (not (calls["bald_allocate"] or calls["bald_zeroed"])
                                               or not calls["bald_free"]))):
                raise ValueError(("unexpected host calls", name, calls))
            if execute(work) != expected:
                raise ValueError("instrumentation changed the output")
            rows.append(row)
        report[name] = rows
    return report


def embedded(work, root, expected, count):
    from allocator_meter import counters
    report = {}
    repeats = 16
    for name in IMAGES:
        clean(work)
        cmd = command(root, name, 2)
        # The CLI response loader consumes the flavor before calling the
        # native dispatcher. The embedded entry point starts after that step.
        assert cmd[1:3] == ["-flavor", "ld.lld"]
        del cmd[1:3]
        cmd[0] = root / name / "meter"
        env = environment(work)
        env.update(BALD_AUDIT_EMBEDDED=str(repeats), BALD_AUDIT_EVENTS=str(work / "events"))
        out, _ = observed(cmd, cwd=work, env=env)
        rows = counters(out)
        if len(rows) != repeats or execute(work) != expected:
            raise ValueError("embedded links changed the output or returned early")
        if name != "native":
            last = rows[-1]["producer"]
            if not last["bald_free"] or last["bald_allocate"] + last["bald_zeroed"] != last["bald_free"]:
                raise ValueError(("unbalanced producer allocations", last))
        report[name] = rows
    report["observed"] = events(work / "events", count, embedded=repeats)
    return report


def cpus_for(workers):
    choices = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        directory = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        key = tuple((directory / f).read_text().strip() for f in ("physical_package_id", "core_id"))
        choices.setdefault(key, cpu)
    if len(choices) < workers:
        raise ValueError("not enough distinct cores")
    return list(choices.values())[:workers]


def measure(tool, work, root, expected, workers, *, make=command, finish=execute):
    original = os.sched_getaffinity(0)
    cpus = cpus_for(workers)
    rows = {name: [] for name in TIMED}
    env = environment(work)
    os.sched_setaffinity(0, cpus)
    try:
        for i in range(-1, 16):
            offset = i % len(TIMED)
            names = TIMED[offset:] + TIMED[:offset]
            if i // len(names) % 2:
                names = names[::-1]
            for name in names:
                clean(work)
                out, usage = sample(tool, make(root, name, workers), cwd=work, env=env)
                if out.returncode or out.stderr or out.stdout or finish(work) != expected:
                    raise ValueError(("unexpected result", out))
                if i >= 0:
                    rows[name].append(usage)
    finally:
        os.sched_setaffinity(0, original)
    stats, ratios = {}, {}
    for name, results in rows.items():
        stats[name] = {k: median(r[k] for r in results) for k in results[0]}
        ratios[name] = {
            k: round(median(row[k] / base[k] for row, base in zip(results, rows["native"], strict=True)), 4)
            for k in ("cpu_ns", "wall_ns", "peak_kib")
        }
    return {"cpus": cpus, "median": stats, "paired_vs_native": ratios, "observations": rows}


CASES = [
    ("small", 12, 1024, 0),
    ("sparse", 128, 1024, 8),
    ("dense", 192, 4096, 0),
]


def run(root, output):
    import allocator_meter
    import joined

    selected = verify(root)
    packed = joined.verify(root, selected)
    if "allocator" not in selected["checks"]:
        raise ValueError("expected the Bump-backed producers")
    allocator_meter.verify(root)
    output.mkdir(mode=0o700)
    (output / "inputs.json").write_text(json.dumps(dict(selected, joined=packed), sort_keys=True, indent=2) + "\n")
    for label, members, rows, gap in CASES:
        print("Linking", label, flush=True)
        with tempfile.TemporaryDirectory(dir=root) as tmp, subreaper():
            work = Path(tmp) / label
            tool = monitor(Path(tmp))
            n = compile_fixture(work, members, rows, gap)
            case = compare(work, root, n)
            result = {"output": case, "sites": n, "members": members, "gap": gap,
                      "input_bytes": sum((work / f).stat().st_size for f in
                                         ["start.o", "verify.o", "lib0.a", "lib1.a"])}
            print("Output", case, flush=True)
            for workers in (1, 2, 4):
                obs = measure(tool, work, root, case["sha256"], workers)
                print(label, workers, "ratios", obs["paired_vs_native"], flush=True)
                obs["allocator"] = allocations(work, root, case["sha256"], workers)
                result[str(workers)] = obs
            result["mappings"] = maps(work, root, case["sha256"])
            if label == "small":
                result["embedded"] = embedded(work, root, case["sha256"], n)
                result["other"] = variants(work, root, n)
                result["errors"] = failures(work, root)
            (output / (label + ".json")).write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    allocator_meter.verify(root)
    if verify(root) != selected or joined.verify(root, selected) != packed:
        raise ValueError("linker changed during measurements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    run(args.images.resolve(), args.report.resolve())
