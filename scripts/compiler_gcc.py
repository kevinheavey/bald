"""Discover native linker workloads from GCC sources, independent of DejaGNU."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import fnmatch
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess

from upstream_testsuite import run

SUITES = ("torture", "dg", "compat", "lto")


@dataclass
class Program:
    suite: str
    files: list[Path]
    execute: bool
    flags: list[str]
    archive: bool = False
    link_options: tuple[str, ...] = ()
    expect: dict | None = None


def options(text, directive):
    """Only unconditional options. Target predicates require DejaGNU."""
    pattern = r'\{\s*dg-' + directive + r'\s+(?:"([^"]*)"|\{([^{}]*)\}|([^\s{}"]+))\s*\}'
    return [arg for match in re.finditer(pattern, text)
            for arg in shlex.split(match[1] or match[2] or match[3] or "")]


def lto_enabled(flags):
    # -flto-partition=... controls partitioning but does not enable LTO.
    for flag in reversed(flags):
        if flag == "-fno-lto":
            return False
        if flag == "-flto" or flag.startswith("-flto="):
            return True
    return False


def discover(root, suites):
    # Freeze the selected GCC 14 variants for both survey and catalog generation.
    # Never retry a failure with different flags at test time.
    path = Path(__file__).parent / "fixtures/compiler-corpus/gcc-options.json"
    overrides = {flag: set(names) for flag, names in json.loads(path.read_text()).items()}
    expectations = json.loads(path.with_name("gcc-expectations.json").read_text())
    for case in programs(root, suites):
        name = str(case.files[0].relative_to(root))
        for flag, names in overrides.items():
            if name in names:
                if flag.startswith("-Wl,"):
                    case.link_options += (flag,)
                else:
                    case.flags.append(flag)
        case.expect = expectations.get(name)
        if case.expect:
            text = case.files[0].read_text(errors="replace")
            if case.files[0].parent.name == "hwasan":
                case.flags.append("-fsanitize=hwaddress")
            if case.expect.get("output") == "asan":
                if "-fsanitize=address" not in options(text, "options"):
                    case.flags.append("-fsanitize=address")
                if "target pthread" in text:
                    case.flags.append("-pthread")
                if "-D__NO_INLINE__" in text:
                    case.flags.append("-D__NO_INLINE__")
                # These tests run at one optimization level in asan.exp.
                level = re.search(r'dg-skip-if ""\s+\{ \*-\*-\* \}\s+\{ "\*" \}\s+\{ "(-O[0-3s])" \}', text)
                if level:
                    case.flags.append(level[1])
        yield case


def programs(root, suites):
    if "torture" in suites:
        folder = root / "gcc.c-torture/execute"
        for src in sorted(folder.rglob("*.[cS]")):
            if src.parent.name == "lib" or src.name.endswith("-lib.c"):
                continue
            files, flags = [src], []
            if src.parent.name == "builtins":
                files += [src.with_name(src.stem + "-lib.c"), src.parent / "lib/main.c"]
                flags = ["-fno-tree-dse", "-fno-tree-loop-distribute-patterns",
                         "-fno-tracer", "-fno-ipa-ra", "-fno-inline-functions"]
            if src.parent.name == "ieee":
                flags.append("-fno-inline")
            yield Program("torture", files, True, flags)
    for tree in ("gcc.dg", "g++.dg"):
        folder = root / tree
        if "compat" in suites:
            for src in sorted((folder / "compat").rglob("*_main.[cC]")):
                files = [src.with_name(src.name.replace("_main.", "_" + part + "."))
                         for part in ("main", "x", "y")]
                flags = ["-std=gnu++14"] if tree == "g++.dg" else []
                yield Program("compat", files, True, flags)
        if "lto" in suites:
            for src in sorted((folder / "lto").glob("*_0.[cC]")):
                text = src.read_text(errors="replace")
                action = re.search(r"\{\s*dg-lto-do\s+([\w-]+)", text)
                action = action[1] if action else "run"
                stem = src.stem[:-1]
                files = sorted(src.parent.glob(stem + "[0-9]*.[cC]"),
                               key=lambda p: int(p.stem[len(stem):]))
                # Select one upstream option set. For compile-only cases, exercise
                # IR merging with a relocatable link instead of requiring main.
                opts = re.search(r'\{\s*dg-lto-options\s*\{\s*[{"]([^}"]*)', text)
                flags = shlex.split(opts[1]) if opts else []
                flags += options(text, "lto-additional-options")
                if action in ("assemble", "incr-link"):
                    flags += ["-r", "-nostdlib"]
                if not lto_enabled(flags):
                    flags.insert(0, "-flto")
                yield Program("lto", files, action == "run", flags, action == "ar-link")
        if "dg" in suites:
            for src in sorted(folder.rglob("*")):
                if src.suffix not in (".c", ".C", ".cc", ".cpp") or not src.is_file():
                    continue
                if src.relative_to(folder).parts[0] in ("compat", "lto"):
                    continue
                text = src.read_text(errors="replace")
                action = re.search(r"\{\s*dg-do\s+(run|link)\b", text)
                if action:
                    extra = [src.parent / name for name in options(text, "additional-sources")]
                    flags = []
                    if tree == "g++.dg":
                        flags = cxx_dialect(src.relative_to(folder), text, text[action.end():])
                    yield Program("dg", [src, *extra], action[1] == "run", flags)


def cxx_dialect(path, text, target):
    """Select a dialect for common g++-dg predicates on the C++17 host."""
    for directive in ("options", "additional-options"):
        if any(arg.startswith("-std=") for arg in options(text, directive)):
            return []
    standard = re.match(r"\s*\{\s*target c\+\+(20|23|26|14_down)\s*\}", target)
    if standard:
        return ["-std=gnu++" + standard[1].removesuffix("_down")]
    if re.match(r"\s*\{ target \{ c\+\+11 && c\+\+14_down \} \}", target):
        return ["-std=gnu++14"]
    if re.match(r"\s*\{ target \{ c\+\+23 && float\d+_runtime \} \}", target):
        return ["-std=gnu++23"]
    # lib/g++-dg.exp sets the minimum dialect for this directory.
    return ["-std=gnu++20"] if path.parts[0] == "coroutines" else []


def defaults(src):
    flags = ["-O2", "-w", "-ffunction-sections", "-fdata-sections"]
    if src.suffix == ".c":
        flags += ["-Wno-error=implicit-int", "-Wno-error=implicit-function-declaration",
                  "-Wno-error=incompatible-pointer-types", "-Wno-error=int-conversion"]
    return flags


def compile_flags(case, src):
    text = src.read_text(errors="replace")
    flags = defaults(src) + case.flags + options(text, "options") + options(text, "additional-options")
    # LTO programs can mix C and C++. The entry point selects the driver
    # for the whole program, and g++ treats .c inputs as C++ by default.
    if case.suite == "lto" and case.files[0].suffix == ".C" and src.suffix == ".c":
        flags += ["-x", "c"]
    if case.suite == "compat" and src.name.startswith("new1_"):
        flags.append("-O0")
    # GCC 14 lacks these diagnostics from the newer suite. Keep codegen options.
    return [arg for arg in flags if arg not in ("-fdump-tree-crc", "-fdump-tree-crc-details")
            and not arg.startswith("-Wzero-init-padding-bits=")]


def invoke(directory, step, argv, timeout=60):
    with (directory / "commands.log").open("a") as out:
        print(shlex.join(map(str, argv)), file=out)
    return run(argv, directory, directory / (step + ".log"), stdin=subprocess.DEVNULL,
               timeout=timeout)


def linker_prefix(directory, tool):
    """Write before starting workers so no concurrent fork inherits a writable ld."""
    directory.mkdir(parents=True)
    # A private -B prefix and a trace distinguish actual links from a driver
    # that silently selected its default linker.
    shim = directory / "ld"
    shim.write_text('#!/bin/sh\nprintf "%s\\0" "$@" > link.argv\nexec '
                    + shlex.quote(str(tool)) + ' "$@"\n')
    shim.chmod(0o755)
    return directory


def checked_output(expect, rc, raw):
    """Return comparable output, or None for an invalid execution. See oracle.rs."""
    expect = expect or {}
    if rc != expect.get("status", 0) or any(s.encode() not in raw for s in expect.get("contains", [])):
        return None
    mode = expect.get("output")
    if mode is None:
        return raw
    if mode == "atomic":
        # c11-atomic-exec-5.c races two valid outcomes. Only the split varies.
        names = []
        for line in raw.splitlines():
            m = re.fullmatch(rb"([a-z0-9_]+) \(a\) ([0-9]+) pass, 0 fail; \(b\) ([0-9]+) pass, 0 fail", line)
            if not m or int(m[2]) + int(m[3]) != 10000:
                return None
            names.append(m[1])
        return b"\n".join(names) if len(names) == 95 else None
    if mode == "asan":
        # Backtraces include each linker's paths, addresses and build IDs.
        headers = re.findall(rb"ERROR: AddressSanitizer: ([-a-z]+) on address", raw)
        accesses = re.findall(rb"(?m)^(READ|WRITE) of size ([0-9]+) at ", raw)
        if len(headers) != 1 or len(accesses) != 1 or b"==ABORTING" not in raw:
            return None
        return b" ".join([headers[0], *accesses[0]])
    if mode == "ubsan":
        # Keep all source locations, error descriptions and notes. The
        # accompanying memory dumps contain process-specific bytes.
        raw = b"\n".join(line for line in raw.split(b"\n")
                         if b": runtime error:" in line or b": note:" in line)
    elif mode != "pointers":
        raise ValueError(f"unknown output comparison: {mode}")
    # Preserve pointer equality and all surrounding bytes, including small
    # hex constants. Only the named pointer-printing tests opt into this.
    addresses = {}

    # Some old fixtures use %x for pointers, so select only their address column.
    pattern = expect.get("pointer", r"(0x[0-9a-f]{10,16})\b")

    def replace(match):
        ident = addresses.setdefault(match[1], len(addresses))
        return raw[match.start():match.start(1)] + f"<ptr{ident}>".encode() + raw[match.end(1):match.end()]

    result = re.sub(pattern.encode(), replace, raw)
    return result if addresses else None


def link(directory, prefix, driver, flags, objects, execute, expected, timeout, expect=None):
    directory.mkdir()
    # A language override intended for source files must not apply to ELF inputs.
    if "-x" in flags:
        flags = [*flags, "-x", "none"]
    # --as-needed requires the objects to precede the libraries they use.
    libs = [flag for flag in flags if flag.startswith("-l")]
    flags = [flag for flag in flags if not flag.startswith("-l")]
    if "-nostdlib" not in flags and "-r" not in flags:
        libs.append("-lm")
    rc = invoke(directory, "link", [driver, f"-B{prefix}/", *flags, *objects, *libs, "-o", "app"])
    if not (directory / "link.argv").exists():
        return {"status": "DRIVER_FAIL", "exit": rc}
    if rc or not (directory / "app").is_file():
        return {"status": "LINK_FAIL", "exit": rc}
    if execute:
        try:
            rc = invoke(directory, "run", ["./app"], timeout)
        except OSError as error:
            return {"status": "EXEC_FAIL", "error": str(error)}
        actual = checked_output(expect, rc, (directory / "run.log").read_bytes())
        if actual is None:
            return {"status": "RUN_FAIL", "exit": rc}
        if expected is None:
            return {"status": "PASS", "output": actual}
        if actual != expected:
            return {"status": "OUTPUT_MISMATCH"}
    return {"status": "PASS"}


def recipe(case):
    """Freeze per-translation-unit compiler options before either harness runs."""
    text = case.files[0].read_text(errors="replace")
    # Never qualify an upstream negative test on an ordinary zero exit.
    # dg-xfail is a separate, often target-specific, annotation.
    should_fail = re.search(r"\{\s*dg-shouldfail\b", text)
    if bool(should_fail) != bool((case.expect or {}).get("status")) or (case.expect and not case.execute):
        raise ValueError(f"execution expectation disagrees with directives: {case.files[0]}")
    factor = re.search(r"\{\s*dg-timeout-factor\s+(\d+)\s*\}", text)
    compile_timeout = 60 * int(factor[1]) if factor else 60
    # dg-additional-sources share their entry point's driver options.
    units = [compile_flags(case, case.files[0] if case.suite == "dg" else src) for src in case.files]
    src = case.files[0]
    # G++ normally treats even .c files as C++. The mixed ABI tests pass
    # -x c for their C companions, while the entry point is still C++.
    if (case.suite == "dg" and src.suffix == ".C" and any(f.suffix == ".c" for f in case.files[1:])
            and "-x" in units[0]):
        index = units[0].index("-x")
        if units[0][index + 1:index + 2] == ["c"]:
            del units[0][index:index + 2]
    link_flags = units[0] + options(text, "extra-ld-options")
    # lib/atomic-dg.exp links the atomic suite against libatomic. Native GCC
    # also emits library calls for 128-bit operations on x86-64.
    if (src.parent.name == "atomic" or "dg-require-effective-target sync_int_128_runtime" in text
            or 'dg-additional-options "-latomic" { target libatomic_available }' in text):
        if "-latomic" not in link_flags:
            link_flags.append("-latomic")
    if 'dg-additional-options "-no-pie" { target pie_enabled }' in text:
        link_flags.append("-no-pie")
    link_flags.extend(case.link_options)
    if "-r" in link_flags:
        link_flags.append("-no-pie")
    return units, link_flags, compile_timeout


def exercise(work, name, case, prefixes, args):
    directory = work / name
    directory.mkdir(parents=True)
    driver = "g++" if case.files[0].suffix in (".C", ".cc", ".cpp") else "gcc"
    for src in case.files:
        if not src.is_file():
            return {"status": "MISSING_SOURCE", "file": src.name}, None
    units, link_flags, compile_timeout = recipe(case)
    objects = []
    for i, (src, flags) in enumerate(zip(case.files, units, strict=True)):
        obj = directory / f"{i}.o"
        rc = invoke(directory, f"compile-{i}", [driver, *flags, "-c", src, "-o", obj], compile_timeout)
        if rc or not obj.is_file():
            return {"status": "COMPILE_FAIL", "file": src.name, "exit": rc}, None
        objects.append(obj)
    if case.archive:
        archive = directory / "parts.a"
        rc = invoke(directory, "archive", ["gcc-ar", "rcs", archive, *objects[1:]], timeout=300)
        if rc:
            return {"status": "ARCHIVE_FAIL", "exit": rc}, None
        objects = [objects[0], archive]
    if "-r" not in link_flags and args.mode == "gc":
        link_flags.append("-Wl,--gc-sections")
    # GCC's LTO objects need liblto_plugin.so. LLD cannot consume that format.
    ref = "bfd" if lto_enabled(link_flags) else "lld"
    ref_flags = link_flags + (["-Wl,--threads=1"] if ref == "lld" else [])
    baseline = link(directory / "reference", prefixes[ref], driver, ref_flags, objects,
                    case.execute, None, args.timeout, case.expect)
    baseline.update(reference=ref, action="run" if case.execute else "link")
    if baseline["status"] != "PASS":
        return baseline, None
    output = baseline.pop("output", None)
    bald_flags = [*link_flags, "-Wl,--no-fork,--threads=1"]
    candidate = link(directory / "bald", prefixes["bald-" + ref], driver, bald_flags, objects,
                     case.execute, output, args.timeout, case.expect)
    if candidate["status"] == "OUTPUT_MISMATCH":
        # A program may print e.g. ASLR-dependent addresses. Confirm that the
        # reference itself has repeatable output before reporting a difference.
        ref_dir = directory / "reference"
        rc = invoke(ref_dir, "repeat", ["./app"], args.timeout)
        if checked_output(case.expect, rc, (ref_dir / "repeat.log").read_bytes()) != output:
            baseline.update(status="UNSTABLE_OUTPUT", repeat_exit=rc)
            return baseline, None
    if candidate["status"] == "PASS" and not args.keep_passes:
        shutil.rmtree(directory)
    return baseline, candidate


def run_gcc(work, root, tools, args):
    programs = {str(p.files[0].relative_to(root)): p for p in discover(root, args.suite)}
    selected = [k for k in programs if fnmatch.fnmatchcase(k, args.case)]
    print("GCC selection:", dict(Counter(programs[k].suite for k in selected)), flush=True)
    baseline, candidate = {}, {}
    if args.list:
        print(*selected, sep="\n")
        return baseline, candidate
    prefixes = {}
    for ref in ("bfd", "lld"):
        prefixes[ref] = linker_prefix(work / "bin" / ref, tools[ref])
        alias = work / ("ld." + ref)
        alias.symlink_to(tools["bald"])
        prefixes["bald-" + ref] = linker_prefix(work / "bin" / ("bald-" + ref), alias)
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks = {pool.submit(exercise, work, key, programs[key], prefixes, args): key
                 for key in selected}
        for i, task in enumerate(as_completed(tasks), 1):
            key = tasks[task]
            before, after = task.result()
            baseline[key] = {**before, "suite": programs[key].suite}
            if after:
                candidate[key] = after
                if after["status"] != "PASS":
                    print(key, after, flush=True)
            if i % 250 == 0 or i == len(selected):
                print(f"GCC {i}/{len(selected)}, {len(candidate)} reference passes", flush=True)
    return dict(sorted(baseline.items())), dict(sorted(candidate.items()))
