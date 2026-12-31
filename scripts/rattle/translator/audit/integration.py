"""Build existing Bald integration suites once and point them at real linker images."""
import argparse
import json
from functools import cache
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measure import digest
from processes import subreaper
from verified import ROOT, TARGET, tree_hash

REPO = ROOT.parents[2]
CRATE = REPO / "crates/bald"
SUITES = {
    "relr_debug": "elf/relr_debug.rs",
    "metadata": "elf_glibc_metadata.rs",
    "dynamic": "elf_dynamic_links/main.rs",
    "relocations": "elf_relocation_fields/main.rs",
    "resolution": "elf_gnu_resolution/main.rs",
    "incremental": "incremental_elf/main.rs",
    "lto": "elf_lto_links/main.rs",
}

LIBS = """bald_elf64_view bald_elf_replace_elf bald_elf_replace_image bald_elf_replace_relr
bald_elf_replace_spans bald_elf_replace_state bald_elf_types bald_input_cache_format
bald_llvm_irsymtab bald_par bald_test_support_base bald_test_support_cross_tools
bald_test_support_drivers bald_test_support_dynamic bald_test_support_elf
bald_test_support_elf_rewrite bald_test_support_host_tools bald_test_support_incremental
bald_test_support_lld bald_test_support_lld_work bald_test_support_lto
bald_test_support_pe bald_test_support_python bald_test_support_verdict""".split()


def support(build_dir):
    args = ["cargo", "build", "--lib", "--locked", "--offline", "--profile", "ci-test",
            "--target", TARGET, "-j2", "--message-format=json-render-diagnostics"]
    for lib in LIBS:
        args.extend(["-p", lib.replace("_", "-")])
    env = dict(os.environ, CARGO_TARGET_DIR=str(build_dir), CARGO_INCREMENTAL="0")
    return subprocess.check_output(args, cwd=REPO, text=True, env=env)


def compiler(artifacts):
    paths = set()
    libraries = {}
    native = set()
    for line in artifacts.splitlines():
        item = json.loads(line)
        if item["reason"] == "build-script-executed":
            native.update(item["linked_paths"])
        if item["reason"] != "compiler-artifact":
            continue
        for path in map(Path, item["filenames"]):
            if path.suffix in (".rlib", ".so"):
                paths.add(path.parent)
            if path.suffix == ".rlib" and TARGET in path.parts:
                libraries.setdefault(item["target"]["name"], set()).add(path)
    args = ["rustc", "--test", "--edition=2024", "--target", TARGET, "-Copt-level=1",
            "-Cdebug-assertions=no", "-Coverflow-checks=no"]
    for path in sorted(paths):
        args += ["-L", f"dependency={path}"]
    for directive in sorted(native):
        args += ["-L", directive]
    for name in [*LIBS, "libc", "tempfile"]:
        path, = libraries[name]
        args += ["--extern", f"{name}={path}"]
    return args


def source_hash(name):
    file = CRATE / "tests" / SUITES[name]
    return digest(file) if file.name != "main.rs" else tree_hash(file.parent)


def harnesses(root, artifacts):
    args = compiler(artifacts)
    dest = root / "harnesses"
    dest.mkdir(exist_ok=True)
    inputs = {}
    for name, relative in SUITES.items():
        before = source_hash(name)
        test = CRATE / "tests" / relative
        binary = dest / name
        # The incremental suite uses env! at compile time. Resolve that one
        # invocation via the private PATH below so all images share one test binary.
        env = dict(os.environ, CARGO_MANIFEST_DIR=str(CRATE), CARGO_BIN_EXE_bald="bald")
        subprocess.run([*args, test, "-o", binary], cwd=CRATE, check=True, env=env)
        if before != source_hash(name):
            raise ValueError("test sources changed")
        inputs[name] = dict(source=before, binary=digest(binary))
        print("built", name, len(names(binary)), flush=True)
    (dest / "inputs.json").write_text(json.dumps(inputs, indent=2, sort_keys=True))


def names(test):
    out = subprocess.check_output([test, "--list", "--format=terse"], cwd=CRATE, text=True)
    found = [s.removesuffix(": test") for s in out.splitlines() if s.endswith(": test")]
    if not found:
        raise ValueError(f"no tests in {test}")
    return found


@cache
def system_bfd():
    bfd = shutil.which("ld.bfd")
    if bfd and re.search(r"\b2\.44\b", subprocess.check_output([bfd, "--version"], text=True).splitlines()[0]):
        return bfd
    return None


def environment(tmp, program):
    env = dict(os.environ, CARGO_BIN_EXE_bald=str(program),
               PATH=os.pathsep.join([str(program.parent), os.environ["PATH"]]), BALD_INTERNAL_REPLACE_SPACING="0",
               BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL="0", BALD_INTERNAL_USER_CACHE=str(tmp / "cache"),
               TMPDIR=str(tmp), CARGO_MANIFEST_DIR=str(CRATE))
    if "BALD_REFERENCE_GNU_LD" not in env and (bfd := system_bfd()):
        env["BALD_REFERENCE_GNU_LD"] = bfd
    return env


def run_one(test, name, work, image):
    # Observe successful execve calls, including test-created symlinks
    # named ld. A test that simply returned early is not a linker result.
    program = work / image / "bald"
    with tempfile.TemporaryDirectory(dir=work) as tmp, subreaper():
        tmp = Path(tmp)
        env = environment(tmp, program)
        trace = tmp / "exec.trace"
        events = tmp / "producer.log"
        env.pop("BALD_AUDIT_EVENTS", None)
        if image == "trace":
            env["BALD_AUDIT_EVENTS"] = str(events)
        proc = subprocess.run(
            ["strace", "--kill-on-exit", "--seccomp-bpf", "-qq", "-f", "-s", "4096", "-e",
             "trace=execve,symlink,symlinkat,readlink,clone,clone3", "-o", trace,
             test, "--exact", name, "--include-ignored", "--nocapture", "--test-threads=1"],
            cwd=CRATE, env=env, timeout=300, capture_output=True, text=True, errors="replace")
        calls, direct = executions(trace.read_text(errors="replace"), program)
        log = events.read_text() if events.exists() else ""
        passed = proc.returncode == 0 and "test result: ok. 1 passed" in proc.stdout
        skips = [line.strip() for line in (proc.stdout + "\n" + proc.stderr).splitlines()
                 if re.search(r"skipp(?:ing|ed)\b", line, re.I)]
        return {"ok": passed, "exit": proc.returncode, "execs": calls, "direct": direct,
                "calls": log.splitlines(), "skips": skips, "stderr": proc.stderr, "stdout": proc.stdout}


def completed(trace):
    pending = {}
    # A new thread can run before the parent's clone result is printed.
    # Reassemble split syscalls at entry, discarding incomplete records.
    events = []
    for line in trace.splitlines():
        fields = line.split(None, 1)
        if len(fields) != 2 or not fields[0].isdigit():
            continue
        pid, text = fields
        if text.endswith("<unfinished ...>"):
            pending[pid] = (len(events), text.removesuffix("<unfinished ...>").rstrip())
            events.append(None)
            continue
        if text.startswith("<... "):
            name, sep, suffix = text[5:].partition(" resumed>")
            index, prefix = pending.pop(pid, (None, ""))
            if not sep or not prefix.startswith(name + "("):
                continue
            events[index] = (pid, prefix + suffix)
        else:
            events.append((pid, text))
    yield from filter(None, events)


def executions(trace, program):
    # Absolute symlinks may be gone by the end of the test. The GCC LTO
    # driver also uses *relative* execve("bin/ld.bfd", ...). For those,
    # require an exact executable readback in that process after execve.
    # It can be a worker thread that looks up the executable. Associate a
    # worker only through CLONE_THREAD, and count the execve just once.
    # Never infer execution just from a basename or a failed attempt.
    expected = program.resolve(strict=True)
    linked = set()
    calls = direct = 0
    unidentified = {}
    witnessed = set()
    for pid, line in completed(trace):
        clone = re.match(r'clone3?\((.*)\)\s+= ([1-9]\d*)$', line)
        if clone:
            child = clone[2]
            unidentified.pop(child, None)
            if pid in unidentified and re.search(r"\bCLONE_THREAD\b", clone[1]):
                unidentified[child] = unidentified[pid]
            continue
        if pid in unidentified and line.startswith('readlink("/proc/self/exe", '):
            actual = re.fullmatch(r'readlink\("/proc/self/exe", "([^"]+)", (\d+)\)\s+= (\d+)', line)
            if (actual and len(os.fsencode(actual[1])) == int(actual[3]) < int(actual[2])
                    and Path(actual[1]) == expected):
                witnessed.add(unidentified[pid])
        if not line.endswith("= 0"):
            continue
        link = re.match(r'symlink(?:at)?\("([^"]+)", (?:AT_FDCWD, )?"([^"]+)"\)', line)
        if link:
            target, alias = map(Path, link.groups())
            if target.is_absolute() and alias.is_absolute() and target.resolve() == expected:
                linked.add(alias)
            else:
                linked.discard(alias)
        exe = re.match(r'execve\("([^"]+)",', line)
        if exe:
            calls += 1
            path = Path(exe.group(1))
            unidentified.pop(pid, None)
            if path in linked or (path.is_absolute() and path.resolve() == expected):
                direct += 1
            elif not path.is_absolute():
                unidentified[pid] = calls
    return calls, direct + len(witnessed)


def selection(root, image):
    import joined
    import link_build

    if (root / "owners.json").is_file():
        import owners
        return owners.verify(root)
    selected = link_build.verify(root)
    if image == "joined":
        selected["joined"] = joined.verify(root, selected)
    return selected


def exercise(root, image, output):
    selected = selection(root, image)

    directory = root / "harnesses"
    inputs = json.loads((directory / "inputs.json").read_text())
    failures = 0
    output.mkdir(parents=True)
    metadata = dict(image=image, build=selected, tests=inputs, gnu_ld=os.getenv("BALD_REFERENCE_GNU_LD", system_bfd()))
    (output / "inputs.json").write_text(json.dumps(metadata, sort_keys=True, indent=2))
    for suite in SUITES:
        test = directory / suite
        if inputs[suite] != {"source": source_hash(suite), "binary": digest(test)}:
            raise ValueError(f"changed integration test {suite}")
        count = invoked = failed = events = 0
        with (output / (suite + ".jsonl")).open("x") as report:
            for name in names(test):
                try:
                    result = run_one(test, name, root, image)
                except subprocess.TimeoutExpired:
                    result = dict(ok=False, exit="timeout", direct=0, calls=[], skips=[])
                print(json.dumps(dict(name=name, **result)), file=report, flush=True)
                count += 1
                invoked += bool(result["direct"])
                events += bool(result["calls"])
                if not result["ok"]:
                    failed += 1
                    print(image, suite, name, "FAILED", result["exit"], flush=True)
        print(image, suite, "tests", count, "failures", failed, "invoked", invoked, "producer", events, flush=True)
        failures += failed
    if selected != selection(root, image):
        raise ValueError("build changed during tests")
    return failures


if __name__ == "__main__":
    from link_build import IMAGES
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("images", type=Path)
    cli.add_argument("image", choices=[*IMAGES, "joined"])
    cli.add_argument("output", type=Path)
    opts = cli.parse_args()
    raise SystemExit(bool(exercise(opts.images.resolve(), opts.image, opts.output)))
