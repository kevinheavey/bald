"""Check the automatically translated GNU release library on real system calls.

The client never prints entropy. QEMU user mode observes only addresses,
sizes, flags and results, including requests normally handled in the vDSO.
"""
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import gnu_words
from native_release import cargo_artifacts, compiler
from research import bazel, failures, trial
from verified import package, release_probe, TARGET, tree_hash, WORKSPACE

CLIENT = Path(__file__).with_name("getrandom_client.rs")
LENGTHS = [1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 255, 256, 257, 4095, 4096, 4097, 65537]
OUTPUT = b"18 initialized and 18 uninitialized slices, u32 and u64\n"
IMPORTS = {"read", "close", "open", "poll", "__errno_location", "syscall", gnu_words.ALIAS, "dlsym"}
SWITCH = "getrandom_test_linux_fallback"
BACKEND = Path("src/backends/linux_android_with_fallback.rs")


def inputs(run):
    expected, _, stub = gnu_words.inputs(run)
    manifest, read = release_probe(run, gnu_words.REQUEST)
    entries = read("plan.json")["packages"]
    client, cfg = entries["getrandom"], entries["cfg_if"]
    generated = package(client["label"], "getrandom")
    dep = package(cfg["label"], "cfg_if")
    probes = read("probes.json")
    if (manifest["status"] != "succeeded" or cfg["features"] or cfg["transformations"]
            or cfg["edition"] != "2018" or client["edition"] != "2024"
            or any(probes[k] != {"stage": "passed MIR"} for k in ("getrandom", "cfg_if"))):
        raise ValueError("expected a complete GNU release probe")
    rules = client["transformations"]
    counts = Counter(a.get("rule", a.get("kind")) for a in rules)
    if counts != {"relocate-input": 1, "build cfg": 5, "target environment": 1,
                  "inline block module": 1, "function-local C void implementation": 1,
                  "slice pointer views": 1, "variadic C imports": 1}:
        raise ValueError(f"review new translation rules {counts}")
    edits = {a["rule"]: a for a in rules if "rule" in a}
    local = edits["function-local C void implementation"]
    nested = edits["inline block module"]
    views = edits["slice pointer views"]
    if (edits["target environment"]["value"] != "gnu"
            or local["type"] != "::core::ffi::c_void" or local["paths"] != 7
            or local["file"] != nested["file"] or nested["input"] != "utils/lazy_ptr.rs"
            or any(a["checked"] != ["library", "test"] for a in (local, nested, views))
            or len(views["sites"]) != 3
            or {(a["conversion"], a["mutable"]) for a in views["sites"]}
            != {("as_uninit", True), ("as_uninit", False), ("assume_init", True)}):
        raise ValueError("review pointer, type or file evidence")
    return expected, client["label"], generated, dep, stub, CLIENT.read_bytes()


def projected(rustc, folder, packages, alternate=None):
    # Recompile the emitted sources, including the Rust side of the exact
    # projected GNU declarations. Keep this distinct from the Cargo control.
    common = [rustc, "--target", TARGET, "-O", "-Clto=thin", "-Ccodegen-units=1"]
    dependencies = []
    for name, src, edition in packages:
        artifact = folder / f"lib{name}.rlib"
        args = [*common, f"--edition={edition}", "--crate-type=lib", f"--crate-name={name}",
                "--cap-lints=allow", *dependencies]
        env = dict(os.environ, CARGO_PKG_VERSION=gnu_words.REQUEST.split("@")[1])
        if name == "getrandom" and alternate is not None:
            def expand(root, flags):
                return subprocess.check_output([*args, *flags, f"--remap-path-prefix={root}=/crate",
                                                "-Zunpretty=expanded", root / "lib.rs"],
                                               env=dict(env, RUSTC_BOOTSTRAP="1"))

            flags = ["--cfg", SWITCH]
            if expand(src.parent, flags) != expand(alternate / "src", []):
                raise ValueError("test selection changed expanded Rust source")
            args.extend(flags)
        subprocess.run([*args, src, "-o", artifact], check=True, env=env)
        dependencies.extend(["--extern", f"{name}={artifact}"])
    out = folder / "projected"
    subprocess.run([*common, "--edition=2024", "-L", f"dependency={folder}", *dependencies[-2:],
                    CLIENT, "-o", out], check=True)
    return out


def strict(label, source):
    proof = bazel(label, check=False)
    actions = failures(proof.stderr)
    diagnostics = re.findall(r"^error: a proved function uses \x60libc::[\w:]+::(\w+)\x60, "
                             r"which is foreign and unsafe$", proof.stderr, re.M)
    key = label + ":getrandom"
    test = WORKSPACE / "bazel-bin" / label[2:] / "getrandom.tests.theorem"
    if (not proof.returncode or set(actions) != {key} or actions[key]["errors"] != len(IMPORTS)
            or sorted(diagnostics) != sorted(IMPORTS) or not test.is_file()
            or tree_hash(source) != label.split("/")[3]):
        raise RuntimeError("review GNU library proof diagnostics\n" + proof.stderr[-2200:])
    return proof.stderr


def getrandom_requests(text):
    calls = []
    for row in text.splitlines():
        if " getrandom(" not in row:
            continue
        m = re.fullmatch(r"\d+ getrandom\((0x[0-9a-f]+),(\d+),(\d+)\) = (\d+)", row)
        if not m or not int(m[1], 16):
            raise ValueError("unrecognized or failed system call")
        calls.append(tuple(map(int, m.groups()[1:])))
    if calls[:1] == [(8, 1, 8)]:
        calls.pop(0)  # Nonblocking startup request by glibc on the Rust executables.
    return calls


def trace(text):
    calls = getrandom_requests(text)
    requests = [0, *(size for size in LENGTHS for _ in range(2)), 4, 8]
    if calls != [(n, 0, n) for n in requests]:
        raise ValueError(f"probe, buffer requests or scalar calls differ {calls}")


def file_trace(text):
    if getrandom_requests(text) != [(0, 0, 0)]:
        raise ValueError("expected only the library's availability probe")
    # Ignore loader activity before the probe and allocation calls. QEMU
    # shows only the address, size and return value of each read.
    rows = text.splitlines()
    probe, = [i for i, row in enumerate(rows) if re.fullmatch(r"\d+ getrandom\(0x[0-9a-f]+,0,0\) = 0", row)]
    if any("/dev/random" in row or "/dev/urandom" in row for row in rows[:probe]):
        raise ValueError("random device opened before fallback")
    actions = [row for row in rows[probe + 1:] if re.search(r" (?:open\w*|close|poll|ppoll|futex|read\w*)\(", row)]
    sizes = [*(size for size in LENGTHS for _ in range(2)), 4, 8]
    if len(actions) != 5 + len(sizes):
        raise ValueError("unexpected fallback system call count")

    def check(line, pattern):
        match = re.fullmatch(r"\d+ " + pattern, line)
        if not match:
            raise ValueError(f"unexpected fallback operation, expected {pattern}")
        return match

    address = r"0x0*[1-9a-f][0-9a-f]*"
    def opened(row, name):
        return check(row, rf'openat\((?:AT_FDCWD|-100),"/dev/{name}",O_RDONLY\|O_CLOEXEC\) = (\d+)')[1]

    pollfd = opened(actions[0], "random")
    check(actions[1], rf"poll\({address},1,-1\) = 1")
    check(actions[2], rf"close\({pollfd}\) = 0")
    fd = opened(actions[3], "urandom")
    # FUTEX_WAKE has only three operands. Registers beyond them are unspecified.
    check(actions[4], rf"futex\({address},FUTEX_PRIVATE_FLAG\|FUTEX_WAKE,2147483647(?:,[^,)]+){{3}}\) = 0")
    for line, n in zip(actions[5:], sizes, strict=True):
        check(line, rf"read\({fd},{address},{n}\) = {n}")


def run_checks(programs, observe=trace):
    qemu = shutil.which("qemu-x86_64")
    if not qemu:
        raise RuntimeError("QEMU user mode is needed for syscall sizes")
    for _ in range(2):
        for name, exe in programs.items():
            for emulate in (False, True):
                command = [qemu, "-strace", exe] if emulate else [exe]
                result = subprocess.run(command, capture_output=True, timeout=30)
                if result.returncode or result.stdout != OUTPUT or (not emulate and result.stderr):
                    raise RuntimeError(f"failed buffer or scalar check for {name}, emulated={emulate}")
                if emulate:
                    observe(result.stderr.decode())


def check(data, fallback):
    expected, label, generation, dep, stub, code = data
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="entropy_") as root:
        folder = Path(tmp)
        stage = Path(root)
        alternate = None
        target = generation
        if fallback:
            # Only the package under test receives its upstream test cfg.
            # Stock Rattle accepts Cargo features, with no general --cfg.
            # In an isolated copy, materialize just that Boolean and demand
            # an identical Rust expansion before using the copy.
            command = ["cargo", "rustc", "--lib", "--locked", "--release", "-j1", "--target", TARGET,
                       "--message-format=json-render-diagnostics", "--target-dir", folder / "target",
                       "-p", gnu_words.REQUEST, "--", "--cfg", SWITCH]
            args, _, _ = cargo_artifacts(command, ["getrandom"], expected)
            target = shutil.copytree(generation, stage / "getrandom")
            path = target / BACKEND
            text = path.read_text()
            if text.count(SWITCH) != 1 or text.count(f"cfg!({SWITCH})") != 1:
                raise ValueError("review upstream fallback switch")
            path.write_text(text.replace(f"cfg!({SWITCH})", "true"))
            stamp = tree_hash(target)
            (stage / stamp).mkdir()
            alternate = target = target.rename(stage / stamp / "getrandom")
            label = f"//{stage.name}/{stamp}/getrandom"
        else:
            args = compiler([gnu_words.REQUEST], ["getrandom"], expected=expected)
        cargo = folder / "cargo"
        subprocess.run([*args, CLIENT, "-o", cargo], check=True)
        generated = projected(args[0], folder, [
            ("libc", stub / "rust/lib.rs", "2021"),
            ("cfg_if", dep / "src/lib.rs", "2018"),
            ("getrandom", generation / "src/lib.rs", "2024"),
        ], alternate)
        diagnostic = strict(label, target)
        rattle = trial(stage, "api", code, [label], diagnostic, tree_hash(target),
                       checked=label, foreign=True)
        run_checks({"Cargo": cargo, "generated Rust": generated, "unproved Rattle": rattle},
                   file_trace if fallback else trace)
        print("38 API calls twice per engine, native and under QEMU.",
              "Probe, poll, wake and 36 device reads." if fallback else "37 getrandom requests.",
              "Rattle is unproved. No entropy comparison.", flush=True)


def main(run):
    data = inputs(run)
    for fallback in (False, True):
        check(data, fallback)
        if inputs(run) != data:
            raise ValueError("GNU client inputs changed")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
