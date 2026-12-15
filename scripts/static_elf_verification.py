"""Shared setup and ELF image checks for the static x86-64 verification families."""

from contextlib import nullcontext
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from elf_facts import Elf
from elf_verify import Checker


LEA = bytes.fromhex("48 8d 3d")
EXIT = bytes.fromhex("b8 3c 00 00 00 0f 05")
COLD_FLAGS = ("--no-incremental", "--no-fork", "--threads=1", "-static", "-e", "_start")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def section(elf, name):
    entries = [s for s in elf.sections if s["name"] == name]
    require(len(entries) == 1, f"expected one {name} section, got {len(entries)}")
    return entries[0]


def dynamic_flags(elf):
    needed = []
    pie = False
    for dyn in (s for s in elf.sections if s["type"] == 6):
        strings = elf.sections[dyn["link"]]
        for off in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]):
            tag, value = elf.u("qQ", off)
            if tag == 1:
                needed.append(elf.cstr(strings["offset"] + value))
            if tag == 0x6ffffffb:
                pie = bool(value & 0x08000000)
    return needed, pie


def assemble(work, source):
    path = work / "template.o"
    subprocess.run(["as", "--64", "-o", path], input=source, text=True, check=True)
    return path.read_bytes()


def static_image(path, layout):
    elf = Elf(path.read_bytes())
    require((elf.is64, elf.e, elf.type, elf.machine) == (True, "<", 2, 62), "expected a static x86-64 ET_EXEC")
    require(all(p["type"] not in (2, 3) for p in elf.segments), "unexpected PT_DYNAMIC or PT_INTERP")
    checks = Checker(elf)
    checks.structure()
    checks.segments()
    checks.symbols()
    require(not checks.problems, checks.problems)

    text, data = section(elf, ".text"), section(elf, ".data")
    require((text["type"], text["flags"], data["type"], data["flags"]) == (1, 6, 1, 3), "wrong section type or flags")
    require(layout is None or (text["addr"], data["addr"]) == layout, "requested VMAs were not honored")
    loads = [p for p in elf.segments if p["type"] == 1 and p["memsz"]]
    last_page_end = 0
    for p in loads:
        end = p["vaddr"] + p["memsz"]
        require((p["offset"] - p["vaddr"]) % 4096 == 0 and end <= 1 << 64, "invalid load geometry")
        require(p["vaddr"] // 4096 >= last_page_end, "load mappings overlap at page granularity")
        last_page_end = (end + 4095) // 4096
    for s, flags in ((text, 5), (data, 6)):
        load = checks.load_of(s)
        require(load is not None and load["flags"] == flags, f"wrong load permissions for {s['name']}")
    return elf, text, data


def kani_environment(env=None):
    # Kani 0.68 expands assert! with a trailing semicolon in const expressions.
    # Keep that warning visible in crates with warnings = "deny".
    env = dict(os.environ if env is None else env)
    flag = "--force-warn=semicolon-in-expressions-from-non-local-macros"
    key, separator = ("CARGO_ENCODED_RUSTFLAGS", "\x1f") if "CARGO_ENCODED_RUSTFLAGS" in env else ("RUSTFLAGS", " ")
    existing = env.get(key, "")
    if flag not in existing.split(separator):
        env[key] = separator.join(filter(None, (existing, flag)))
    return env


def check_named_covers(report, count, covers):
    verification = report["verification_results"]
    summary = verification["summary"]
    results = verification["results"]
    names = {result["harness_id"] for result in results}
    require(summary["status"] == "completed" and summary["failed"] == 0
            and summary["total_harnesses"] == summary["executed"] == summary["successful"] == count
            and len(names) == len(results) == count
            and all(result["status"] == "Success" and result["checks"] for result in results),
            "incomplete Kani result export")
    satisfied = [check["description"] for result in results for check in result["checks"]
                 if check["category"] == "cover" and check["status"] == "Satisfied"]
    for cover in covers:
        require(any(cover in description for description in satisfied),
                f"Kani did not establish reachability for {cover}")


def verify_policy_harnesses(harnesses, covers, package="bald-args-state", target="--tests", extra_args=(),
                            cbmc_args=(), env=None, jobs=None):
    args = ["cargo", "kani", *extra_args, target, "-p", package]
    for harness in harnesses:
        args.extend(("--harness", harness))
    if cbmc_args or jobs:
        args.extend(("-Z", "unstable-options"))
    with TemporaryDirectory() if jobs else nullcontext() as directory:
        if jobs:
            # Kani requires terse output for parallel checks. The JSON export
            # retains the individual witness descriptions omitted from stdout.
            path = Path(directory) / "results.json"
            args.extend(("--jobs", str(jobs), "--output-format=terse", "--export-json", str(path)))
        if cbmc_args:
            args.extend(("--cbmc-args", *cbmc_args))
        proof = subprocess.run(args, cwd=Path(__file__).resolve().parents[1], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, env=kani_environment(env))
        print(proof.stdout, end="", flush=True)
        proof.check_returncode()
        if jobs:
            require(path.is_file(), "missing Kani result export")
            report = json.loads(path.read_text())
    # Kani 0.68 can print a success summary from a partial CBMC result after resource exhaustion.
    summary = re.search(r"Complete - (\d+) successfully verified harnesses, 0 failures, (\d+) total", proof.stdout)
    require("out of memory" not in proof.stdout.lower() and summary and int(summary[1]) > 0
            and summary[1] == summary[2] and (not harnesses or int(summary[1]) == len(harnesses)),
            "incomplete Kani verification")
    if jobs:
        return check_named_covers(report, int(summary[1]), covers)
    for cover in covers:
        require(any(cover in check and "Status: SATISFIED" in check for check in proof.stdout.split("\nCheck ")),
                f"Kani did not establish reachability for {cover}")


def verify_output_conflict_harnesses(env=None, *, parallel=False):
    covers = ("partial && pie && filter && auxiliary", "truncated && limit == 2", "limit == needed && needed == 6",
              "!linking && !has_input", "linking && symbols", "missing && count == 1",
              "early rejection preserves four complete lines", "final kind resolution preserves three complete lines",
              "a symbol-only input terminates a short version request", "Wasm owns a long version on an address error",
              "a declined probe returns the pending native banner", "forced native retains a continuing version",
              "library and script records still terminate", "a final native path resumes the link")
    verify_policy_harnesses((), covers, package="bald-args-native", jobs=4 if parallel else None,
                            env=dict(os.environ if env is None else env, CARGO_BUILD_JOBS="2" if parallel else "1"),
                            extra_args=("-Z", "stubbing", "-Z", "restrict-vtable", "--solver", "minisat"),
                            cbmc_args=("--arrays-uf-never", "--no-sat-preprocessor", "--object-bits", "12"))


def verify_loader_string_harnesses(env=None, *, parallel=False):
    # As for the output conflicts, compile at most two test binaries at a time.
    env = dict(os.environ if env is None else env, CARGO_BUILD_JOBS="2" if parallel else "1")
    covers = ("GNU duplicate names", "GNU distinct names", "LLD duplicate names", "LLD distinct names")
    verify_policy_harnesses((), covers,
                            package="bald-layout-dyn-strings", env=env, jobs=4 if parallel else None,
                            extra_args=("-Z", "stubbing", "-Z", "restrict-vtable", "--solver", "minisat"),
                            cbmc_args=("--arrays-uf-never", "--no-sat-preprocessor", "--object-bits", "10"))


def build_linker(package="bald-elf"):
    root = Path(__file__).resolve().parents[1]
    build = subprocess.run(["cargo", "build", "--locked", "--no-default-features", "-p", package,
                            "--message-format=json-render-diagnostics"], cwd=root, stdout=subprocess.PIPE,
                           text=True, check=True)
    for line in build.stdout.splitlines():
        artifact = json.loads(line)
        if (artifact["reason"] == "compiler-artifact" and artifact["target"]["name"] == package
                and artifact.get("executable")):
            return Path(artifact["executable"])
    raise RuntimeError(f"Cargo did not report a {package} executable")
