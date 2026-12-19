#!/usr/bin/env -S uv run --managed-python --script
"""Capture and replay native Linux ELF links from LLVM's MultiSource suite."""

from __future__ import annotations

import argparse
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import hashlib
import json
import os
import platform
import shlex
import shutil
import statistics
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

import bench_env
import bench_exec
import bench_host
import bench_manifest
import bench_stats
from reference_lld import reference_lld


LLVM_REVISION = "2919e55176a572ee085cb46b291c47b7092c363e"  # llvmorg-23.1.1
SCHEMA = "bald.llvm-multisource.v1"
HOST_ROOTS = {"lib", "lib32", "lib64", "usr"}
SUPPORT_FILES = (
    "lit.cfg", "lit.site.cfg", "litsupport",
    "tools/HashProgramOutput.sh", "tools/fpcmp-target", "tools/timeit-target",
)
RELEASE_LICENSES = {
    "MultiSource/Applications/minisat": "LICENSE",
    "MultiSource/Applications/sqlite3": "copyright-release.html",
    "MultiSource/Benchmarks/TSVC": "LICENSE.TXT",
}


def executable(name: str) -> Path:
    path = shutil.which(name)
    if path is None:
        raise ValueError(f"executable not found: {name}")
    return Path(path).absolute()


def version(path: Path) -> str:
    return subprocess.check_output([path, "--version"], text=True).splitlines()[0]


def reference_linker(name: str | None) -> Path:
    return executable(name) if name else Path(reference_lld("ld.lld"))


def elf_driver(path: Path, directory: Path) -> Path:
    if path.name == "ld.lld":
        return path
    directory.mkdir(parents=True, exist_ok=True)
    driver = directory / "ld.lld"
    driver.symlink_to(path)
    return driver


def write_json(path: Path, value: object) -> None:
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        temporary = Path(stream.name)
    temporary.replace(path)


def capture_link(build: Path, reference: str, command: list[str]) -> None:
    """Ninja's linker launcher, called once for each final executable link."""
    output = Path(command[command.index("-o") + 1])
    relative = output.absolute().relative_to(build)
    environment = os.environ.copy()
    environment.pop("LLD_REPRODUCE", None)
    if relative.parts[0] == "MultiSource":
        archive = build / "captures" / relative.with_suffix(relative.suffix + ".tar")
        archive.parent.mkdir(parents=True, exist_ok=True)
        archive.unlink(missing_ok=True)
        environment["LLD_REPRODUCE"] = str(archive)
    os.execvpe(command[0], [*command, f"--ld-path={reference}"], environment)


def selected(name: str, patterns: list[str]) -> bool:
    return not patterns or any(fnmatch.fnmatchcase(name, pattern) for pattern in patterns)


def select_targets(names: Iterable[str], patterns: list[str]) -> list[str]:
    targets = sorted(name for name in names if selected(name, patterns))
    missing = [pattern for pattern in patterns if not any(fnmatch.fnmatchcase(name, pattern) for name in targets)]
    if not targets or missing:
        raise ValueError(f"no workloads match: {', '.join(missing) or '(all)'}")
    return targets


def portable_lit_config(path: Path) -> None:
    # The hash module can use the host's strip. The build machine's absolute
    # LLVM installation path is not part of the test runtime.
    config = path.read_text().splitlines()
    path.write_text("\n".join(
        'config.strip_tool = "strip"' if line.startswith("config.strip_tool = ") else line
        for line in config
    ) + "\n")


def copy_support(build: Path, runtime: Path, outputs: set[Path], targets: list[Path]) -> None:
    for name in SUPPORT_FILES:
        source, destination = build / name, runtime / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, destination, ignore=shutil.ignore_patterns("__pycache__"))
        else:
            shutil.copy2(source, destination)
    portable_lit_config(runtime / "lit.site.cfg")

    # Upstream copies data into the build tree with TEST_SUITE_COPY_DATA=ON.
    # Walk only directories containing a selected test, preserving their data
    # subdirectories and lit configs. Executables are produced by replay.
    for target in targets:
        for parent in target.parents:
            config = build / parent / "lit.local.cfg"
            if config.is_file():
                destination = runtime / parent / config.name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(config, destination)

    tests = {target.with_suffix(target.suffix + ".test") for target in targets}
    for directory in sorted({target.parent for target in targets}):
        for root, dirs, files in os.walk(build / directory):
            dirs[:] = [name for name in dirs if name not in {"CMakeFiles", "Output"}]
            for name in files:
                source = Path(root) / name
                relative = source.relative_to(build)
                if relative in outputs or (name.endswith(".test") and relative not in tests):
                    continue
                if name in {"cmake_install.cmake", "CTestTestfile.cmake"} or name.endswith(".size"):
                    continue
                if source.is_symlink():
                    raise ValueError(f"unexpected symlink in test data: {relative}")
                destination = runtime / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(source, destination)


def capture_inputs(
    archive: Path, build: Path, source_tree: Path, inputs: Path, host_inputs: dict[str, str],
) -> tuple[list[str], list[str]]:
    """Merge LLD's relocated input trees without publishing host libraries."""
    root = archive.stem
    paths = []
    with tarfile.open(archive) as bundle:
        response = bundle.extractfile(f"{root}/response.txt")
        if response is None:
            raise ValueError(f"{archive}: no LLD response file")
        arguments = shlex.split(response.read().decode())
        if arguments[:2] != ["--chroot", "."] or arguments.count("-o") != 1:
            raise ValueError(f"{archive}: unexpected LLD response file")
        output = arguments.index("-o")
        del arguments[output:output + 2]

        for member in bundle:
            relative = Path(member.name).relative_to(root)
            if relative in {Path("response.txt"), Path("version.txt")}:
                continue
            if relative.is_absolute() or ".." in relative.parts or not member.isfile():
                raise ValueError(f"{archive}: unexpected member {member.name}")
            original = Path("/") / relative
            paths.append(relative.as_posix())
            source = bundle.extractfile(member)
            assert source is not None
            if original.is_relative_to(build) or original.is_relative_to(source_tree):
                original = inputs / relative
                original.parent.mkdir(parents=True, exist_ok=True)
                if original.exists():
                    if bench_manifest.sha256(original) != hashlib.file_digest(source, "sha256").hexdigest():
                        raise ValueError(f"{archive}: input disagrees between captures: {relative}")
                else:
                    with original.open("wb") as destination:
                        shutil.copyfileobj(source, destination)
            elif relative.parts[0] in HOST_ROOTS and original.is_file():
                digest = hashlib.file_digest(source, "sha256").hexdigest()
                if (bench_manifest.sha256(original) != digest
                        or host_inputs.setdefault(relative.as_posix(), digest) != digest):
                    raise ValueError(f"{archive}: host input changed: {original}")
            else:
                raise ValueError(f"{archive}: input outside build and host toolchain: {original}")
    return arguments, sorted(paths)


def prepare(args: argparse.Namespace) -> None:
    if sys.platform != "linux":
        raise ValueError("MultiSource captures currently support native Linux ELF")
    source = args.source.resolve(strict=True)
    revision = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if revision != LLVM_REVISION:
        raise ValueError(f"check out llvm-test-suite at {LLVM_REVISION} (found {revision})")
    if subprocess.check_output(["git", "-C", source, "status", "--porcelain"], text=True):
        raise ValueError("llvm-test-suite source tree must be clean")
    build, corpus = args.build.resolve(), args.corpus.resolve()
    if build.exists() or corpus.exists() or build.is_relative_to(corpus) or corpus.is_relative_to(build):
        raise ValueError("--build and --corpus must be new, separate directories")
    reference = reference_linker(args.reference)
    clang, clangxx = map(executable, (args.clang, args.clangxx))
    driver = elf_driver(reference, build / "capture-linker")
    subtree = "MultiSource/Applications" if args.applications else "MultiSource"
    launcher = ";".join(map(str, (sys.executable, Path(__file__).resolve(), "_capture", build, driver)))
    environment = os.environ.copy()
    for name in ("CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS", "CMAKE_TOOLCHAIN_FILE"):
        environment.pop(name, None)
    subprocess.run(
        [
            "cmake", "-S", source, "-B", build, "-G", "Ninja",
            f"-DCMAKE_C_COMPILER={clang}", f"-DCMAKE_CXX_COMPILER={clangxx}",
            f"-DCMAKE_C_LINKER_LAUNCHER={launcher}", f"-DCMAKE_CXX_LINKER_LAUNCHER={launcher}",
            "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_SKIP_RPATH=ON",
            f"-DTEST_SUITE_SUBDIRS={subtree}", "-DTEST_SUITE_COPY_DATA=ON",
            "-DTEST_SUITE_COLLECT_COMPILE_TIME=OFF", "-DTEST_SUITE_COLLECT_CODE_SIZE=OFF",
        ],
        env=environment, check=True,
    )
    if args.applications:
        # Configuring the subdirectory directly bypasses the parent's COPY.
        shutil.copy2(source / "MultiSource/lit.local.cfg", build / "MultiSource")
    outputs = {
        test.relative_to(build).with_suffix("")
        for test in (build / "MultiSource").rglob("*.test")
    }
    if args.applications and len(outputs) != 25:
        raise ValueError(f"expected 25 LLVM applications, found {len(outputs)}")
    patterns = [f"{directory}/*" for directory in RELEASE_LICENSES] if args.release_set else args.test
    targets = [Path(name) for name in select_targets((path.as_posix() for path in outputs), patterns)]
    subprocess.run(
        ["cmake", "--build", build, "--parallel", str(args.jobs), "--target", *targets],
        env=environment, check=True,
    )
    corpus.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=corpus.parent) as temporary:
        staged = Path(temporary) / "corpus"
        runtime = staged / "runtime"
        copy_support(build, runtime, outputs, targets)
        notices = staged / "licenses" / "llvm-test-suite"
        notices.mkdir(parents=True)
        shutil.copy2(source / "LICENSE.TXT", notices)
        for directory, filename in RELEASE_LICENSES.items():
            if any(target.is_relative_to(directory) for target in targets):
                destination = notices / directory / filename
                destination.parent.mkdir(parents=True)
                shutil.copy2(source / directory / filename, destination)
        host_inputs: dict[str, str] = {}
        workloads = {}
        for target in targets:
            archive = build / "captures" / target.with_suffix(target.suffix + ".tar")
            arguments, inputs = capture_inputs(archive, build, source, staged / "inputs", host_inputs)
            if args.applications:
                # LLD expands --hash-style=gnu and captures Ninja's depfile.
                # Use the compiler spelling and omit the build-only side file
                # before replay, so both linkers and the validator see the same flags.
                if "--hash-style" in arguments:
                    i = arguments.index("--hash-style")
                    arguments[i:i + 2] = ["--hash-style=" + arguments[i + 1]]
                if "--dependency-file" in arguments:
                    i = arguments.index("--dependency-file")
                    del arguments[i:i + 2]
            workloads[target.as_posix()] = {"arguments": arguments, "inputs": inputs}
        files = {
            path.relative_to(staged).as_posix(): bench_manifest.sha256(path)
            for path in sorted(staged.rglob("*")) if path.is_file()
        }
        write_json(staged / "corpus.json", {
            "schema": SCHEMA,
            "machine": platform.machine(),
            "llvm_revision": revision,
            "clang": version(clang),
            "clangxx": version(clangxx),
            "reference": version(driver),
            "release_set": args.release_set,
            "host_inputs": host_inputs,
            "files": files,
            "workloads": workloads,
        })
        staged.rename(corpus)
    print(f"captured {len(targets)} MultiSource links in {corpus}")


def materialize_inputs(corpus: Path, work: Path, manifest: dict, targets: list[str]) -> None:
    for name in sorted({name for target in targets for name in manifest["workloads"][target]["inputs"]}):
        relative = Path(name)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"invalid input path: {name}")
        if name in manifest["host_inputs"]:
            source = Path("/") / relative
            expected = manifest["host_inputs"][name]
        else:
            source = corpus / "inputs" / relative
            expected = manifest["files"][f"inputs/{name}"]
        if not source.is_file() or bench_manifest.sha256(source) != expected:
            raise ValueError(f"missing or changed input: {source}")
        destination = work / "inputs" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        # Linking sees the same relocated tree regardless of the corpus path.
        shutil.copy2(source, destination)


def link(
    linker: Path, arguments: list[str], output: Path, cwd: Path, environment: dict,
    timeout: int, threads: int,
) -> dict:
    output.parent.mkdir(parents=True, exist_ok=True)
    bench_exec.remove_output(output)
    # LLD's reproduction uses --chroot for absolute input paths. A relative
    # output stays in the replay tree with either linker.
    elapsed, code, drained, diagnostic = bench_exec.run(
        [str(linker), *arguments, f"--threads={threads}", "-o", os.path.relpath(output, cwd)],
        cwd=cwd, environment=environment, timeout=timeout,
    )
    is_elf = False
    if code == 0 and drained and output.is_file():
        with output.open("rb") as stream:
            is_elf = stream.read(4) == b"\x7fELF"
    return {
        "wall_ms": elapsed,
        "ok": is_elf,
        "exit_code": code,
        "stderr": diagnostic,
        "sha256": bench_manifest.sha256(output) if is_elf else None,
    }


def check_runtime(
    lit: Path, runtime: Path, names: list[str], report: Path,
    args: argparse.Namespace, environment: dict,
) -> dict[str, str]:
    if not names:
        return {}
    result = subprocess.run(
        [lit, "-v", "-j", str(args.jobs), "--timeout", str(args.timeout), "-o", report,
         *[runtime / f"{name}.test" for name in names]],
        env=environment, check=False,
    )
    if not report.is_file() or result.returncode not in {0, 1}:
        raise ValueError(f"lit did not write results: {report}")
    results = json.loads(report.read_text())["tests"]
    return {entry["name"].split(" :: ", 1)[-1].removesuffix(".test"): entry["code"]
            for entry in results}


def run(args: argparse.Namespace) -> None:
    corpus, work = args.corpus.resolve(strict=True), args.work.resolve()
    manifest = json.loads((corpus / "corpus.json").read_text())
    if (sys.platform != "linux" or manifest["schema"] != SCHEMA
            or manifest["machine"] != platform.machine()):
        raise ValueError("capture schema or native Linux architecture does not match")
    names = select_targets(manifest["workloads"], args.test)
    if work.is_relative_to(corpus) or corpus.is_relative_to(work):
        raise ValueError("--work and the corpus must be separate")
    for name, digest in manifest["files"].items():
        if name.startswith("runtime/") and bench_manifest.sha256(corpus / name) != digest:
            raise ValueError(f"changed runtime fixture: {name}")
    lit = executable(args.lit)
    binaries = {"bald": executable(args.bald), "reference": reference_linker(args.reference)}
    if args.runs:
        bench_host.assert_no_compilers()
    work.mkdir(parents=True)
    linkers = {arm: elf_driver(path, work / "drivers" / arm) for arm, path in binaries.items()}
    materialize_inputs(corpus, work, manifest, names)
    environment = bench_env.cold_link_environment()
    rows = {name: {"runtime": {}, "samples": []} for name in names}
    for arm, linker in linkers.items():
        runtime = work / arm
        shutil.copytree(corpus / "runtime", runtime)
        linked = []
        workers = min(args.jobs, len(names)) if args.runs == 0 else 1
        if workers <= 1:
            results = [
                link(linker, manifest["workloads"][name]["arguments"], runtime / name,
                     work / "inputs", environment, args.timeout, args.threads)
                for name in names
            ]
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                results = list(pool.map(
                    lambda name: link(linker, manifest["workloads"][name]["arguments"], runtime / name,
                                      work / "inputs", environment, args.timeout, args.threads),
                    names,
                ))
        for name, result in zip(names, results, strict=True):
            if result["ok"]:
                linked.append(name)
            rows[name]["runtime"][arm] = {"link": result, "lit": None}
        lit_results = check_runtime(lit, runtime, linked, work / f"{arm}.lit.json", args, environment)
        for name in linked:
            rows[name]["runtime"][arm]["lit"] = lit_results.get(name, "MISSING")

    output = work / "timed-output"
    for name, row in rows.items():
        if not all(result["lit"] == "PASS" for result in row["runtime"].values()):
            continue
        orders = bench_stats.balanced_arm_orders(tuple(linkers), args.runs, name) if args.runs else []
        for order in orders:
            sample = {}
            for arm in order:
                bench_host.assert_no_compilers()
                sample[arm] = link(
                    linkers[arm], manifest["workloads"][name]["arguments"], output,
                    work / "inputs", environment, args.timeout, args.threads,
                )
                bench_host.assert_no_compilers()
                if (sample[arm]["ok"]
                        and sample[arm]["sha256"] != row["runtime"][arm]["link"]["sha256"]):
                    sample[arm]["ok"] = False
                    sample[arm]["stderr"] += "\noutput differs from the executable that passed lit"
            row["samples"].append({"order": order, "links": sample})
        if row["samples"] and all(
            result["ok"] for sample in row["samples"] for result in sample["links"].values()
        ):
            row["median_ms"] = {
                arm: statistics.median(sample["links"][arm]["wall_ms"] for sample in row["samples"])
                for arm in linkers
            }
    bench_exec.remove_output(output)
    failed = [name for name, row in rows.items() if
              not all(result["lit"] == "PASS" for result in row["runtime"].values())
              or any(not result["ok"] for sample in row["samples"] for result in sample["links"].values())]
    report = work / "report.json"
    write_json(report, {
        "corpus_sha256": bench_manifest.sha256(corpus / "corpus.json"),
        "llvm_revision": manifest["llvm_revision"],
        "linkers": {arm: {
            "path": str(binaries[arm]),
            "sha256": bench_manifest.sha256(path),
            "version": version(path),
        } for arm, path in linkers.items()},
        "runs": args.runs,
        "threads": args.threads,
        "host": bench_manifest.linux_host_controls(),
        "failed": failed,
        "workloads": rows,
    })
    print(f"{len(names) - len(failed)}/{len(names)} passed, report: {report}")
    if failed:
        raise SystemExit(1)


def main() -> None:
    if sys.argv[1:2] == ["_capture"]:
        capture_link(Path(sys.argv[2]), sys.argv[3], sys.argv[4:])
        return
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    capture = commands.add_parser("prepare", help="compile once and capture LLD reproductions")
    capture.add_argument("--source", type=Path, required=True)
    capture.add_argument("--build", type=Path, required=True)
    capture.add_argument("--clang", default="clang")
    capture.add_argument("--clangxx", default="clang++")
    capture.add_argument("--reference", help="override the pinned Rust toolchain's ld.lld")
    capture.add_argument("--applications", action="store_true",
                         help="configure only MultiSource/Applications for a sparse source checkout")
    capture.add_argument("--release-set", action="store_true",
                         help="capture the workloads with audited redistribution notices")
    capture.set_defaults(action=prepare)
    replay = commands.add_parser("run", help="replay, run upstream lit checks, and time direct links")
    replay.add_argument("--work", type=Path, required=True)
    replay.add_argument("--bald", required=True, help="Bald binary, invoked as ld.lld")
    replay.add_argument("--reference", help="override the pinned Rust toolchain's ld.lld")
    replay.add_argument("--lit", default="lit")
    replay.add_argument("--runs", type=int, default=0, help="paired timing rounds after lit validation")
    replay.add_argument("--timeout", type=int, default=120)
    replay.add_argument("--threads", type=int, default=1, help="matched linker thread limit")
    replay.set_defaults(action=run)
    for command in (capture, replay):
        command.add_argument("--corpus", type=Path, required=True)
        command.add_argument("--test", action="append", default=[], help="target path or glob (repeatable)")
        command.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    args = parser.parse_args()
    if (args.jobs < 1 or getattr(args, "runs", 0) < 0
            or getattr(args, "timeout", 1) < 1 or getattr(args, "threads", 1) < 1):
        parser.error("jobs, threads and timeout must be positive and runs must be nonnegative")
    if getattr(args, "release_set", False) and args.applications:
        parser.error("--release-set and --applications are mutually exclusive")
    if getattr(args, "release_set", False) and args.test:
        parser.error("--release-set and --test are mutually exclusive")
    try:
        args.action(args)
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
