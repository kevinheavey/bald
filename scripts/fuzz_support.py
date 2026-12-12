"""Shared process and file primitives for semantic fuzzers."""

from __future__ import annotations

import hashlib
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path


def make_runner(
    finding_error: type[Exception],
    harness_error: type[Exception],
    *,
    default_timeout: float,
):
    """Build a runner that classifies candidate failures as fuzz findings."""

    def run(
        command,
        *,
        cwd,
        candidate: bool = False,
        timeout: float = default_timeout,
        env: dict[str, str] | None = None,
    ):
        child_env = None
        if candidate or env:
            child_env = dict(os.environ, **(env or {}))
            if candidate:
                child_env["BALD_CACHE"] = "0"
        try:
            return subprocess.run(
                [str(part) for part in command],
                cwd=cwd,
                env=child_env,
                capture_output=True,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired as exc:
            error = finding_error if candidate else harness_error
            rendered = " ".join(str(part) for part in command)
            raise error(f"hang: {rendered}") from exc

    return run


def make_success_checker(
    finding_error: type[Exception],
    harness_error: type[Exception],
    *,
    default_candidate: bool = False,
    stderr_limit: int = 2000,
):
    """Build the common return-code checker with fuzzer error classification."""

    def require_success(result, what, *, candidate: bool = default_candidate):
        if result.returncode == 0:
            return
        error = finding_error if candidate else harness_error
        stderr = result.stderr.decode("utf-8", "replace")[-stderr_limit:]
        raise error(f"{what} failed ({result.returncode}):\n{stderr}")

    return require_success


def make_argument_parser(
    default_bald: Path,
    usage: str | None,
    *,
    reject_extra: bool = True,
):
    """Build the common ``[seconds] [seed] [--bald PATH]`` parser."""

    def parse_args(argv):
        budget = 60.0
        seed = 0
        bald = default_bald
        positional = []
        index = 1
        while index < len(argv):
            if argv[index] == "--bald":
                index += 1
                if index == len(argv):
                    raise SystemExit("--bald requires a path")
                bald = Path(argv[index]).resolve()
            else:
                positional.append(argv[index])
            index += 1
        if positional:
            budget = float(positional[0])
        if len(positional) > 1:
            seed = int(positional[1])
        if reject_extra and len(positional) > 2:
            raise SystemExit(usage)
        return budget, seed, bald

    return parse_args


def make_assembler(run, require_success, compiler="cc"):
    """Bind the common write/assemble/check sequence to a fuzzer's policy."""

    def assemble(case, stem, source):
        write_text(case / f"{stem}.s", source)
        result = run([compiler, "-c", "-o", f"{stem}.o", f"{stem}.s"], cwd=case)
        require_success(result, f"assembling {stem}")

    return assemble


def make_executor(run, finding_error, harness_error):
    """Bind the semantic fuzzers' expected-exit-code oracle."""

    def execute(path, case, expected, *, candidate: bool = False):
        result = run([path], cwd=case, candidate=candidate)
        if result.returncode == expected:
            return
        error = finding_error if candidate else harness_error
        if result.returncode < 0:
            detail = f"signal {-result.returncode}"
        else:
            detail = f"exit {result.returncode}"
        raise error(f"{Path(path).name} returned {detail}, expected {expected}")

    return execute


def make_partial_linker(run, require_success):
    """Bind the shared relocatable-link subprocess policy."""

    def partial_link(linker, output, inputs, case, *, candidate: bool = False):
        arguments = ["-r", "--build-id=none"]
        if candidate:
            arguments.append("--no-fork")
        result = run(
            [linker, *arguments, "-o", output, *inputs],
            cwd=case,
            candidate=candidate,
        )
        require_success(result, f"building {output}", candidate=candidate)

    return partial_link


def available_arches(arches):
    """Names of the ``arches`` whose compiler, linker, and runner are installed."""
    found = []
    for name, spec in arches.items():
        if not shutil.which(spec["cc"]) or not shutil.which(spec["ld"]):
            continue
        if spec["run"] and not shutil.which(spec["run"][0]):
            continue
        found.append(name)
    return found


def linker_driver_directory(case: Path, linker, name: str) -> Path:
    """A `-B` directory holding ``linker`` as `ld.bfd`, for `-fuse-ld=bfd`.

    That name gives Bald GNU ld's behaviour; as plain `ld` it would be LLD's.
    """
    directory = case / f"driver-{name}"
    directory.mkdir(exist_ok=True)
    link = directory / "ld.bfd"
    if not link.exists():
        target = Path(linker)
        link.symlink_to(target if target.is_absolute() else shutil.which(linker))
    return directory


def semantic_tools_available(name: str, bald: Path, tools) -> bool:
    """Check the tools, linker, and host needed by an x86-64 semantic oracle."""
    missing = [tool for tool in tools if not shutil.which(tool)]
    if missing:
        print(f"skipping {name} fuzzing: missing " + ", ".join(missing))
        return False
    if not bald.exists():
        raise SystemExit(f"build the release binary first ({bald} missing)")
    if os.uname().machine not in ("x86_64", "amd64"):
        print(f"skipping {name} fuzzing: x86-64 execution oracle required")
        return False
    return True


@contextmanager
def semantic_workspace(prefix):
    work = Path(tempfile.mkdtemp(prefix=prefix))
    failures = work / "failures"
    failures.mkdir()
    try:
        yield work, failures
    finally:
        if failures.exists() and not any(failures.iterdir()):
            shutil.rmtree(work, ignore_errors=True)


def semantic_seeds(budget, seed, completed):
    """Keep drawing seeds until a case has completed and the budget expires."""
    rng = random.Random(seed)
    started = time.monotonic()
    while completed() == 0 or time.monotonic() - started < budget:
        case_seed = rng.getrandbits(64)
        yield case_seed, random.Random(case_seed)


def run_cases(prefix, budget, seed, fuzz_one, finding_error, harness_error):
    """Run ``fuzz_one(case, rng)`` in fresh case directories until ``budget``.

    At least one case runs. A failing case is moved under the work
    directory's failures/ and reported on stderr; the work directory is
    removed only when nothing failed. Returns ``(status, cases)``: status is
    2 for a harness error, 1 for a finding, and 0 when every case passed.
    """
    run_case = make_case_runner(finding_error, harness_error)
    cases = 0
    with semantic_workspace(prefix) as (work, failures):
        for case_seed, case_rng in semantic_seeds(budget, seed, lambda: cases):
            case = work / f"case-{cases:06d}"
            case.mkdir()
            status = run_case(case, failures, case_seed, cases, lambda: fuzz_one(case, case_rng))
            if status:
                return status, cases
            cases += 1
            shutil.rmtree(case)
    return 0, cases


def add_coverage(covered, record_path):
    """Add a case record's reached coverage states to ``covered``; return the record."""
    record = json.loads(Path(record_path).read_text(encoding="utf-8"))
    for state, reached in record["coverage"].items():
        covered[state] = covered.get(state, 0) + int(reached)
    return record


def coverage_summary(covered) -> str:
    return ", ".join(f"{state} {count}" for state, count in sorted(covered.items()))


def write_text(path, contents) -> None:
    Path(path).write_text(contents, encoding="utf-8")


def sectioned_arrays(chunks, *, used=False):
    """Render initialized C arrays with the sections and alignment the model chose."""
    lines = []
    for chunk in chunks:
        attributes = f'section("{chunk["section"]}"), aligned({chunk["align"]})'
        if used:
            attributes += ", used"
        values = ", ".join(str(value) for value in chunk["values"])
        lines.append(
            f'__attribute__(({attributes})) '
            f'int {chunk["name"]}[{len(chunk["values"])}] = {{ {values} }};'
        )
    return "\n".join(lines) + "\n"


def run_crash_command(command, *, cleanup=(), cwd=None, encoded_signals=True):
    """Run a mutation case and classify it, cleaning scratch files on every exit."""
    try:
        result = subprocess.run(command, capture_output=True, timeout=10, cwd=cwd)
        return_code, stderr = result.returncode, result.stderr
    except subprocess.TimeoutExpired as exc:
        return "HANG", exc.stderr or b""
    finally:
        for path in cleanup:
            try:
                os.unlink(path)
            except OSError:
                pass
    if return_code == 101 or b"panicked" in stderr:
        return "PANIC", stderr
    if return_code < 0:
        return f"SIGNAL{-return_code}", stderr
    if os.name == "nt" and return_code >= 0xC0000000:
        return f"EXCEPTION{return_code:#x}", stderr
    if encoded_signals and return_code > 128:
        return f"SIGNAL{return_code - 128}", stderr
    return None, stderr


def mutate_bytes(data, structured, *, min_size=64, cutoffs=(0.30, 0.45, 0.55),
                 max_flips=12, max_zero=128):
    """Shared byte-noise distribution; the remaining arm is format-specific."""
    b = bytearray(data)
    if len(b) < min_size:
        return bytes(b)
    r = random.random()
    if r < cutoffs[0]:
        for _ in range(random.randint(1, max_flips)):
            b[random.randrange(len(b))] = random.randrange(256)
    elif r < cutoffs[1]:
        b = b[:random.randrange(1, len(b))]
    elif r < cutoffs[2]:
        i = random.randrange(len(b)); j = min(len(b), i + random.randrange(1, max_zero))
        for k in range(i, j):
            b[k] = 0
    else:
        structured(b)
    return bytes(b)


def run_mutation(work, seen, command, data, *, suffix=".o", cwd=None, encoded_signals=True, key_bytes=80):
    """Run one case. Retain its inputs and exact invocation only on a new finding."""
    output = os.path.join(work, "out.exe" if suffix in (".obj", ".lib") else "out.bin")
    with tempfile.NamedTemporaryFile(suffix=suffix, delete=False, dir=work) as source:
        source.write(data)
    args = [arg.replace("@IN@", source.name) if arg != "@OUT@" else output for arg in command]
    verdict, err = run_crash_command(args, cleanup=(source.name, output), cwd=cwd,
                                     encoded_signals=encoded_signals)
    if not verdict:
        return
    directory = Path(work, "crashes")
    directory.mkdir(exist_ok=True)
    diagnostic = err.replace(os.fsencode(source.name), b"@IN@")
    digest = record_crash(seen, verdict, diagnostic, data=data, directory=directory,
                          key_bytes=key_bytes, mode=tuple(command), suffix=suffix)
    if digest is None:
        return
    stem = directory / f"{verdict}_{digest}"
    saved = str(stem.with_suffix(suffix))
    replay = [arg.replace(source.name, saved) for arg in args]
    stem.with_suffix(".stderr").write_bytes(err)
    script = stem.with_suffix(".py")
    script.write_text(f"import subprocess\nraise SystemExit(subprocess.call({replay!r}, "
                      f"cwd={str(cwd or os.getcwd())!r}, timeout=10))\n", encoding="utf-8")
    print(f"{verdict}: replay with python {script}\n     {err[:120]!r}")


def run_mutations(seeds, mutate, bald, modes, work, budget, *, good=None, key_bytes=80):
    """Drive object mutators, keeping companion files available for replay."""
    names = list(seeds)
    seen = {}
    deadline = time.monotonic() + budget
    cases = 0
    while time.monotonic() < deadline:
        data = mutate(seeds[random.choice(names)])
        mode = [good if arg == "@GOOD@" else arg for arg in random.choice(modes)]
        run_mutation(work, seen, [bald, "--no-fork", "-o", "@OUT@", *mode], data, key_bytes=key_bytes)
        cases += 1
    return finish_mutations(cases, seen, work)


def preserve_failure(case, failures, case_seed, cases, error, *, kind=None, mode=None, harness=False):
    """Preserve a semantic case with its seed and original classification."""
    seed_label = str(case_seed) if mode is None else f"{case_seed}-{mode}"
    case_label = f"seed {case_seed}" if mode is None else f"seed {case_seed}, mode {mode}"
    if harness:
        tag = f"harness-{kind}" if kind else "harness"
        target = failures / f"{tag}-{seed_label}"
        message = f"harness error at case {cases}, {case_label}: {error}"
    else:
        digest = hashlib.sha1(str(error).encode()).hexdigest()[:12]
        target = failures / f"{kind or 'finding'}-{seed_label}-{digest}"
        label = f"{kind} finding" if kind else "finding"
        message = f"[{cases}] {label}, {case_label}: {error}"
    os.replace(case, target)
    print(message, file=sys.stderr)
    print(f"preserved at {target}", file=sys.stderr)
    return 2 if harness else 1


def make_case_runner(finding_error, harness_error):
    """Bind semantic case preservation to a harness's exception types."""
    def run_case(case, failures, seed, index, execute, *, kind=None, mode=None):
        try:
            execute()
        except harness_error as error:
            return preserve_failure(case, failures, seed, index, error, kind=kind, mode=mode, harness=True)
        except finding_error as error:
            return preserve_failure(case, failures, seed, index, error, kind=kind, mode=mode)
        return 0
    return run_case


def mutation_settings(bald, argv):
    """Parse the byte-fuzzer budget and seed, checking the candidate exists."""
    budget = float(argv[1]) if len(argv) > 1 else 60.0
    random.seed(int(argv[2]) if len(argv) > 2 else 0)
    if not os.path.exists(bald):
        raise SystemExit(f"build the release binary first ({bald} missing)")
    return budget


def record_crash(seen, verdict, stderr, *, data=None, directory=None, key_bytes=80,
                 mode=(), suffix=".bin"):
    """Deduplicate a crash diagnostic and optionally retain its reproducer."""
    if not verdict:
        return None
    # Timeouts and silent signals have no reliable diagnostic fingerprint.
    fingerprint = hashlib.sha256(data).digest() if data is not None and (verdict == "HANG" or not stderr) else stderr[:key_bytes]
    key = (verdict, mode, suffix, fingerprint)
    if key in seen:
        return None
    digest = hashlib.sha256(repr(key).encode()).hexdigest()[:16]
    seen[key] = digest
    if directory is not None:
        Path(directory, f"{verdict}_{digest}{suffix}").write_bytes(data)
    return digest


def finish_mutations(cases, seen, work):
    print(f"\n{cases} runs, {len(seen)} findings" + (" — clean" if not seen else ""))
    if seen:
        print(f"preserved at {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    return 0


def run_covered_cases(prefix, budget, seed, action, finding_error, harness_error, record_name):
    """Collect reached coverage after each successful semantic case."""
    covered = {}

    def fuzz_one(case, rng):
        action(case, rng)
        add_coverage(covered, case / record_name)

    status, cases = run_cases(prefix, budget, seed, fuzz_one, finding_error, harness_error)
    return status, cases, covered


def run_gc_cases(label, prefix, budget, seed, bald, action, finding_error, harness_error):
    """Run semantic symbol cases and report the ordinary/GC split."""
    if not semantic_tools_available(label, bald, ("cc", "ar", "ld", "readelf")):
        return 0
    gc_cases = 0

    def fuzz_one(case, rng):
        nonlocal gc_cases
        action(case, bald, rng)
        manifest = json.loads((case / "manifest.json").read_text(encoding="utf-8"))
        gc_cases += int(manifest["gc_sections"])

    status, cases = run_cases(prefix, budget, seed, fuzz_one, finding_error, harness_error)
    if status:
        return status
    print(f"{cases} {label} cases "
          f"({gc_cases} gc-sections, {cases - gc_cases} ordinary) — clean")
    return 0
