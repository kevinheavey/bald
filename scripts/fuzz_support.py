"""Shared process and file primitives for the Python drivers."""

from __future__ import annotations

import hashlib
import os
import random
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import elf_verify
import macho_verify
import pe_verify


def run_crash_command(command, *, cleanup=(), cwd=None, encoded_signals=True):
    """Run a mutation case and classify it, cleaning scratch files on every exit."""
    verdict, stderr, _ = run_classified(command, cleanup=cleanup, cwd=cwd, encoded_signals=encoded_signals)
    return verdict, stderr


def run_classified(command, *, cleanup=(), cwd=None, encoded_signals=True, memory=None, env=None):
    """run_crash_command's verdict and diagnostic, plus the exit status (None on a hang).

    `memory` caps the address space (POSIX only), so an allocation a corrupt
    size drives fails, and aborts, as it would under Windows' commit limit
    instead of succeeding through overcommit."""
    limit = None
    if memory is not None and os.name == "posix":
        import resource

        def limit():
            resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
    try:
        result = subprocess.run(command, capture_output=True, timeout=10, cwd=cwd, preexec_fn=limit, env=env)
        return_code, stderr = result.returncode, result.stderr
    except subprocess.TimeoutExpired as exc:
        return "HANG", exc.stderr or b"", None
    finally:
        for path in cleanup:
            try:
                os.unlink(path)
            except OSError:
                pass
    if return_code == 101 or b"panicked" in stderr:
        return "PANIC", stderr, return_code
    if return_code < 0:
        return f"SIGNAL{-return_code}", stderr, return_code
    if os.name == "nt" and return_code >= 0xC0000000:
        return f"EXCEPTION{return_code:#x}", stderr, return_code
    if encoded_signals and return_code > 128:
        return f"SIGNAL{return_code - 128}", stderr, return_code
    return None, stderr, return_code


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


# Rules about bytes a linker copies or applies relocations to, and about symbol
# values: a damaged input breaks them in the output of GNU ld and LLD too.
INPUT_RULES = elf_verify.MOVED_SYMBOLS | {
    "eh-frame", "export-thread-local", "pdata-overlap", "pdata-range", "pdata-unwind",
}

# A PE input section with one of these names brings its own table, which GNU ld copies too.
INPUT_TABLES = {b".edata": "export-", b".idata": "import-"}


def output_problems(path, mutant=b""):
    """The rules a linked file breaks, as (rule, message), except INPUT_RULES
    and those of a table the mutated input itself may hold.

    A file in no known format breaks none: `--oformat=binary` has no rules."""
    tables = tuple(rules for name, rules in INPUT_TABLES.items() if name in mutant)
    for checker in (elf_verify, macho_verify, pe_verify):
        problems = checker.check(path)
        if problems is not None:
            return [(rule, message) for rule, message in problems
                    if rule not in INPUT_RULES and not rule.startswith(tables)
                    # An unallocated SHF_TLS section, at 0, stretches PT_TLS in
                    # GNU ld and LLD too.
                    and not (rule == "segment-in-file" and message.startswith("TLS#"))]
    return []


def run_mutation(work, seen, command, data, *, suffix=".o", cwd=None, encoded_signals=True, key_bytes=80):
    """Run one case. Retain its inputs and exact invocation only on a new finding.

    A link that succeeds must write an output that passes its format's verifier.
    Returns whether the link succeeded, so drivers can report how many mutants
    get past input rejection."""
    output = os.path.join(work, "out.exe" if suffix in (".obj", ".lib") else "out.bin")
    with tempfile.NamedTemporaryFile(suffix=suffix, delete=False, dir=work) as source:
        source.write(data)
    args = [arg.replace("@IN@", source.name) if arg != "@OUT@" else output for arg in command]
    try:
        verdict, err, status = run_classified(args, cleanup=(source.name,), cwd=cwd,
                                              encoded_signals=encoded_signals)
        if not verdict and status == 0 and os.path.isfile(output):
            if problems := output_problems(output, data):
                verdict = "MALFORMED"
                err = "\n".join(f"[{rule}] {message}" for rule, message in problems).encode()
    finally:
        try:
            os.unlink(output)
        except OSError:
            pass
    if not verdict:
        return status == 0
    directory = Path(work, "crashes")
    directory.mkdir(exist_ok=True)
    diagnostic = err.replace(os.fsencode(source.name), b"@IN@")
    digest = record_crash(seen, verdict, diagnostic, data=data, directory=directory,
                          key_bytes=key_bytes, mode=tuple(command), suffix=suffix)
    if digest is None:
        return False
    stem = directory / f"{verdict}_{digest}"
    saved = str(stem.with_suffix(suffix))
    replay = [arg.replace(source.name, saved) for arg in args]
    stem.with_suffix(".stderr").write_bytes(err)
    script = stem.with_suffix(".py")
    script.write_text(f"import subprocess\nraise SystemExit(subprocess.call({replay!r}, "
                      f"cwd={str(cwd or os.getcwd())!r}, timeout=10))\n", encoding="utf-8")
    print(f"{verdict}: replay with python {script}\n     {err[:120]!r}")
    return False


def run_directory_case(seen, command, case, crashes, data, *, mode=(), memory=None, env=None, key_bytes=80,
                       accepted=None):
    """Run `command` in directory `case`, whose files a driver has prepared
    (a mutant beside the files it must sit with, under the names the link
    finds them by). On a new finding, keep a copy of the directory with the
    diagnostic and a replay script. Returns whether the link succeeded, and
    with `accepted`, a test of its diagnostics, also used the mutant: a link
    that warns and drops a bad input proves only its rejection."""
    verdict, err, status = run_classified(command, cwd=case, memory=memory, env=env)
    if not verdict:
        return status == 0 and (accepted is None or accepted(err))
    digest = record_crash(seen, verdict, err, data=data, key_bytes=key_bytes, mode=tuple(mode), suffix="/")
    if digest is None:
        return False
    kept = Path(crashes, f"{verdict}_{digest}")
    shutil.copytree(case, kept)
    (kept / "stderr.txt").write_bytes(err)
    variables = {name: value for name, value in (env or {}).items() if os.environ.get(name) != value}
    limit = (f"import resource; resource.setrlimit(resource.RLIMIT_AS, ({memory}, {memory}))\n"
             if memory is not None and os.name == "posix" else "")
    (kept / "replay.py").write_text(
        f"import os, subprocess\n{limit}raise SystemExit(subprocess.call({list(command)!r}, "
        f"cwd=os.path.dirname(os.path.abspath(__file__)), env={{**os.environ, **{variables!r}}}, timeout=10))\n",
        encoding="utf-8")
    print(f"{verdict}: replay with python {kept / 'replay.py'}\n     {err[:120]!r}")
    return False


MACHO_PLATFORM = ["-platform_version", "macos", "11.0", "11.0"]


def macho_companions(work, source, exports=()):
    """Mach-O link companions for Linux hosts, which have no SDK.

    Writes a libSystem text stub (with `exports`, which the seeds import) and
    compiles `source` (which must define main and the seeds' other imports) for
    each architecture. Returns (libSystem path, {arch: companion object})."""
    stub = os.path.join(work, "libSystem.tbd")
    symbols = ", ".join(["dyld_stub_binder", "__tlv_bootstrap", *exports])
    with open(stub, "w") as f:
        f.write("--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos, arm64-macos ]\n"
                "install-name: '/usr/lib/libSystem.B.dylib'\ncurrent-version: 1351\n"
                f"exports:\n  - targets: [ x86_64-macos, arm64-macos ]\n    symbols: [ {symbols} ]\n...\n")
    path = os.path.join(work, "companion.c")
    with open(path, "w") as f:
        f.write(source)
    objects = {}
    for arch in ("arm64", "x86_64"):
        out = os.path.join(work, f"companion_{arch}.o")
        if subprocess.run(["clang", "-target", f"{arch}-apple-macos11", "-O1", "-c", path, "-o", out],
                          capture_output=True).returncode == 0:
            objects[arch] = out
    return stub, objects


def seed_modes(modes, name):
    """A driver's modes: one list for every seed, or a dict keyed by seed name."""
    return modes[name] if isinstance(modes, dict) else modes


def check_seeds(seeds, bald, modes, work, *, good=None, suffix_of=None, rejected=()):
    """Link every unmutated seed in each of its modes.

    A mode the unmutated seed cannot link stops every mutant at the same
    diagnostic (an undefined or duplicate symbol, a missing emulation), so the
    paths after symbol resolution are never reached. Seeds named in `rejected`
    deliberately exercise a rejection and are not checked. Returns the failures,
    which include outputs that fail their format's verifier."""
    failures = []
    seeds = {name: data for name, data in seeds.items() if name not in rejected}
    for name, data in seeds.items():
        suffix = suffix_of(name) if suffix_of else os.path.splitext(name)[1] or ".o"
        source = os.path.join(work, f"seed-check{suffix}")
        output = os.path.join(work, "seed-check.out")
        for mode in seed_modes(modes, name):
            with open(source, "wb") as f:
                f.write(data)
            args = [bald, "--no-fork", "-o", output,
                    *[good if a == "@GOOD@" else a.replace("@IN@", source) for a in mode]]
            verdict, err, status = run_classified(args, cleanup=(source,), cwd=work)
            if not verdict and status == 0 and os.path.isfile(output):
                if problems := output_problems(output):
                    verdict = "MALFORMED " + " ".join(sorted({rule for rule, _ in problems}))
                os.unlink(output)
            if status != 0 or verdict:
                lines = err.decode(errors="replace").replace(source, "@IN@").strip().splitlines()
                errors = [line for line in lines if "error" in line] or lines
                failures.append((name, mode, verdict or (errors[0] if errors else f"exit {status}")))
    total = sum(len(seed_modes(modes, name)) for name in seeds)
    print(f"seeds: {total - len(failures)} of {total} seed/mode pairs link unmutated")
    for name, mode, why in failures:
        print(f"  {name} {' '.join(mode)}: {why[:160]}")
    return failures


def run_mutations(seeds, mutate, bald, modes, work, budget, *, good=None, key_bytes=80):
    """Drive object mutators, keeping companion files available for replay.

    `modes` is one list of argument lists for every seed, or a dict keyed by
    seed name. Every unmutated seed must link in each of its modes."""
    if check_seeds(seeds, bald, modes, work, good=good):
        print("harness error: fix the seeds or modes above")
        return 2
    names = list(seeds)
    seen = {}
    deadline = time.monotonic() + budget
    cases = linked = 0
    while time.monotonic() < deadline:
        name = random.choice(names)
        data = mutate(seeds[name])
        mode = [good if arg == "@GOOD@" else arg for arg in random.choice(seed_modes(modes, name))]
        linked += bool(run_mutation(work, seen, [bald, "--no-fork", "-o", "@OUT@", *mode], data,
                                    suffix=os.path.splitext(name)[1] or ".o", key_bytes=key_bytes))
        cases += 1
    return finish_mutations(cases, seen, work, linked=linked)


def bald_binary(argv, default):
    """Take `--bald PATH` (or `--bald=PATH`) out of `argv`, else `default`.

    Lets a fuzzer test another build, such as a single-format `bald-elf`.
    """
    for i, arg in enumerate(argv):
        if arg == "--bald" and i + 1 < len(argv):
            path = argv[i + 1]
            del argv[i:i + 2]
            return os.path.abspath(path)
        if arg.startswith("--bald="):
            del argv[i]
            return os.path.abspath(arg.split("=", 1)[1])
    return default


def mutation_settings(bald, argv):
    """Parse the byte-fuzzer budget and seed, checking the candidate exists."""
    budget = float(argv[1]) if len(argv) > 1 else 60.0
    seed = int(argv[2]) if len(argv) > 2 else 0
    random.seed(seed)
    print(f"random seed {seed}", flush=True)
    if not os.path.exists(bald):
        raise SystemExit(f"build the release binary first ({bald} missing)")
    return budget


def record_crash(seen, verdict, stderr, *, data=None, directory=None, key_bytes=80,
                 mode=(), suffix=".bin"):
    """Deduplicate a crash diagnostic and optionally retain its reproducer."""
    if not verdict:
        return None
    # Timeouts and silent signals have no reliable diagnostic fingerprint.
    # A thread's id and an allocation's size vary between runs of one fault.
    stable = re.sub(rb"(thread '[^']*') \(\d+\)", rb"\1", stderr)
    stable = re.sub(rb"memory allocation of \d+ bytes", b"memory allocation of N bytes", stable)
    fingerprint = hashlib.sha256(data).digest() if data is not None and (verdict == "HANG" or not stderr) else stable[:key_bytes]
    key = (verdict, mode, suffix, fingerprint)
    if key in seen:
        return None
    digest = hashlib.sha256(repr(key).encode()).hexdigest()[:16]
    seen[key] = digest
    if directory is not None:
        Path(directory, f"{verdict}_{digest}{suffix}").write_bytes(data)
    return digest


def finish_mutations(cases, seen, work, *, linked=None):
    share = f" ({100 * linked / cases:.0f}% linked)" if linked is not None and cases else ""
    print(f"\n{cases} runs{share}, {len(seen)} findings" + (" — clean" if not seen else ""))
    if seen:
        print(f"preserved at {work}")
        return 1
    if linked == 0:
        print("harness error: no mutated input linked, so only its rejection was tested")
        return 2
    shutil.rmtree(work, ignore_errors=True)
    return 0
