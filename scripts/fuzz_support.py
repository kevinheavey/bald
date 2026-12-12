"""Shared process and file primitives for the Python drivers."""

from __future__ import annotations

import hashlib
import os
import random
import shutil
import subprocess
import tempfile
import time
from pathlib import Path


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
