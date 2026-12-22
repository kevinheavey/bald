"""Follow a forecast through publication, a late failure and the next two links."""

from contextlib import nullcontext
import os
import re
import subprocess
import tempfile
from pathlib import Path

from lean_replay import lean_command
from link_history import install, require
from link_transaction import keys


def identity(path):
    if not path.exists():
        require(not path.is_symlink(), f"dangling output {path}")
        return "-"
    info = path.stat()
    return f"{info.st_dev} {info.st_ino}"


def invoke(work, inputs, threads, route, fail=False):
    env = dict(os.environ, BALD_CACHE=str(work / "cache"),
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    args = [work / "ld.lld", "--no-fork", f"--threads={threads}", "--stats", "-static",
            "--eh-frame-hdr", "--incremental", "--build-id=none", "-e", "_start",
            "--dependency-file=dep.d", "-o", "out", *inputs]
    result = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True, timeout=60)
    log = result.stderr
    if fail:
        require(result.returncode > 0 and "writing --dependency-file dep.d" in log, log)
    else:
        require(result.returncode == 0 and b"entry.o" in (work / "dep.d").read_bytes(), log)
    fast = re.findall(r"bald: (null|patch|replace)-link:", log)
    if route == "full":
        require(not fast and re.search(r"bald:\s+write:", log), log)
    else:
        require(fast == [route], log)
    return result


def events(work, inputs, run, busy):
    rows = [s[5:] for s in run.stderr.splitlines()
            if s.startswith(("BALD_OBS ", "BALD_PATCH ", "BALD_MUTATION ", "BALD_WINDOWS "))]
    paths = " ".join(inputs)
    extra = ["OBS argv " + " ".join(run.args[1:]), f"OBS config 0 - - {paths}"]
    if busy:
        extra.extend("OBS unit object " + name for name in inputs)
        extra.append("OBS selected " + " ".join(map(str, range(len(inputs)))))
    extra.append("OBS dependencies " + paths)
    metadata = ("OBS argv ", "OBS config ", "OBS unit ", "OBS selected ", "OBS dependencies ")
    require([s for s in rows if s.startswith(metadata)] == extra, run.stderr)
    (work / "events").write_text("".join(s + "\n" for s in rows if not s.startswith(metadata)))


def replay(root, work, trial, threads, prior, error=None, current=None):
    if current is None:
        current = identity(work / "out")
    result = subprocess.run([*lean_command("LinkPatchReceiptReplay"), trial, work, str(threads),
                             prior, current, root / "forecast", root / "predicted"],
                            capture_output=True, text=True, timeout=180)
    if error is None:
        require(result.returncode == 0, f"{trial} {threads}: {result.stderr}\n{(work / 'events').read_text()}")
    else:
        require(result.returncode > 0 and error in result.stderr, f"expected {error}: {result}")


def controls(root, work, trial, threads, prior):
    def damage(file, offset, message):
        path = work / file
        original = path.read_bytes()
        changed = bytearray(original)
        changed[offset] ^= 1
        try:
            path.write_bytes(changed)
            replay(root, work, trial, threads, prior, message)
        finally:
            path.write_bytes(original)

    if trial == "busy":
        # No map was mutated or published on the declined path.
        ghost = work / "obs-patch-after"
        ghost.write_bytes((work / "previous").read_bytes())
        replay(root, work, trial, threads, prior, "wrong mapped bytes")
        ghost.unlink()
        return
    if trial == "removed":
        damage("cache", 32, "wrong cache settlement")
        damage("cache", 112, "wrong cache settlement")
        return
    if trial == "denied":
        damage("out", 1, "wrong surviving executable")
        return
    damage("events", -2, "wrong patch completion path")
    damage("obs-patch-after", 1, "wrong mapped bytes")
    # Change the slot interval without touching either the output
    # interval for the same operation or any executable byte.
    damage("obs-patch-dirty", 16, "wrong dirty intervals")
    damage("obs-patch-installed", 1, "wrong early publication")
    damage("cache", 112, "wrong cache settlement")
    damage("cache", 120, "wrong cache settlement")
    replay(root, work, trial, threads, prior, "wrong surviving executable", "0 0")


def trial_at(root, work, program, observed, inputs, threads, trial):
    (work / "ld.lld").symlink_to(program)
    seed = root / "seed"
    out, dep = work / "out", work / "dep.d"
    busy, denied = trial == "busy", trial == "denied"
    failure = trial != "accepted"
    for name in inputs:
        install(work / name, (seed / name).read_bytes())
    invoke(work, inputs, threads, "full")
    prior = identity(out)
    old = out.read_bytes()
    require(old == (seed / "out").read_bytes() and all(keys(work)), "different patch seed")
    before = (work / "cache").read_bytes()
    new = (root / "predicted").read_bytes()
    require(new != old, "vacuous edit")
    if observed:
        (work / "previous").write_bytes(old)
        (work / "prior-cache").write_bytes(before)
        (work / "record-commit").touch()
        if denied:
            for name in ("before", "plan", "after", "dirty", "installed", "cache"):
                (work / f"obs-patch-{name}").touch()
    for name in inputs:
        install(work / name, (root / name).read_bytes())
    if failure:
        dep.unlink()
        dep.mkdir()
    if denied:
        work.chmod(0o500)
    try:
        with out.open("rb") if busy else nullcontext():
            run = invoke(work, inputs, threads, "full" if busy else "patch", failure)
    finally:
        if denied:
            work.chmod(0o700)

    if busy:
        require("exclusive output lease check failed" in run.stderr and
                (work / "cache").read_bytes() == before, "busy patch mutated cache or bypassed lease")
    if denied:
        require("cannot remove failed output" in run.stderr, run.stderr)
    if trial == "removed":
        require(identity(out) == "-", "failed patch still installed")
    else:
        require(identity(out) == prior and out.read_bytes() == (old if busy else new),
                "changed output identity or unexpected bytes")
    if failure and not busy:
        require(keys(work) == (0, 0), "failed publication retained a key")
    else:
        require(all(keys(work)), "lost command keys")
    if observed:
        (work / "record-commit").unlink()
        events(work, inputs, run, busy)
        replay(root, work, trial, threads, prior)
        if threads > 1:
            controls(root, work, trial, threads, prior)

    if failure:
        dep.rmdir()
        # The refused lease kept a valid predecessor. Both disowned
        # states require full links, even if the inputs have reverted
        # and the failed publication is still at the original path.
        if denied:
            for name in inputs:
                install(work / name, (seed / name).read_bytes())
        invoke(work, inputs, threads, "patch" if busy else "full")
        require(out.read_bytes() == (old if denied else new) and all(keys(work)), "wrong recovery")
    invoke(work, inputs, threads, "null")
    require(out.read_bytes() == (old if denied else new) and all(keys(work)), "wrong null successor")


def completions(root, linker, observer, inputs):
    trials = ["accepted", "busy", "removed"]
    with tempfile.TemporaryDirectory(dir=root) as folder:
        private = Path(folder)
        private.chmod(0o500)
        try:
            (private / "probe").touch()
        except PermissionError:
            trials.append("denied")
        else:
            print("Directory permissions bypassed. Skipped failed removal.", flush=True)
        finally:
            private.chmod(0o700)
    for threads in (1, 4):
        for trial in trials:
            for observed, program in enumerate((linker, observer)):
                with tempfile.TemporaryDirectory(dir=root) as folder:
                    trial_at(root, Path(folder), program, observed, inputs, threads, trial)
    print(f"Matched {2*len(trials)} serial and parallel patch completions with their recoveries "
          "and rejected eleven damaged observations", flush=True)
