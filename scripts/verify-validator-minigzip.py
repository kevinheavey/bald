#!/usr/bin/env python3
"""Build and validate edited zlib minigzip clients with real GCC and Clang drivers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

from elf_facts import Elf
from script_support import sha256_file
from static_elf_verification import require
from validator_interrupt import interrupt


# Debian zlib_1.3.dfsg+really1.3.1.orig.tar.gz
ZLIB_SHA256 = "60dd315c07f616887caa029408308a018ace66e3d142726a97db164b3b8f69fb"
PAYLOAD = (b"alpha," * 300 + b"bravo," * 400 + b"Charlie" * 3) * 100
DEFAULT = "state->strategy = Z_DEFAULT_STRATEGY;"
HUFFMAN = "state->strategy = Z_HUFFMAN_ONLY;"


def edit(path, old, new):
    text = path.read_text()
    require(old in text, f"missing edit site in {path}")
    path.write_text(text.replace(old, new))


def environment():
    return {k: v for k, v in os.environ.items()
            if k not in {"CFLAGS", "CPPFLAGS", "LDFLAGS", "MAKEFLAGS", "MAKEFILES"} and not k.startswith("BALD_")}


def setup(args, cc, root, *, shared=False):
    root.mkdir()
    data = args.zlib.read_bytes()
    require(hashlib.sha256(data).hexdigest() == ZLIB_SHA256, "wrong zlib source archive")
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(root, filter="data")
    work = root / "zlib-1.3.1"
    subprocess.run(["sh", "./configure", "--shared" if shared else "--static"], cwd=work, env=dict(environment(), CC=cc),
                   stdout=subprocess.DEVNULL, check=True, timeout=90)
    (root / "ld.bfd").symlink_to(args.linker)
    shim = root / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run-edits "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)
    return work


def build(args, root, work, stage, expected):
    source = work / "test" / "minigzip.c"
    if stage == 2:
        edit(source, '"wb6 "', '"wb1 "')
    if stage in (3, 7):
        edit(work / "gzlib.c", DEFAULT, HUFFMAN)
    if stage == 4:
        start = "    prog = argv[0];"
        edit(source, start, '    if (argc > 1 && strcmp(argv[1], "--version") == 0) '
             '{ puts(zlibVersion()); return 0; }\n' + start)
    if stage in (5, 10):
        edit(work / "gzlib.c", HUFFMAN, DEFAULT)
    dest = root / str(stage)
    env = dict(environment(), DRIVER=str(root / "ld.bfd"),
               DEST=str(dest), SNAPSHOT=str(args.snapshot))
    flags = f"-B{root}/shim/ -fuse-ld=bfd -Wl,--no-fork,--incremental,--stats"
    if stage >= 4 and not args.keep_binding:
        flags += ",-z,now"
    if expected == "interrupted":
        # Build only the changed dependency. Run the same recorded link
        # directly so the compiler cannot remove the interrupted image.
        subprocess.run(["make", "-j2", "libz.a"], cwd=work, env=env, check=True,
                       stdout=subprocess.DEVNULL, timeout=120)
        previous = root / str(stage - 1)
        pin = interrupt(args.snapshot, root / "ld.bfd", previous, previous.with_suffix(".pin").read_text().strip(),
                        dest, work / "libz.a")
        dest.with_suffix(".pin").write_text(pin + "\n")
        return dest
    # Relink unchanged objects on recovery and no-op restarts.
    force = ["-W", "minigzip.o"] if expected == "null-link" or stage == 8 else []
    result = subprocess.run(["make", "-j2", "minigzip", *force, f"LDFLAGS={flags}"], cwd=work,
                            env=env, capture_output=True, text=True, timeout=120)
    dest.with_suffix(".log").write_text(result.stdout + result.stderr)
    routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", result.stderr, re.M)
    require(result.returncode == 0 and routes == [expected], f"{dest}: expected {expected}\n{result.stderr}")
    if stage == 8:
        require("bald: fast relink declined" in result.stderr, f"{dest}: missing recovery decline")
    return dest


def validate(validator, capture, history, expected=None):
    pin = capture.with_suffix(".pin").read_text().strip()
    command = [validator, "--replay-capture", capture, pin]
    for prior in history:
        command += ["--after", prior, prior.with_suffix(".pin").read_text().strip()]
    result = subprocess.run(command, capture_output=True, text=True, timeout=120)
    message = (result.stdout + result.stderr).strip()
    if expected:
        code, prefix = expected
        require(result.returncode == code and result.stderr.startswith(prefix),
                f"{capture}: expected {code} {prefix}, got {message}")
    else:
        require(result.returncode == 0 and result.stdout.startswith("verified "), f"{capture}: {message}")
    return message


@contextmanager
def damaged(current, previous):
    # Re-seal the current inputs with the previous image. A checksum or
    # unsupported failure is not evidence that the validator caught it.
    with tempfile.TemporaryDirectory(dir=current.parent) as temp:
        dest = Path(temp) / "stale"
        dest.mkdir()
        manifest = json.loads((current / "manifest.json").read_bytes())
        for path in current.iterdir():
            if path.name != "manifest.json":
                os.link(path, dest / path.name)
        if previous is None:
            # Damage the object, preserving the output's valid build ID.
            obj, = (f for f in manifest["files"] if Path(f["path"]).name == "minigzip.o")
            data = bytearray((current / obj["sha256"]).read_bytes())
            text, = (s for s in Elf(bytes(data)).sections if s["name"] == ".text")
            data[text["offset"]] ^= 1
            obj["sha256"] = hashlib.sha256(data).hexdigest()
            with (dest / obj["sha256"]).open("xb") as file:
                file.write(data)
        else:
            digest = previous.name
            if not (dest / digest).exists():
                os.link(previous, dest / digest)
            manifest["output_sha256"] = digest
        file = dest / "manifest.json"
        file.write_text(json.dumps(manifest))
        dest.with_suffix(".pin").write_text(sha256_file(file))
        yield dest


def reject_stale(validator, current, previous, history, *, quiet=False):
    with damaged(current, previous) as dest:
        reason = validate(validator, dest, history, (1, "contradiction:"))
        if previous is None:
            require("unrelocated byte" in reason, reason)
        if not quiet:
            print("  stale" if previous else "  damaged", reason, flush=True)
        return reason


def execute(exe, stage):
    compressed = subprocess.check_output([exe], input=PAYLOAD, timeout=10)
    require(gzip.decompress(compressed) == PAYLOAD, "invalid gzip stream")
    require(subprocess.check_output([exe, "-d"], input=compressed, timeout=10) == PAYLOAD, "invalid minigzip decode")
    if stage >= 4:
        require(subprocess.check_output([exe, "--version"], timeout=10) == b"1.3.1\n", "wrong zlib version")
    return compressed


def recovery_inputs(capture):
    # Fresh layout is allowed on recovery. GCC also chooses a fresh path
    # for its unused LTO resolution output on every native invocation.
    manifest = json.loads((capture / "manifest.json").read_bytes())
    del manifest["output_sha256"]
    record = manifest["record"]
    prefix = "-plugin-opt=-fresolution="
    record["argv"] = [prefix if arg.startswith(prefix) else arg for arg in record["argv"]]
    return manifest


def check_damaged_prior(validator, dest, prior):
    with damaged(prior[-1], None) as bad:
        failure = f"prior capture {len(prior)} failed\ncontradiction:"
        reason = validate(validator, dest, (*prior[:-1], bad), (1, failure))
        require("unrelocated byte" in reason, reason)
        return reason


def history(args, cc, *, emit=None):
    def log(*parts):
        line = " ".join(str(part) for part in parts)
        if emit is None:
            print(line, flush=True)
        else:
            emit.append(line)

    root = args.destination / cc
    work = setup(args, cc, root)
    previous = None
    after = []
    outputs = []
    routes = ["startup", "null-link", "patch-link" if cc == "gcc" else "replace-link",
              "replace-link", "replace-link" if args.keep_binding else "startup", "replace-link", "null-link"]
    if args.commit_crash:
        routes.extend(["interrupted", "startup", "null-link", "replace-link", "null-link"])
    with ThreadPoolExecutor(max_workers=4) as pool:
        for stage, route in enumerate(routes):
            dest = build(args, root, work, stage, route)
            manifest = json.loads((dest / "manifest.json").read_bytes())
            require(manifest["record"]["environment"]["BALD_INTERNAL_REPLACE_SPACING"] == "0", "wrong edit mode")
            digest = manifest["output_sha256"]
            require(sha256_file(work / "minigzip") == digest, f"{dest}: captured output mismatch")
            if stage == 8:
                require(recovery_inputs(after[-1]) == recovery_inputs(dest), "changed inputs on recovery")
            # A full publication starts a new chain. Preserve every intervening
            # image, including a patch or no-op, in publication order.
            if route == "startup":
                after.clear()
            prior = tuple(after)
            f_validate = pool.submit(validate, args.validator, dest, prior)
            f_execute = pool.submit(execute, work / "minigzip", stage)
            f_stale = None
            f_stale2 = None
            f_damaged_prior = None
            f_omitted = None
            if route == "null-link":
                require(digest == previous.name, "null link rewrote image")
            elif stage == 8:
                # The interrupted image has the right semantics. Check the
                # recovered image against the stale *inputs* from before the
                # archive edit, independent of earlier layout history.
                f_stale = pool.submit(reject_stale, args.validator, root / "6", dest / digest, prior, quiet=True)
                f_stale2 = pool.submit(reject_stale, args.validator, dest, None, prior, quiet=True)
            else:
                # A full link starts a new history. Its contract must also
                # reject the old output without access to the prior snapshot.
                f_stale = pool.submit(reject_stale, args.validator, dest, previous, prior, quiet=True)
            if args.keep_binding and stage == 4:
                # The actual current capture stays intact. Only damage the
                # preceding replacement, with a matching fresh manifest pin.
                f_damaged_prior = pool.submit(check_damaged_prior, args.validator, dest, prior)
                if cc == "clang":
                    # Clang's earlier moved constants cannot be justified
                    # by the initial link alone. This is missing evidence.
                    why = "unsupported: no unique read-only extension contribution"
                    f_omitted = pool.submit(validate, args.validator, dest, prior[:1], (2, why))
            message = f_validate.result()
            outputs.append(f_execute.result())
            log(cc, stage, route, len(outputs[-1]), message)
            if stage == 8:
                log("  stale", f_stale.result())
                log("  damaged", f_stale2.result())
            elif f_stale is not None:
                stale = f_stale.result()
                log("  stale" if previous else "  damaged", stale)
            if args.keep_binding and stage == 4:
                require("wrong replacement main size" in stale, stale)
                log("  damaged prior", f_damaged_prior.result())
                if f_omitted is not None:
                    log("  omitted history", f_omitted.result())
            after.append(dest)
            previous = dest / digest
    require(outputs[0] == outputs[1] and outputs[2] == outputs[5] == outputs[6] and outputs[3] == outputs[4]
            and len(set(outputs)) == 3, f"{cc}: unexpected compression changes")
    if args.commit_crash:
        require(outputs[7:] == [outputs[3]] * 3 + [outputs[2]] * 2, f"{cc}: wrong results across recovery")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "zlib", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--keep-binding", action="store_true",
                        help="require replacement through the structural edit without changing -z now")
    parser.add_argument("--commit-crash", action="store_true",
                        help="interrupt an archive edit (requires bald-env/test-hooks)")
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.snapshot = args.snapshot.resolve(strict=True)
    args.destination = args.destination.resolve()
    args.destination.mkdir()
    compilers = ("gcc", "clang")
    logs = {cc: [] for cc in compilers}
    with ThreadPoolExecutor(max_workers=len(compilers)) as pool:
        futures = {cc: pool.submit(history, args, cc, emit=logs[cc]) for cc in compilers}
        error = None
        for cc in compilers:
            try:
                futures[cc].result()
            except Exception as exc:
                if error is None:
                    error = exc
            for line in logs[cc]:
                print(line, flush=True)
        if error is not None:
            raise error


if __name__ == "__main__":
    main()
