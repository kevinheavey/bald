#!/usr/bin/env python3
"""Check GNU recovery and archive replacement histories with the test-time Rust validator."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import tempfile

from elf_facts import Elf
from script_support import load_script
from static_elf_verification import require, section
from validator_edit_history import history_args, remember

cycle = load_script("verify-static-gc-cycle.py")


class Publications:
    """Check selected GNU histories from immutable stage inputs, including the last image before retry."""
    def __init__(self, validator):
        self.validator = validator
        self.counts = Counter()

    def check(self, work, inputs, mode, stderr, stale, previous):
        if mode != "interrupted":
            routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", stderr, re.M)
            require(routes == [mode or "startup"], f"{work.name}: expected {mode or 'full'}\n{stderr}")
        image = (work / "out").read_bytes()
        with tempfile.TemporaryDirectory(dir=work) as directory:
            snapshot = Path(directory)
            for name, data in inputs:
                require(data == (work / name).read_bytes(), f"{work.name}: {name} changed during link")
                (snapshot / name).write_bytes(data)

            objects = [name for name, _ in inputs]

            def validate(data, reject=False, rejected_history=None, stage=None):
                (snapshot / "image").write_bytes(data)
                history = ["--history", rejected_history] if rejected_history else history_args(work)
                args = [self.validator, "--replaced", "--gc-sections", *history, "image", *objects]
                result = subprocess.run(args, cwd=snapshot, capture_output=True, text=True, timeout=30)
                if reject or rejected_history:
                    expected = (result.returncode == 1 and result.stderr.startswith("contradiction:")
                                and "unrelocated byte at 0x1 " in result.stderr
                                and (stage is None or f"history stage {stage}:" in result.stderr))
                else:
                    expected = result.returncode == 0 and result.stdout.startswith("verified ")
                require(expected, f"{work.name} {mode} stale={reject} stage={stage}: {result.stdout}{result.stderr}")
                return result.stdout

            clean = validate(image)
            self.counts[mode or "full"] += 1
            if stale:
                def placement(data):
                    elf = Elf(data)
                    row, = [s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == stale]
                    return row["value"], row["size"]

                require(placement(previous) == placement(image), f"{stale}: expected same-address replacement")
                validate(previous, reject=True)
                self.counts["stale " + stale] += 1
                # A valid successor cannot legitimize a rejected predecessor.
                # Fork the manifest beside the original to keep its relative paths.
                accepted = (work / "history.tsv").read_text()
                (snapshot / "stale").write_bytes(previous)
                with tempfile.NamedTemporaryFile("w", dir=work) as fork:
                    fork.write(accepted)
                    print(*(snapshot.name + "/" + p for p in ["stale", *objects]), sep="\t", file=fork)
                    fork.flush()
                    validate(image, rejected_history=fork.name, stage=len(accepted.splitlines()))
                require(validate(image) == clean, "rejected stage changed the successor's coverage")
                self.counts["rejected history"] += 1
        remember(work, image, inputs)

    def summary(self, interrupted):
        expected = Counter({"full": 14, "null-link": 3, "patch-link": 3, "replace-link": 27,
                            "stale pick": 3, "stale choose": 3, "rejected history": 6})
        if interrupted:
            # Both interrupted histories include a full retry and a no-op restart.
            expected.update({"full": 3, "patch-link": -1, "replace-link": 3, "interrupted": 2, "null-link": 2})
        require(self.counts == expected, f"incomplete Rust publication checks: {self.counts}")
        print(f"Rust GNU publication checks: {dict(self.counts)}", flush=True)


def patch_retry(work, linker, checks, interrupted):
    objects = ["entry.o", "choose.o"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    cycle.assemble(work, "entry", cycle.function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    for stage, value in enumerate([1, 1, 2, 3, 4, 4]):
        mode = "null-link" if stage in (1, 5) else "patch-link"
        if mode == "patch-link":
            cycle.assemble(work, "choose", cycle.function("choose", f"mov ${value},%eax\nret"))
        stale = "choose" if stage in (2, 3, 4) else None
        if stage == 3 and interrupted:
            # The output has been written, but the final cache marker has not.
            cycle.publish(work, linker, objects, env, "interrupted", checks, stale)
            mode, stale = None, None
        log = cycle.verify_edit(work, linker, objects, env, stage, value, mode, checks, stale)
        if mode is None:
            require("bald: fast relink declined" in log, log)
            cycle.verify_edit(work, linker, objects, env, stage, value, "null-link", checks)


def implicit_cache(work, driver, validator):
    # A first default link has a different layout contract from a relink.
    env = dict(os.environ)
    for key in ("BALD_CACHE", "BALD_INCREMENTAL", "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL"):
        env.pop(key, None)
    cache = work / ".out.bald-cache.d/out.bald-cache"
    args = ["--stats", "-static", "--gc-sections", "--no-fork", "--threads=1", "--build-id=none",
            "--eh-frame-hdr", "-e", "_start", "-o", "out", "entry.o"]
    out = work / "out"

    def link(value, route, deferred=None):
        source = cycle.function("_start", f"mov ${value},%edi\nmov $60,%eax\nsyscall")
        subprocess.run(["as", "-g", "-o", "entry.o"], input=source, text=True, cwd=work, check=True)
        log = subprocess.run([driver, *args], env=env, cwd=work, capture_output=True,
                             check=True, text=True, timeout=30).stderr
        require(re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", log, re.M) == [route], log)
        require(cache.is_file() == (deferred is None), log)
        body = out.read_bytes()
        if deferred:
            require(f"deferred ({deferred})" in log, log)
            plain = [*args[:-2], "plain", "entry.o"]
            subprocess.run([driver, "--no-incremental", *plain], env=env, cwd=work,
                           check=True, capture_output=True, timeout=30)
            require(body == (work / "plain").read_bytes(), "unexpected first-link layout")
            check = ["--invocation", "ld.bfd", "--no-incremental", *plain]
        else:
            check = ["--replaced", "--gc-sections", *history_args(work), "out", "entry.o"]
        subprocess.run([validator, *check], cwd=work, stdout=subprocess.DEVNULL, check=True, timeout=30)
        if not deferred:
            remember(work, body, [("entry.o", (work / "entry.o").read_bytes())])
        return body

    cold = link(41, "startup", "first link")
    out.rename(work / "moved")
    require(link(41, "startup", "its last output was moved or changed") == cold, "changed after rename")
    prepared = link(41, "startup")
    require(len(prepared) > len(cold), "missing reservations")
    patched = link(42, "patch-link")
    require(patched != prepared and link(42, "null-link") == patched, "wrong patch or restart")
    require((work / "moved").read_bytes() == cold, "overwrote moved output")


def forked_rustc(work, driver, validator, style):
    # As a Linux subreaper we can distinguish the linker's return to Cargo
    # from completion of its detached cache writes, without a sleep.
    import ctypes
    require(ctypes.CDLL(None).prctl(36, 1, 0, 0, 0) == 0, "could not adopt forked linker")
    unit = "program.hash.abc1234.rcgu.o"
    body = cycle.function("_start", "mov edi,41\nmov eax,60\nsyscall")
    body += '.section .debug_str,"MS",@progbits,1\n.fill 8388608,1,65\n.byte 0\n'
    source = f'#![no_std]\ncore::arch::global_asm!(r#"{body}"#);'
    subprocess.run(["rustc", "--crate-type=lib", "--emit=obj", "-Cpanic=abort", "-o", unit, "-"],
                   cwd=work, input=source, text=True, check=True)
    cache = work / "cache"
    env = dict(os.environ, BALD_CACHE=str(cache))
    args = [driver, "--stats", "--fork", "--incremental", "-static", "--gc-sections", "--threads=1",
            f"--build-id={style}", "--eh-frame-hdr", "-e", "_start", "-o", "out", unit]
    check = [validator, "--replaced", "--gc-sections", f"--build-id={style}", "out", unit]
    out, peer = work / "out", work / "cargo"
    original = None
    for stage in range(3):
        if stage:
            out.unlink()  # rustc deletes its previous output before calling the linker
        with (work / "log").open("wb") as log:
            subprocess.run(args, cwd=work, env=env, stderr=log, check=True)
        if stage == 1:
            os.link(out, peer)
            stamp = peer.stat()
            with peer.open("r+b") as f:
                f.seek(offset)
                f.write(b"\x2a")
            os.utime(peer, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        _, status = os.waitpid(-1, 0)
        require(os.waitstatus_to_exitcode(status) == 0, "forked teardown failed")
        if stage == 0:
            original = out.read_bytes()
            image = Elf(original)
            offset = section(image, ".text")["offset"] + 1
            require(original[offset] == 41, "unexpected Rust instruction")
        if stage == 1:
            require(out.read_bytes()[offset] == 42, "writer missed the published inode")
            rejected = subprocess.run(check, cwd=work, capture_output=True, timeout=30)
            require(rejected.returncode == 1, f"modified hard link escaped validation: {rejected}")
            kept = work / "cache.output"
            require(not kept.exists() or kept.read_bytes() == original, "writer bytes retained")
            method = re.findall(r"output retention: (.+)", (work / "log").read_text())
            print(f"Rust fork ({style}): {method or 'no snapshot reported'}, kept={kept.exists()}")
        else:
            require(out.read_bytes() == original, "recovered the writer generation")
            subprocess.run(check, cwd=work, stdout=subprocess.DEVNULL, check=True, timeout=30)
    require(peer.read_bytes()[offset] == 42, "recovery rewrote Cargo's hard link")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--commit-crash", action="store_true", help="interrupt real commits (requires bald-env/test-hooks)")
    args = parser.parse_args()
    checks = Publications(args.validator.resolve(strict=True))
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        driver = root / "ld.bfd"
        driver.symlink_to(args.linker.resolve(strict=True))

        def work(name):
            path = root / name
            path.mkdir()
            return path

        implicit_cache(work("implicit"), driver, checks.validator)
        for style in ("none", "sha1"):
            forked_rustc(work("fork-" + style), driver, checks.validator, style)
        cycle.history(work("staging"), driver, "archive-staging", checks)
        cycle.changed_archive(work("changed"), driver, checks)
        cycle.transferred_member(work("transferred"), driver, checks)
        for fault in ["missing", "damaged", "replayed", "quiet-missing"] + (["commit-crash"] if args.commit_crash else []):
            cycle.weak_archive(work(fault), driver, False, fault, checks)
        patch_retry(work("patch-retry"), driver, checks, args.commit_crash)
        checks.summary(args.commit_crash)


if __name__ == "__main__":
    main()
