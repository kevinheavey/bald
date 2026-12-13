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
        with tempfile.TemporaryDirectory() as directory:
            snapshot = Path(directory)
            for name, data in inputs:
                require(data == (work / name).read_bytes(), f"{work.name}: {name} changed during link")
                (snapshot / name).write_bytes(data)

            def validate(data, reject=False):
                (snapshot / "image").write_bytes(data)
                objects = [name for name, _ in inputs]
                args = [self.validator, "--replaced", "--gc-sections", *history_args(work), "image", *objects]
                result = subprocess.run(args, cwd=snapshot, capture_output=True, text=True, timeout=30)
                if reject:
                    expected = (result.returncode == 1 and result.stderr.startswith("contradiction:")
                                and "unrelocated byte at 0x1 " in result.stderr)
                else:
                    expected = result.returncode == 0 and result.stdout.startswith("verified ")
                require(expected, f"{work.name} {mode} stale={reject}: {result.stdout}{result.stderr}")

            validate(image)
            self.counts[mode or "full"] += 1
            if stale:
                def placement(data):
                    elf = Elf(data)
                    row, = [s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == stale]
                    return row["value"], row["size"]

                require(placement(previous) == placement(image), f"{stale}: expected same-address replacement")
                validate(previous, reject=True)
                self.counts["stale " + stale] += 1
        remember(work, image, inputs)

    def summary(self, interrupted):
        expected = Counter({"full": 14, "null-link": 3, "patch-link": 3, "replace-link": 27,
                            "stale pick": 3, "stale choose": 3})
        if interrupted:
            # A five-image ledger history is added. In the direct patch
            # history one patch becomes an interruption and a full retry.
            expected.update({"full": 3, "patch-link": -1, "replace-link": 3, "interrupted": 2})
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

        cycle.history(work("staging"), driver, "archive-staging", checks)
        cycle.changed_archive(work("changed"), driver, checks)
        cycle.transferred_member(work("transferred"), driver, checks)
        for fault in ["missing", "damaged", "replayed", "quiet-missing"] + (["commit-crash"] if args.commit_crash else []):
            cycle.weak_archive(work(fault), driver, False, fault, checks)
        patch_retry(work("patch-retry"), driver, checks, args.commit_crash)
        checks.summary(args.commit_crash)


if __name__ == "__main__":
    main()
