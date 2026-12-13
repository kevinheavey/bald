#!/usr/bin/env python3
"""Replay GNU PIE TLS edits with interposing providers, restarts and interrupted publication."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile

from elf_facts import Elf
from script_support import load_script, sha256_file
from static_elf_verification import require, section

captures = load_script("verify-validator-minigzip.py")

CLIENT = r"""
#include <pthread.h>
#include <stdio.h>
extern __thread int left, right, common;
__thread int data[N] = {BUMP, [N-1]=7};
__thread int zero[N];
static void *task(void *p) {
    printf("%d %d %d %d %d %d\n", left, right, common, data[0], data[N-1], zero[N-1]);
    return p;
}
int main(void) {
    pthread_t t;
    left += 1; right += 2; common += 3;
    data[0] += 4; data[N-1] += 5; zero[N-1] += 6;
    task(NULL);
    if (pthread_create(&t, NULL, task, NULL)) return 1;
    return pthread_join(t, NULL);
}
"""


def check_threads(work, left, right, reverse, bump):
    common = 100 + (right if reverse else left)
    expected = (f"{left+1} {right+2} {common+3} {bump+4} 12 6\n"
                f"{left} {right} {common} {bump} 7 0\n")
    result = subprocess.check_output([work / "app"], env={"LD_LIBRARY_PATH": str(work)}, text=True, timeout=10)
    require(result == expected, f"expected {expected!r}, got {result!r}")


def interrupt(args, driver, previous, dest):
    # Reuse exactly the previous compiler invocation, changing only app.o.
    # link_snapshot intentionally strips crash hooks and rejects aborted
    # links. Import the interrupted image before the next process can repair it.
    manifest = previous / "manifest.json"
    require(sha256_file(manifest) == previous.with_suffix(".pin").read_text().strip(), "changed predecessor")
    expected = json.loads(manifest.read_bytes())
    record = expected["record"]
    work = driver.parent
    require(record["cwd"] == str(work), "wrong replay directory")
    app = work / "app.o"
    digest = sha256_file(app)
    entry, = [row for row in expected["files"] if row["path"] == str(app)]
    require(entry["sha256"] != digest, "missing edit before interruption")
    entry["sha256"] = digest
    env = dict(record["environment"], BALD_INTERNAL_TEST_COMMIT_CRASH="1")
    run = subprocess.run([driver, *record["argv"]], cwd=work, env=env, capture_output=True, timeout=60)
    require(run.returncode == -signal.SIGABRT, f"expected interrupted commit: {run}")
    require(sha256_file(app) == digest, "object changed during interrupted link")
    path = work / "record.json"
    path.write_text(json.dumps(record))
    pin = subprocess.check_output([args.snapshot, "import", dest, driver, path], cwd=work, timeout=60)
    actual = json.loads((dest / "manifest.json").read_bytes())
    require(expected["output_sha256"] != actual["output_sha256"], "interruption left stale image")
    expected["output_sha256"] = actual["output_sha256"]
    require(actual == expected, "interruption changed more than app.o and its linked image")
    dest.with_suffix(".pin").write_bytes(pin)


def history(args, cc, work):
    driver = work / "ld.bfd"
    driver.symlink_to(args.linker)
    shim = work / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run-edits "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)
    after = []
    previous = {}
    initial = None
    moved = None

    def link(stage, name, options, route, stale=None):
        dest = work / f"{stage}-{name.split('.')[0]}"
        app = name == "app"
        if route == "interrupted":
            interrupt(args, driver, after[-1], dest)
        else:
            env = dict(captures.environment(), SNAPSHOT=str(args.snapshot), DRIVER=str(driver), DEST=str(dest))
            layout = "--incremental" if app else "--no-incremental"
            flags = ["-fuse-ld=bfd", f"-B{shim}/", f"-Wl,--no-fork,--stats,--threads=1,--build-id=0x456789ab,{layout}"]
            run = subprocess.run([cc, *flags, name + ".o", *options, "-o", name], cwd=work, env=env,
                                 capture_output=True, text=True, timeout=60)
            routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", run.stderr, re.M)
            require(run.returncode == 0 and routes == [route], f"{dest}: expected {route}\n{run.stderr}")
            if app and route == "startup":
                after.clear()
        manifest = json.loads((dest / "manifest.json").read_bytes())
        require(manifest["record"]["environment"]["BALD_INTERNAL_REPLACE_SPACING"] == "0", "wrong edit mode")
        digest = manifest["output_sha256"]
        require(sha256_file(work / name) == digest, f"{dest}: wrong image")
        prior = after if app else []
        message = captures.validate(args.validator, dest, prior)
        print(cc, dest.name, route, message, flush=True)
        if route == "null-link":
            require(digest == previous[name].name, "restart changed output")
        if stale:
            why = captures.reject_stale(args.validator, dest, previous[name], prior)
            require(stale in why, why)
        previous[name] = dest / digest
        if app:
            after.append(dest)
            for library in ("libleft.so", "libright.so"):
                require(any(Path(row["path"]).name == library and row["sha256"] == previous[library].name
                            for row in manifest["files"]), f"{dest}: missing checked {library}")
        return dest / digest

    def provider(stage, symbol, value, count, stale=None):
        name = f"lib{symbol}.so"
        source = (f"int probe_{symbol}(int x) {{return x+1;}}\n"
                  f"__thread int {symbol}={value}, common={value+100}, extra_{symbol}[{count}]={{5}};\n")
        (work / "lib.c").write_text(source)
        subprocess.run([cc, "-fPIC", "-O2", "-c", "lib.c", "-o", name + ".o"], cwd=work, check=True, timeout=30)
        link(stage, name, ["-shared", f"-Wl,-soname,{name}"], "startup", stale)

    def reject(data, reason):
        with tempfile.TemporaryDirectory(dir=work) as temp:
            bad = Path(temp) / hashlib.sha256(data).hexdigest()
            bad.write_bytes(data)
            why = captures.reject_stale(args.validator, after[-1], bad, after[:-1])
            require(reason in why, why)

    def corrupt(elf, at, reason):
        data = bytearray(elf.data)
        data[at] ^= 1
        reject(data, reason)

    def swap_modules(elf):
        # Preserve all GOT sites, addends and symbol counts. Both rows
        # remain valid TPOFF64 records but each names the other module.
        data = bytearray(elf.data)
        symbols = elf.symbols(section(elf, ".dynsym"))
        rela = section(elf, ".rela.dyn")
        rows = range(rela["offset"], rela["offset"] + rela["size"], 24)
        slots = {symbols[sym]["name"]: pos + 12 for pos in rows
                 for kind, sym in [elf.u("II", pos + 8)] if kind == 18}
        a, b = slots["left"], slots["right"]
        data[a:a+4], data[b:b+4] = data[b:b+4], data[a:a+4]
        reject(data, "expected target")

    left, right = 11, 22
    provider(0, "left", left, 3)
    provider(0, "right", right, 3)
    (work / "main.c").write_text(CLIENT)
    stages = [
        ("startup", 3, 1, None),
        ("null-link", 3, 1, None),
        ("patch-link", 3, 2, "unrelocated byte"),
        ("replace-link", 7, 3, "PT_TLS"),
        ("replace-link", 3, 3, "PT_TLS"),
        ("startup", 3, 3, None),  # provider changed
        ("startup", 3, 3, "DT_NEEDED"),  # provider order changed
        ("startup", 3, 3, None),
        ("null-link", 3, 3, None),
        ("startup", 3, 3, "dynamic tag"),  # switch to eager binding
        ("replace-link", 7, 4, "PT_TLS"),
        ("null-link", 7, 4, None),
    ]
    if args.commit_crash:
        stages.extend([("interrupted", 3, 5, "PT_TLS"), ("startup", 3, 5, None), ("null-link", 3, 5, None)])
    for i, (route, n, bump, stale) in enumerate(stages):
        if i == 5:
            left = 44
            provider(i, "left", left, 8, "PT_TLS")
        if i == 7:
            right = 56
            provider(i, "right", right, 3, "unrelocated byte")
        if not i or (n, bump) != stages[i-1][1:3]:
            subprocess.run([cc, "-fPIE", "-O2", "-c", "main.c", "-o", "app.o", f"-DN={n}", f"-DBUMP={bump}"],
                           cwd=work, check=True, timeout=30)
        libs = ["./libleft.so", "./libright.so"]
        if i >= 6:
            libs.reverse()
        options = ["-pie", *libs]
        if i >= 9:
            options.append("-Wl,-z,now")
        image = link(i, "app", options, route, stale)
        check_threads(work, left, right, i >= 6, bump)
        if i in (2, 3, 4):
            elf = Elf(image.read_bytes())
            at = section(elf, ".tdata")["offset"]
            if i == 2:
                initial = at
            if i == 3:
                moved = at
                require(moved > initial, "expected TLS transfer to GOT reserve")
                corrupt(elf, initial, "retired hosted TLS prefix")
                corrupt(elf, at, "unrelocated byte")
                corrupt(elf, at - 1, "GOT spare")
                swap_modules(elf)
                captures.validate(args.validator, after[-1], [], (2, "unsupported: moved hosted TLS"))
            if i == 4:
                require(initial < at < moved, "expected second transfer")
                corrupt(elf, moved, "retired hosted TLS tail")
                # Omit the growth image. Its old allocation must not pass as zero fill.
                captures.validate(args.validator, after[-1], after[:-2], (1, "contradiction: changed retired hosted TLS tail"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("linker", "validator", "snapshot"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--commit-crash", action="store_true", help="requires bald-env/test-hooks")
    args = parser.parse_args()
    for key in ("linker", "validator", "snapshot"):
        setattr(args, key, getattr(args, key).resolve(strict=True))
    for cc in ("gcc", "clang"):
        with tempfile.TemporaryDirectory() as directory:
            history(args, cc, Path(directory))


if __name__ == "__main__":
    main()
