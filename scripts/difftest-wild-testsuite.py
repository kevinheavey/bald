#!/usr/bin/env python3
"""Run Wild's integration tests against Bald, differentially.

The suite runs with Wild as a baseline, then with Bald standing in for Wild
(scripts/wild-testsuite-linker.py, as `ld`). A test that passes with Wild and
fails with Bald is a finding (Wild-only options and wording included;
causes.txt groups those).

    scripts/difftest-wild-testsuite.py WORK [--bald PATH] [--revision REV]
        [--arch x86_64,aarch64,...|all] [--expect FILE [--update]]

WORK keeps the Wild checkout and its build, the baseline and the results.
--arch picks the architectures (default x86_64). The others run under QEMU
user mode, as Wild's own `qemu_arch` setting does. They need `qemu-ARCH`
(qemu-aarch64, qemu-riscv64, qemu-loongarch64, qemu-ppc64le) and the GNU
cross toolchain, `TRIPLE-gcc` and /usr/TRIPLE, on PATH;
scripts/provision-test-env.sh installs them.

    WORK/results-SIDE-ARCH.txt   the test logs, SIDE wild or bald
    WORK/findings.tsv     test, cause: the test passes with Wild only
    WORK/causes.txt       findings grouped by cause: Bald's first
                          diagnostic, the failed assertion, or the
                          linker-diff keys that differ
    WORK/build-bald/      each test's inputs and outputs, as the harness
                          left them

Five changes are made to Wild's harness (HARNESS_PATCHES), all switched on
only by BALD_WILD_UNDER_TEST: links that it would run in-process through
libwild go through the `wild` binary instead (so through Bald), the check
that the output's .comment names Wild is skipped, linker-diff no longer
matches input sections through empty symbol names, and it follows PLT
entries into Bald's .igot and decodes its non-IBT PLT entry. linker-diff
runs with the keys in scripts/expectations/wild-testsuite/diff-ignore.txt
ignored.

--expect FILE is the nightly gate. It fails the run when a test listed in
FILE stops passing, and when a test passes with Wild only and is not listed
in the known-failures file (--known-failures, default bald-known-failures.tsv
beside FILE: test, class, reason, tab-separated; class one of bald-bug,
noise, missing-diagnostic, unclassified). Every finding is then either fixed
or explained in a reviewed file. --update rewrites FILE with this run's
passes, drops known failures that now pass, and adds new findings to the
known-failures file as `unclassified` with their cause, for review.
"""

import argparse
import collections
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from upstream_testsuite import gate_passes, prepare_work, select_arches, write_causes

ROOT = Path(__file__).resolve().parent.parent
REVISION = "837de6ccdad9d155299e15f1b4e99eaf9a1cb0b5"
UNDER_TEST = 'std::env::var_os("BALD_WILD_UNDER_TEST").is_none()'
INTEGRATION_TESTS = "wild/tests/integration_tests.rs"
HARNESS_PATCHES = [
    (INTEGRATION_TESTS,
     "    fn can_use_wild_in_process(&self) -> bool {\n        self.linker_env.is_empty()",
     (f"    fn can_use_wild_in_process(&self) -> bool {{\n        {UNDER_TEST}\n"
      "            && self.linker_env.is_empty()")),
    (INTEGRATION_TESTS,
     "                    if !was_linked_with_wild(obj) {",
     (f"                    if !was_linked_with_wild(obj)\n                        && {UNDER_TEST}\n"
      "                    {")),
    # linker-diff locates input sections through symbols that have one name
    # in every output. An input section symbol's name is empty, and so is the
    # STT_FILE symbol GNU ld (and Bald as ld.bfd) writes before the
    # linker-made locals, while wild writes none: the section then seems to
    # sit at address 0, an "error." diff about the matching itself.
    ("linker-diff/src/asm_diff.rs",
     "            let Ok(name) = sym.name_bytes() else { continue };\n",
     ("            let Ok(name) = sym.name_bytes() else { continue };\n"
      f"            if name.is_empty() && !{UNDER_TEST} {{\n                continue;\n            }}\n")),
    # linker-diff follows a PLT entry only into .got.plt or .got. Bald keeps
    # static IRELATIVE slots in .igot (its PLT entries in .iplt); count it
    # as a GOT too, so that those calls are followed to their IFUNC and
    # checked, rather than reported as unparseable (or waived).
    ("linker-diff/src/asm_diff.rs",
     "        self.got_tables = [GOT_PLT_SECTION_NAME_STR, GOT_SECTION_NAME_STR]\n"
     "            .iter()\n",
     "        self.got_tables = [GOT_PLT_SECTION_NAME_STR, GOT_SECTION_NAME_STR, \".igot\"]\n"
     "            .iter()\n"
     f"            .filter(|name| **name != \".igot\" || !{UNDER_TEST})\n"),
    # Without IBT, Bald's 16-byte PLT entries are `jmp *slot(%rip)` and ten
    # nops, a form the x86-64 decoder does not know; decode it so that the
    # calls through it are followed and checked.
    ("linker-diff/src/x86_64.rs",
     "            {\n                const PLT_ENTRY_TEMPLATE: &[u8; PLT_ENTRY_LENGTH] = &[\n"
     "                    0x41, 0xbb,",
     f"            if !{UNDER_TEST}\n"
     "                && plt_entry[..2] == [0xff, 0x25]\n"
     "                && plt_entry[6..].iter().all(|byte| *byte == 0x90)\n"
     "            {\n"
     "                let offset = u64::from(u32_from_slice(&plt_entry[2..]));\n"
     "                return Some(PltEntry::DerefJmp((plt_base + plt_offset + 6).wrapping_add(offset)));\n"
     "            }\n\n"
     "            {\n                const PLT_ENTRY_TEMPLATE: &[u8; PLT_ENTRY_LENGTH] = &[\n"
     "                    0x41, 0xbb,"),
]


def install(source, destination):
    """Replace `destination`: cargo hard-links target/debug/wild to its deps/
    copy, so writing into it in place would change both."""
    destination.unlink(missing_ok=True)
    shutil.copy2(source, destination)


def is_script(path):
    return path.is_file() and path.read_bytes()[:2] == b"#!"


def checkout(work, revision):
    source = work / "wild"
    if not (source / ".git").exists():
        shutil.rmtree(source, ignore_errors=True)
        subprocess.run(["git", "clone", "-q", "https://github.com/wild-linker/wild.git",
                        str(source)], check=True)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=source, capture_output=True,
                          text=True, check=True).stdout.strip()
    if head != revision:
        subprocess.run(["git", "checkout", "-q", "--", "."], cwd=source, check=True)
        subprocess.run(["git", "fetch", "-q", "origin", revision], cwd=source, check=True)
        subprocess.run(["git", "checkout", "-q", revision], cwd=source, check=True)
    for name, old, new in HARNESS_PATCHES:
        harness = source / name
        text = harness.read_text()
        if new in text:
            continue
        if text.count(old) != 1:
            raise SystemExit(f"{harness}: the harness changed; update HARNESS_PATCHES")
        harness.write_text(text.replace(old, new))
    return source


def build(source):
    """The test executable and the `wild` binary it runs."""
    env = dict(os.environ, CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    wild = source / "target" / "debug" / "wild"
    real = wild.with_name("wild.real")
    # A previous run's shim in place of `wild` would look up to date; one
    # written into the hard link poisoned cargo's own copy too.
    if real.exists() and not is_script(real):
        install(real, wild)
    copies = [wild, real, *wild.parent.glob("deps/wild-*")]
    if any(is_script(path) for path in copies):
        for path in copies:
            path.unlink(missing_ok=True)
    output = subprocess.run(
        ["cargo", "test", "--no-run", "-p", "wild-linker", "--test", "integration_tests",
         "--message-format=json"], cwd=source, env=env, stdout=subprocess.PIPE, check=True,
        text=True).stdout
    tests = None
    for line in output.splitlines():
        message = json.loads(line)
        if message.get("profile", {}).get("test") and message.get("executable"):
            tests = Path(message["executable"])
    if tests is None:
        raise SystemExit("cargo built no integration_tests executable")
    install(wild, real)
    # Compiler-driver tests run `-B target/debug`, so gcc and clang run the
    # `ld` beside `wild`. The harness makes it a symlink to `wild` by absolute
    # path and keeps an existing one: in a copied WORK it went on naming the
    # original checkout's (real) wild, and those tests silently linked with
    # Wild. Point it at this checkout's `wild` by a relative link.
    ld = wild.with_name("ld")
    if ld.is_symlink() or ld.exists():
        ld.unlink()
    ld.symlink_to(wild.name)
    return tests, wild, real


ARCHES = {"x86_64": None, "aarch64": "aarch64-linux-gnu", "riscv64": "riscv64-linux-gnu",
          "loongarch64": "loongarch64-linux-gnu", "ppc64le": "powerpc64le-linux-gnu"}


def check_cross(arches):
    missing = [tool for arch in arches if ARCHES[arch]
               for tool in (f"qemu-{arch}", f"{ARCHES[arch]}-gcc", f"{ARCHES[arch]}-g++")
               if not shutil.which(tool)]
    missing += [f"/usr/{ARCHES[arch]}" for arch in arches
                if ARCHES[arch] and not Path(f"/usr/{ARCHES[arch]}").is_dir()]
    if missing:
        raise SystemExit(f"missing for the cross runs: {', '.join(missing)} "
                         "(see scripts/provision-test-env.sh)")


def run(tests, source, work, side, arch, env):
    config = work / f"test-config-{side}.toml"
    ignore = []
    if side == "bald":
        ignore = [line.split("\t")[0] for line in
                  (ROOT / "scripts" / "expectations" / "wild-testsuite" / "diff-ignore.txt")
                  .read_text().splitlines() if line.strip() and not line.startswith("#")]
    config.write_text(f"run_all_diffs = true\nllvm_tools_dir = \"/usr/bin\"\n"
                      f"diff_ignore = {json.dumps(ignore)}\n")
    build_dir = work / f"build-{side}" / arch
    shutil.rmtree(build_dir, ignore_errors=True)
    log = work / f"results-{side}-{arch}.txt"
    if ARCHES[arch]:
        env = dict(env, WILD_TEST_CROSS=arch)
    with open(log, "w") as out:
        subprocess.run([str(tests), f"elf/{arch}/"], cwd=source / "wild", stdout=out,
                       stderr=subprocess.STDOUT, check=False,
                       env=dict(os.environ, WILD_TEST_CONFIG=str(config),
                                WILD_TEST_BUILD_DIR=str(build_dir), **env))
    # Bald's outputs stay, to look into findings.
    if side == "wild":
        shutil.rmtree(build_dir, ignore_errors=True)
    return log


def verdicts(log):
    found = {}
    for line in log.read_text(errors="replace").splitlines():
        match = re.match(r"^test (\S+) +\.\.\. (ok|FAILED|ignored)", line)
        if match:
            found[match.group(1)] = match.group(2)
    return found


def failures(log):
    text = log.read_text(errors="replace")
    return dict(re.findall(r"^---- (\S+) ----\n(.*?)(?=^---- |^failures:\n    |\Z)", text,
                           re.DOTALL | re.MULTILINE))


def normal(text):
    text = re.sub(r"/\S+", "<path>", text)
    text = re.sub(r"0x[0-9a-f]+", "<n>", text)
    return re.sub(r"\d+", "#", text).strip()[:140]


def cause(block):
    if "Validation failed" in block:
        report = block.split("Validation failed", 1)[1]
        # Each difference is a key on a line of its own, then indented values.
        keys = sorted(set(re.findall(r"^([^\s:]+)$", report, re.MULTILINE)) - {"."})
        return "diff: " + ", ".join(keys)[:200]
    lines = [line.strip() for line in block.splitlines() if line.strip()]
    diagnostic = next((line for line in lines if re.match(r"bald: (error|warning)", line)), None)
    expected = re.search(r"Linker expected to report `(.*?)` on std", block)
    if expected:
        # Mostly Wild's own wording for a diagnostic Bald words differently.
        return f"message: expected `{normal(expected.group(1))}`, got " + \
            (normal(diagnostic) if diagnostic else "none")
    if diagnostic and "Unexpected output on stderr" in block:
        return "extra message: " + normal(diagnostic)
    if diagnostic:
        return "link failed: " + normal(diagnostic)
    reasons = [line for line in lines if not line.startswith(
        ("cargo run", "Relink", "To revalidate", "Caused by", "Test failed:", "-- ", "/",
         "WILD_", "Output binary assertions failed"))]
    return normal(reasons[0]) if reasons else "no reason given"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("work", type=Path)
    parser.add_argument("--bald", type=Path, default=ROOT / "target" / "release" / "bald")
    parser.add_argument("--revision", default=REVISION, help="the Wild commit to test with")
    parser.add_argument("--arch", default="x86_64",
                        help=f"comma-separated, of {', '.join(ARCHES)}, or all")
    parser.add_argument("--expect", type=Path, help="tests Bald must still pass")
    parser.add_argument("--update", action="store_true", help="rewrite --expect")
    parser.add_argument("--known-failures", type=Path,
                        help="explained findings (default: bald-known-failures.tsv beside --expect)")
    args = parser.parse_args()
    work, bald = prepare_work(args.work, args.bald)
    arches = select_arches(args.arch, ARCHES)
    check_cross(arches)
    source = checkout(work, args.revision)
    tests, wild, real = build(source)

    for arch in arches:
        stamp = work / f"results-wild-{arch}.version"
        if not stamp.exists() or stamp.read_text().strip() != args.revision:
            print(f"baseline: Wild, {arch}")
            run(tests, source, work, "wild", arch, {})
            stamp.write_text(args.revision + "\n")
    shim = wild.with_name("wild.bald")
    shim.write_text(f"#!/usr/bin/env bash\nexport BALD_WILD_BALD={bald} BALD_WILD_REAL={real}\n"
                    f"exec python3 -I {ROOT / 'scripts' / 'wild-testsuite-linker.py'} \"$@\"\n")
    shim.chmod(0o755)
    try:
        install(shim, wild)
        for arch in arches:
            print(f"candidate: Bald, {arch}")
            run(tests, source, work, "bald", arch, {"BALD_WILD_UNDER_TEST": "1"})
    finally:
        install(real, wild)

    baseline, candidate, blocks = {}, {}, {}
    for arch in arches:
        baseline.update(verdicts(work / f"results-wild-{arch}.txt"))
        candidate.update(verdicts(work / f"results-bald-{arch}.txt"))
        blocks.update(failures(work / f"results-bald-{arch}.txt"))
    findings = sorted(name for name, verdict in baseline.items()
                      if verdict == "ok" and candidate.get(name) != "ok")
    causes = {name: cause(blocks.get(name, "")) for name in findings}
    (work / "findings.tsv").write_text("".join(f"{n}\t{causes[n]}\n" for n in findings))
    grouped = collections.defaultdict(list)
    for name in findings:
        grouped[causes[name]].append(name)
    write_causes(work / "causes.txt", grouped)
    passes = lambda found: sum(v == "ok" for v in found.values())
    for arch in arches:
        def mine(found, arch=arch):
            return {n: v for n, v in found.items() if n.startswith(f"elf/{arch}/")}
        print(f"{arch:12} Wild passes {passes(mine(baseline)):4}, Bald passes "
              f"{passes(mine(candidate)):4}; {len(mine(dict.fromkeys(findings))):4} "
              "pass with Wild only")
    print(f"details: {work / 'findings.tsv'}, {work / 'causes.txt'}")

    passing = sorted(name for name, verdict in candidate.items() if verdict == "ok")
    # The gate includes architectures this run did not exercise, and tests
    # Wild itself does not pass on this host (a missing GCC LTO plug-in
    # version, say): neither says anything about Bald here.
    in_scope = lambda line: line.split("/")[1] in arches and baseline.get(line) == "ok"
    if args.expect is not None and args.expect.exists():
        unbased = [line for line in args.expect.read_text().splitlines()
                   if line and line.split("/")[1] in arches and baseline.get(line) != "ok"]
        if unbased:
            print(f"{len(unbased)} expected passes not checked: Wild does not pass them here")
    status = gate_passes(args, passing, findings, in_scope=in_scope,
                         updated=f"tests for {', '.join(arches)}")
    if args.expect is None:
        return status
    return gate_known_failures(args, findings, causes, passing, in_scope) or status


KNOWN_CLASSES = {"bald-bug", "noise", "missing-diagnostic", "unclassified"}


def read_known_failures(path):
    known = {}
    for number, line in enumerate(path.read_text().splitlines() if path.exists() else [], 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 3 or fields[1] not in KNOWN_CLASSES or not fields[2].strip():
            raise SystemExit(f"{path}:{number}: want test, class ({', '.join(sorted(KNOWN_CLASSES))}), "
                             "reason, tab-separated")
        known[fields[0]] = line
    return known


def gate_known_failures(args, findings, causes, passing, in_scope):
    """No finding goes unexplained: each is on the pass list (and so a lost
    pass) or in the known-failures file."""
    path = args.known_failures or args.expect.with_name("bald-known-failures.tsv")
    known = read_known_failures(path)
    expected = {line for line in args.expect.read_text().splitlines() if line}
    unexplained = [name for name in findings if name not in known and name not in expected]
    stale = sorted(name for name in set(known) & set(passing) if in_scope(name))
    if args.update:
        header = [line for line in (path.read_text().splitlines() if path.exists() else [])
                  if line.startswith("#")]
        rows = {name: line for name, line in known.items() if name not in stale}
        rows.update((name, f"{name}\tunclassified\t{causes[name]}") for name in unexplained)
        path.write_text("\n".join(header + [rows[name] for name in sorted(rows)]) + "\n")
        print(f"updated {path}: {len(stale)} now passing dropped, {len(unexplained)} new "
              "findings added as unclassified (review them)")
        return 0
    print(f"against {path}: {len(unexplained)} unexplained findings, {len(stale)} known "
          "failures now pass")
    for name in unexplained:
        print(f"  unexplained: {name}\t{causes[name]}")
    for name in stale:
        print(f"  now passes (drop it, or --update): {name}")
    return int(bool(unexplained))


if __name__ == "__main__":
    sys.exit(main())
