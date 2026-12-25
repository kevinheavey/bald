#!/usr/bin/env python3
"""Build consecutive commits of a project over each other, linked through Bald's cache.

    scripts/replay-git-history.py PROJECT --bald target/release/bald --work DIR \\
        --count 60 --setup 'cmake -S . -B ../b -G Ninja' \\
        --build 'cmake --build ../b' --test '../b/prog --selftest'

PROJECT is a Git clone; it is cloned again into DIR. The commands run there with $TOOLS, a
directory with `ld`, `ld.bfd` and `ld.lld`, which the build has to use: `gcc -B$TOOLS` or
`clang --ld-path=$TOOLS/ld.lld`. They stand for this script, which links twice, through the
cache and from scratch, and compares the two ELF files: the loader's view, the symbols, the
unwind records, the warnings and, with --checker, what LinkReferenceCompare
(scripts/build-link-checkers.sh) says of the inputs. PE files are compared by scripts/pe_facts.py,
and by PeLinkMeaningReplay as the checker (clanker-docs/pe-link-meaning.md). After every tenth commit the history
goes back some commits and forward again, as a bisection does.

A test that fails runs again with the clean files in place of the others. `test failed only
when patched` is a bug, `test failed in both` is the project's own. Files that differ are
kept in DIR/log/bad. See clanker-docs/elf-relink-histories.md.
"""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from elf_facts import Elf
from elf_verify import check
from incremental_elf_oracle import loader_view
import pe_facts
import pe_verify

LINKERS = ("ld", "ld.bfd", "ld.lld")


def output_of(args):
    for i, arg in enumerate(args):
        if arg == "-o" and i+1 < len(args):
            return args[i+1]
        if arg.startswith("--output="):
            return arg[9:]
        if arg.startswith("-o") and not arg.startswith(("-oformat", "-omagic")):
            return arg[2:]
    return "a.out"


def expand(args):
    for arg in args:
        if arg.startswith("@") and os.path.exists(arg[1:]):
            yield from expand(shlex.split(Path(arg[1:]).read_text()))
        else:
            yield arg


def elsewhere(args, output):
    """The same link with another output, and without its other files."""
    kept, args = [], iter(args)
    for arg in args:
        if arg in ("-o", "-Map", "--dependency-file"):
            next(args)
        elif not re.match(r"--output=|--?Map=|--dependency-file=|-o(?!format|magic)", arg):
            kept.append(arg)
    return [*kept, "-o", str(output)]


def symbols(elf):
    table = next((s for s in elf.sections if s["type"] == 2), None)
    return elf.symbols(table)[1:] if table else []


def named(elf):
    """The symbols without places. Labels that the compiler numbers can be another file's."""
    skip = re.compile(r"GCC_except_table\d|\$[a-z]")
    return Counter((s["name"], s["type"], s["bind"], s["vis"], s["size"] if s["type"] in (1, 2, 6, 10) else 0, not s["shndx"])
                   for s in symbols(elf) if s["name"] and s["type"] != 4 and not skip.match(s["name"]))


def unwinding(elf):
    """Each function's name with its unwind record's length and instructions."""
    header = next((s for s in elf.sections if s["name"] == ".eh_frame_hdr"), None)
    if not header:
        return Counter()

    def place(address):
        section = next(s for s in elf.sections if s["flags"] & 2 and s["addr"] <= address < s["addr"]+s["size"])
        return address-section["addr"]+section["offset"]
    rows = {}
    for i in range(elf.u("I", header["offset"]+8)[0]):
        start, record = elf.u("ii", header["offset"]+12+8*i)
        at = place(record+header["addr"])
        size, back = elf.u("II", at)
        body = at+16
        personal = None
        if elf.data[at+4-back+9:at+4-back+10] == b"z":
            data = elf.data[body+1:body+1+elf.data[body]]
            personal, body = (len(data), any(data)), body+1+len(data)
        rows[start+header["addr"]] = (elf.u("I", at+12)[0], personal, elf.data[body:at+4+size].rstrip(b"\0"))
    return Counter((s["name"], s["size"], rows.get(s["value"])) for s in symbols(elf) if s["type"] == 2 and s["shndx"] and s["size"])


def compare(live, clean, flavor, args, checker, unchecked):
    """What is wrong with the file linked through the cache. Why the checker says nothing of it goes to `unchecked`."""
    pe = live.read_bytes().startswith(b"MZ")
    if pe:
        usual = {rule for rule, _ in pe_verify.check(clean)}
        yield from ((f"invalid {rule}", message) for rule, message in pe_verify.check(live) if rule not in usual)
        ours, theirs = (pe_facts.views(path.read_bytes()) for path in (live, clean))
        for what, view in ours.items():
            # A patch can leave a symbol for the jump to a function that moved.
            lacks = theirs[what]-view if what == "symbols" else view != theirs[what]
            if lacks:
                yield what, str(lacks if what == "symbols" else f"{view}, not {theirs[what]}")[:2000]
    else:
        yield from compare_elf(live, clean)
    if checker:
        args = [Path(sys.argv[0]).name if pe else f"--flavor={flavor}", *args]
        said = [subprocess.run([checker, path, *args], capture_output=True, text=True, errors="replace") for path in (live, clean)]
        if said[1].returncode:
            unchecked.append((said[1].stderr or said[1].stdout)[:300])
        elif said[0].returncode:
            yield "inputs", (said[0].stderr or said[0].stdout)[-1000:]


def compare_elf(live, clean):
    def kinds(path):
        return {re.sub(r"0x[0-9a-f]+", "", str(problem)): problem for problem in check(path)}
    broken, usual = kinds(live), kinds(clean)
    yield from (("invalid", problem) for kind, problem in broken.items() if kind not in usual)
    files = [Elf(path.read_bytes()) for path in (live, clean)]
    views = [("loader", loader_view), ("symbols", named)]
    if files[0].machine in (62, 183):
        views.append(("unwinding", unwinding))
    for what, view in views:
        ours, theirs = map(view, files)
        # A patch can leave a symbol for the jump to a function that moved.
        lacks = theirs-ours if isinstance(ours, Counter) else ours != theirs
        if lacks:
            some = [sorted(map(repr, list(a-b)))[:8] for a, b in ((theirs, ours), (ours, theirs))]
            yield what, f"missing {some[0]}, extra {some[1]}"


def warnings(text, output, clean):
    return Counter(line for line in text.replace(str(clean), output).splitlines()
                   if "warning" in line and "declined" not in line)


def link():
    """Stand for the linker in a build."""
    name, argv = Path(sys.argv[0]).name, sys.argv[1:]
    log, bald, checker = (os.environ.get(f"REPLAY_{key}") for key in ("LOG", "BALD", "CHECKER"))
    args = list(expand(argv))
    output = output_of(args)
    probe = output == "/dev/null" or "conftest" in output or any(arg in ("-v", "-V", "--version", "--help", "-r") for arg in args)
    if not log or probe:
        os.execve(bald, [name, *argv], {**os.environ, "BALD_CACHE": "0"})
    flags = os.environ["REPLAY_LDFLAGS"].split()
    env = {**os.environ, "BALD_INTERNAL_REPLACE_SPACING": "0"}
    live = subprocess.run([name, *flags, *argv, "--stats"], executable=bald, env=env, capture_output=True, text=True, errors="replace")
    kept = Path(log)/"clean"/os.path.abspath(output).replace("/", "%")
    kept.parent.mkdir(exist_ok=True)
    clean = Path(log)/str(os.getpid())/Path(output).name
    clean.parent.mkdir()
    again = [*flags, *elsewhere(args, clean)]
    response = clean.parent/"arguments"
    response.write_text("\n".join('"'+arg.replace("\\", "\\\\").replace('"', '\\"')+'"' for arg in again))
    fresh = subprocess.run([name, f"@{response}"], executable=bald, env={**env, "BALD_CACHE": "0"}, capture_output=True, text=True, errors="replace")
    problems, unchecked, same = [], [], None
    if live.returncode != fresh.returncode:
        problems.append(("status", f"{live.returncode}, not {fresh.returncode}: {live.stderr[-1000:]}{fresh.stderr[-1000:]}"))
    elif live.returncode == 0:
        said = [warnings(text, output, clean) for text in (live.stderr, fresh.stderr)]
        if said[0] != said[1]:
            problems.append(("warnings", f"missing {said[1]-said[0]}, extra {said[0]-said[1]}"))
        same = Path(output).read_bytes() == clean.read_bytes()
        if not same:
            flavor = "ld.lld" if name == "ld.lld" else "ld.bfd"
            problems += compare(Path(output), clean, flavor, again[:-2], checker, unchecked)
    said = [line for line in live.stderr.splitlines() if re.search("re-place|(null|patch|replace)-link: |declined|strategy", line)]
    sizes = [(at.st_size, at.st_blocks*512) for at in (os.stat(path) for path in (output, clean) if live.returncode == 0)]
    with open(Path(log)/"links.jsonl", "a") as file:
        file.write(json.dumps(dict(step=os.environ["REPLAY_STEP"], output=output, same=same, sizes=sizes, route=said, problems=problems, unchecked=unchecked))+"\n")
    if problems:
        bad = Path(log)/"bad"/f"{os.environ['REPLAY_STEP']}-{Path(output).name}-{os.getpid()}"
        bad.mkdir(parents=True)
        for path, to in ((output, "live"), (clean, "clean"), (response, "arguments")):
            if os.path.exists(path):
                shutil.copy2(path, bad/to)
        (bad/"problems").write_text("\n".join(f"{kind}: {text}" for kind, text in problems))
    if live.returncode == 0:
        clean.replace(kept)
    shutil.rmtree(clean.parent)
    sys.stderr.write(fresh.stderr if live.returncode == 0 else live.stderr)
    sys.exit(live.returncode)


def route(said):
    """The kind of a link, for counting."""
    text = "\n".join(said)
    if "null-link" in text:
        return "null link"
    if "patch-link" in text:
        return "patched in place"
    if "replace-link: " in text:
        return "patched"
    reason = next((line for line in said if "declined" in line or "not tried" in line), "bald: full link")
    return re.sub(r"\d+", "N", reason.removeprefix("bald: "))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("project", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="a new directory for the clone, the files and the log")
    parser.add_argument("--build", required=True)
    parser.add_argument("--setup")
    parser.add_argument("--test")
    parser.add_argument("--range", default="HEAD", help="the last commit, or a range as for git rev-list")
    parser.add_argument("--count", type=int, default=60)
    parser.add_argument("--ldflags", default="--incremental")
    parser.add_argument("--checker", type=Path, help="LinkReferenceCompare or PeLinkMeaningReplay")
    parser.add_argument("--seconds", type=float, default=1800, help="start no further commit after this long")
    options = parser.parse_args()
    work = options.work.resolve()
    work.mkdir(parents=True)
    source, tools, log = work/"source", work/"tools", work/"log"
    tools.mkdir()
    log.mkdir()
    for name in LINKERS:
        (tools/name).symlink_to(Path(__file__).resolve())
    subprocess.run(["git", "clone", "-q", options.project.resolve(), source], check=True)
    env = {**os.environ, "TOOLS": str(tools), "REPLAY_BALD": str(options.bald.resolve()), "REPLAY_LDFLAGS": options.ldflags,
           "REPLAY_CHECKER": str(options.checker.resolve()) if options.checker else "", "XDG_CACHE_HOME": str(work/"cache")}

    def git(*args):
        return subprocess.run(["git", *args], cwd=source, check=True, capture_output=True, text=True).stdout

    def shell(command, step, compared=False):
        more = {"REPLAY_LOG": str(log), "REPLAY_STEP": step} if compared else {}
        with open(log/"output", "a") as file:
            file.write(f"\n== {step}: {command}\n")
            file.flush()
            return subprocess.run(["bash", "-c", command], cwd=source, env={**env, **more}, stdin=subprocess.DEVNULL, stdout=file, stderr=file).returncode
    revisions = git("rev-list", "--reverse", "--first-parent", options.range).split()[-options.count:]
    steps = []
    for i, revision in enumerate(revisions):
        steps.append(revision)
        if i % 10 == 9:
            steps += [revisions[i-7], revisions[i-2], revision]
    started, failed = time.time(), 0
    for i, revision in enumerate(steps):
        if time.time()-started > options.seconds:
            print(f"stopped before step {i} of {len(steps)}")
            break
        step = f"{i:03}-{revision[:9]}"
        git("checkout", "-q", "-f", revision)
        if i == 0 and options.setup and shell(options.setup, step):
            sys.exit(f"--setup failed: see {log}/output")
        if shell(options.build, step, compared=True):
            print(step, "build failed")
        elif options.test and shell(options.test, step):
            # A mount that only the test sees leaves the times of the real files alone.
            files = [(file, file.name.replace("%", "/")) for file in (log/"clean").iterdir()]
            mounts = "".join(f"mount --bind {shlex.quote(str(file))} {shlex.quote(path)} && " for file, path in files if os.path.exists(path))
            both = shell(f"unshare -rm bash -c {shlex.quote(mounts+'{ '+options.test+chr(10)+'}')}", step)
            failed += not both
            print(step, "test failed in both" if both else "test failed only when patched")
    links = [json.loads(line) for line in (log/"links.jsonl").open()] if (log/"links.jsonl").exists() else []
    for kind, count in Counter(route(link["route"]) for link in links).most_common():
        print(f"{count:6} {kind}")
    for i, what in enumerate(("through the cache", "clean")):
        long, stored = (sum(link["sizes"][i][k] for link in links if link["sizes"]) for k in (0, 1))
        print(f"{long/1e6:9.1f} MB of files {what}, {stored/1e6:.1f} MB on the disk, for all links together")
    for why, count in Counter(link["unchecked"][0] for link in links if link["unchecked"]).items():
        print(f"{count:6} not compared by the checker, which refuses the clean file too: {why.splitlines()[0]}")
    wrong = [link for link in links if link["problems"]]
    for one in wrong:
        print(one["step"], one["output"], *(f"\n    {kind}: {text[:300]}" for kind, text in one["problems"]))
    print(f"{len(links)} links, {len(wrong)} with differences, {failed} tests failed only when patched")
    sys.exit(bool(wrong or failed or not links))


if __name__ == "__main__":
    link() if Path(sys.argv[0]).name in LINKERS else main()
