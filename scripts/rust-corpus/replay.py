"""Run a crate's recorded links with any linker, and compare what comes of them with the reference linker's."""

from collections import Counter
import errno
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

import compare
import contents
from store import ROOT, archive, base, crates, fresh, key_of, lock_of, materialise, read_json, sandbox, sha256, unpack_crate, write_json

LINK_SECONDS, TEST_SECONDS = 300, int(os.environ.get("RUST_CORPUS_TEST_SECONDS", "120"))
RUST_LLD = "/rust/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
# How much space the files that relinks are compared with may take before they are deleted and made again when needed.
CLEAN_BYTES = 1 << 30
RUN_ENV = {"PATH": "/usr/bin:/bin", "HOME": "/out/home", "LANG": "C.UTF-8"}
CORES = os.cpu_count() or 1
# Of the results. References only depend on the first part.
VERSION = f"{compare.VERSION}.{contents.VERSION}"


class Linker:
    """A linker as the sandbox sees it. `path` is None for the one that the build itself used. `extra` is added to each command."""

    def __init__(self, path=None, name=None, label=None, extra=()):
        self.path, self.name, self.label, self.extra = path, name, label, extra
        self.binds, self.env, self.reference = [], {}, path is None
        if path is None:
            self.id = "default"
        elif path == "lld":
            self.id, self.reference = "lld", True
        else:
            self.id = f"bald-{sha256(path)[:12]}"
            self.binds, self.env = [(stage(Path(path), self.id), "/L", False)], {"LD_LIBRARY_PATH": "/L"}
        self.id += (f"-as-{name}" if name else "")+"".join("-with-"+re.sub(r"[^\w=.]+", "-", arg).strip("-") for arg in extra)

    def command(self, link):
        # As plain `ld` Bald acts like LLD, but here GNU ld is the reference.
        name = self.name or {"ld": "ld.bfd"}.get(link["name"], link["name"])
        if self.path and self.path != "lld":
            return "/L/linker", name
        if name == "ld.lld" or self.path == "lld":
            return RUST_LLD, "ld.lld"
        return "/usr/bin/ld.bfd", name


def stage(path, name):
    """A copy of a program for the sandbox with the host's libraries, so that it runs whatever libc the host has."""
    folder = ROOT/"work"/"linkers"/name
    if folder.exists():
        return folder
    own = fresh(folder.with_name(f".{name}.{os.getpid()}"))
    loader = None
    for line in subprocess.run(["ldd", path], capture_output=True, text=True, check=True).stdout.splitlines():
        found = re.match(r"\s*(?:(\S+) => )?(/\S+) \(", line)
        if found and found[1]:
            shutil.copy(found[2], own/found[1])
        elif found:
            loader = found[2]
    data = bytearray(path.read_bytes())
    if loader:
        shutil.copy(loader, own/"ld.so")
        at = data.index(loader.encode()+b"\0")
        data[at:at+len(loader)] = b"/L/ld.so".ljust(len(loader), b"\0")
    (own/"linker").write_bytes(data)
    (own/"linker").chmod(0o755)
    own.rename(folder)
    return folder


def run_jobs(work, binds, jobs, parallel, settle=False):
    """Run commands in one sandbox. Returns each one's outcome. `settle` waits for what they leave running."""
    (work/"job").mkdir(exist_ok=True)
    (work/"job/jobs.json").write_text(json.dumps(dict(parallel=parallel, settle=settle, jobs=jobs)))
    (work/"out/done.json").unlink(missing_ok=True)
    (work/"out/home").mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    limit = 60+sum(job["timeout"] for job in jobs)
    code, text = sandbox(base(), [(work/"out", "/out", True), (work/"job", "/job", False), (here/"guest", "/shim", False), *binds],
                         ["/usr/bin/python3", "/shim/run-jobs"], RUN_ENV, timeout=limit)
    done = work/"out/done.json"
    if code != 0 or done.is_symlink() or not done.exists():
        raise RuntimeError(f"the sandbox stopped with {code}: {text[-2000:]}")
    outcomes = {one["id"]: one for one in json.loads(done.read_text())}
    # A link that a full disk stopped says nothing about the linker.
    if any("out" in job and outcomes[job["id"]]["code"] != 0 and os.strerror(errno.ENOSPC) in outcomes[job["id"]]["text"] for job in jobs):
        raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC))
    return outcomes


def link_jobs(unit, linker, numbers, place="/out/{number}", extra=(), env=()):
    """The commands for some links. `place` is a pattern for the directory of each file: `number` is the link, `out` its original path."""
    jobs = []
    for number in numbers:
        link = unit["links"][number]
        folder = place.format(number=number, out=key_of(link["out"])[:16])
        exe, name = linker.command(link)
        output = f"{folder}/{os.path.basename(link['out'])}"
        jobs.append(dict(id=str(number), exe=exe, argv=[name, *compare.history.elsewhere(link["argv"], output), *linker.extra, *extra], cwd="/", mkdir=folder,
                         env={**RUN_ENV, **linker.env, **dict(env)}, timeout=LINK_SECONDS, out=output))
    return jobs


def search_directories(unit, numbers, root):
    """Make the directories that links search. rustc makes an empty one for each link, and Bald looks whether it is there."""
    for number in numbers:
        for arg in unit["links"][number]["argv"]:
            if arg.startswith("-L/w/"):
                (root/arg[3:]).mkdir(parents=True, exist_ok=True)


def links_of(unit, linker, work, numbers):
    """Link some of a unit's links. Returns the outcome of each, with its file on the host under `file`."""
    forest = fresh(work/"w")
    files = {}
    for number in numbers:
        files |= unit["links"][number]["files"]
    materialise(files, work)
    search_directories(unit, numbers, work)
    jobs = link_jobs(unit, linker, numbers)
    done = run_jobs(work, [(forest, "/w", False), *linker.binds], jobs, max(1, CORES//2))
    fresh(forest).rmdir()
    for job in jobs:
        one = done[job["id"]]
        path = work/job["out"].lstrip("/")
        one["file"] = path if one["code"] == 0 and path.is_file() and not path.is_symlink() else None
    return done


def groups(unit):
    """The links whose inputs do not share a path with other contents: all, or those after each edit."""
    start = 0
    for end in unit["states"]:
        yield range(start, end)
        start = end


def warnings(text):
    return sorted({re.sub(r"\S*/|\d+", "", line).split(":", 1)[-1].strip() for line in text.splitlines() if "warning" in line})


def lines_memo(sha):
    return ROOT/"memo"/"lines"/sha[:2]/f"{sha}.json"


def source_lines(unit, work, rows, done):
    """Ask addr2line for the source lines of some functions in up to two of the crate's programs, which `links_of` left in `work`.

    Returns them by link and function. A debugger and a backtrace find lines in the same way.
    """
    chosen = [number for number, row in rows.items() if "sha" in row and not re.search(r"/build_script|\.so$", unit["links"][int(number)]["out"])]
    chosen.sort(key=lambda number: key_of(unit["links"][int(number)]["out"]))
    memos = {number: lines_memo(rows[number]["sha"]) for number in chosen[:2]}
    jobs, names = [], {}
    for number, memo in memos.items():
        if not memo.exists():
            names[number] = compare.functions(done[number]["file"], 300)
            jobs.append(dict(id=number, argv=["/usr/bin/addr2line", "-f", "-i", "-p", "-a", "-e", "/"+str(done[number]["file"].relative_to(work)),
                                              *(hex(address) for _, address in names[number])], cwd="/", env=RUN_ENV, timeout=120))
    for number, one in run_jobs(work, [], jobs, 2).items() if jobs else ():
        answers = re.split(r"^0x[0-9a-f]+: ", one["text"], flags=re.M)[1:]
        # Without debug information the answer is a symbol's name, for which linkers choose among several at an address.
        write_json(memos[number], {name: answer if re.search(r":[1-9]\d*\b", answer) else "none" for (name, _), answer in zip(names[number], answers)})
    return {number: read_json(memo) for number, memo in memos.items()}


def still_differ(names, ours, theirs, work):
    """The first few of some functions for which addr2line gives other lines in one file than in the other when asked for each alone.

    What it answers can depend on what it was asked before. Code that the link discarded seems to be at address 0, and can be so
    large that functions seem to be in it.
    """
    (work/"out").mkdir(exist_ok=True)
    jobs, places = [], {}
    for which, path in dict(ours=ours, theirs=theirs).items():
        shutil.copyfile(path, work/"out"/f"lines-{which}")
        least = compare.discarded(path)
        places[which] = {name: address for name, address in compare.functions(path, 300) if address >= least}
    chosen = [name for name in names if all(name in found for found in places.values())][:8]
    for number, name in enumerate(chosen):
        jobs += [dict(id=f"{number}-{which}", argv=["/usr/bin/addr2line", "-f", "-i", "-p", "-e", f"/out/lines-{which}", hex(places[which][name])],
                      cwd="/", env=RUN_ENV, timeout=120) for which in places]
    done = run_jobs(work, [], jobs, 2) if jobs else {}
    return [name for number, name in enumerate(chosen)
            if len({done[f"{number}-{which}"]["text"].partition(" at ")[2] for which in places}) > 1]


def outcome(done, pool, unit, work):
    """What a linker made of each link: the hash of the file, the digest of its facts, some source lines, and what is wrong with it."""
    result = {}
    for number, one in done.items():
        row = dict(code=one["code"], seconds=one["seconds"], warnings=warnings(one["text"]))
        if one["file"]:
            row["sha"], row["size"] = sha256(one["file"]), one["file"].stat().st_size
            memo = ROOT/"memo"/f"{compare.VERSION}"/row["sha"][:2]/f"{row['sha']}.json"
            if not memo.exists():
                write_json(memo, pool.submit(compare.examine, one["file"]).result())
            row |= read_json(memo)
        else:
            row["error"] = one["text"][-2000:]
        result[number] = row
    for number, lines in source_lines(unit, work, result, done).items():
        result[number]["lines"] = lines
    return result


# Tests

def programs(unit, state):
    """The links of the state whose files Cargo runs or gives a second name, by path."""
    group = list(groups(unit))[state] if state < len(unit["states"]) else range(0)
    # The last link of a path is the file that the build left there. After an edit, an unchanged program stays.
    return {unit["links"][number]["out"]: number for number in range(0, group.stop)}


def test_jobs(unit, state):
    outs, jobs = programs(unit, state), []
    for i, test in enumerate(unit["tests"]):
        if test["argv"][0] in outs:
            jobs.append(dict(id=f"test {os.path.basename(test['argv'][0]).rsplit('-', 1)[0]}#{i}", argv=test["argv"], cwd=test["cwd"], env=test["env"],
                             timeout=TEST_SECONDS))
    env = {**RUN_ENV, "HOME": "/w/home", "LD_LIBRARY_PATH": "/rust/lib"}
    for path in sorted(outs):
        if ".so" in os.path.basename(path):
            jobs.append(dict(id=f"load {short(path)}", argv=["/usr/bin/python3", "-c", "import ctypes, sys; ctypes.CDLL(sys.argv[1], 2)", path], cwd="/w", env=env, timeout=20))
        elif unit["mode"] not in ("static", "musl"):
            jobs.append(dict(id=f"libraries {short(path)}", argv=[path], cwd="/w", timeout=20,
                             env={**env, "LD_TRACE_LOADED_OBJECTS": "1", "LD_BIND_NOW": "1", "LD_WARN": "1"}))
    for path in sorted(unit["second"]):
        if unit["second"][path] in outs and ".so" not in path and os.path.dirname(path) != "/w/target/debug/deps":
            for flag in ("--version", "--help"):
                jobs.append(dict(id=f"{os.path.basename(path)} {flag}", argv=[path, flag], cwd="/w/home", env=env, timeout=20))
    return jobs


def short(path):
    """A name for a file of the build that no other file has: its package, a hash and its own name."""
    return re.sub(r"^/w/target/|\b(?:debug|release|build|out)/", "", path)


def verdict(job, one):
    """What to compare of a program's run."""
    text, results = one["text"], {}
    if job["id"].startswith("test "):
        # Tests of terminal programs leave escape sequences in front of these lines.
        text = re.sub(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\)|[=>78])", "", text)
        for name, result in re.findall(r"^test (.+?)(?: - should panic)? \.\.\. (?:.*?)(ok|FAILED|ignored)\b", text, re.M):
            results[name] = result
        return dict(code=one["code"], tests=results)
    if job["id"].startswith("libraries "):
        return dict(code=one["code"], text=sorted(re.sub(r" \(0x[0-9a-f]+\)", "", line).strip() for line in text.splitlines()))
    return dict(code=one["code"], text=re.sub(r"0x[0-9a-f]+", "0x", text)[:4000])


def run_tests(unit, work, files, jobs):
    """Run programs in a copy of the crate's directory. `files` gives the host's file for each path of a program."""
    pin = crates()[unit["name"]]
    tree = fresh(work/"run")
    (tree/"home").mkdir()
    (tree/"src").mkdir()
    unpack_crate(pin["sha256"], unit["name"], pin["version"], tree/"src"/unit["source"])
    (tree/"src"/unit["source"]/"Cargo.lock").write_text(lock_of(unit["name"]))
    if unit["extra"]:
        materialise({path.replace("/w/", "/run/", 1): sha for path, (sha, _) in unit["extra"].items()}, work, copy=True)
        for path, (_, mode) in unit["extra"].items():
            (tree/path.removeprefix("/w/")).chmod(mode)
    second = {path: files[out] for path, out in unit["second"].items() if out in files}
    for path, file in [*files.items(), *second.items()]:
        if path.startswith("/w/"):
            target = tree/path.removeprefix("/w/")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, target)
            target.chmod(0o755)
    done = run_jobs(work, [(tree, "/w", True)], jobs, max(1, CORES//2))
    shutil.rmtree(tree, ignore_errors=True)
    return {job["id"]: verdict(job, done[job["id"]]) for job in jobs}


def test_unit(unit, work, state, rows, files, only=None):
    """The outcome of a unit's programs, from an earlier run if their bytes and all that they see were the same."""
    outs = programs(unit, state)
    jobs = [job for job in test_jobs(unit, state) if only is None or job["id"] in only]
    if not jobs:
        return {}
    known = key_of([unit["name"], unit["mode"], unit["base"], jobs, unit["extra"], {out: rows[str(n)].get("sha") for out, n in outs.items() if str(n) in rows}])
    memo = ROOT/"memo"/"tests"/known[:2]/f"{known}.json"
    if only is None and memo.exists():
        return read_json(memo)
    result = run_tests(unit, work, {out: files[str(n)] for out, n in outs.items() if files.get(str(n))}, jobs)
    if only is None:
        write_json(memo, result)
    return result


def differing(ours, theirs):
    """The programs, and the tests in them, whose outcome differs."""
    for name in sorted(theirs):
        a, b = ours.get(name), theirs[name]
        if a == b or b["code"] == "timeout":
            continue
        if a and name.startswith("libraries ") and a["code"] == b["code"] and set(a["text"]) <= set(b["text"]):
            # Whether a library may be missing is a matter of the facts.
            continue
        if a is None or "tests" not in b:
            yield name, f"{str(a)[:600]}, not {str(b)[:600]}"
            continue
        wrong = [test for test in sorted(a["tests"].keys() | b["tests"].keys()) if a["tests"].get(test) != b["tests"].get(test)]
        if wrong or a["code"] != b["code"]:
            yield name, f"exit {a['code']}, not {b['code']}; " + ", ".join(f"{test}: {a['tests'].get(test)}, not {b['tests'].get(test)}" for test in wrong[:10])


# Units

def tested_state(unit):
    return len(unit["states"])-1


def unit_key(unit):
    """What a result depends on besides the linker: the recorded links, and the programs that are run."""
    return key_of([unit["base"], unit["links"], unit["extra"], test_jobs(unit, tested_state(unit))])


def reference(unit, linker, pool, work):
    """The reference linker's outcome, which is computed once."""
    path = ROOT/"refs"/linker.id/unit["name"]/f"{unit['mode']}.json.gz"
    if path.exists():
        kept = read_json(path)
        if kept["version"] == compare.VERSION and kept["unit"] == unit_key(unit):
            return kept
    rows, files = {}, {}
    for i, group in enumerate(groups(unit)):
        place = work/f"ref{i}"
        done = links_of(unit, linker, place, group)
        rows |= outcome(done, pool, unit, place)
        files |= {number: one["file"] for number, one in done.items()}
    tests = test_unit(unit, work, tested_state(unit), rows, files)
    for i in range(len(unit["states"])):
        fresh(work/f"ref{i}").rmdir()
    kept = dict(version=compare.VERSION, unit=unit_key(unit), links=rows, tests=tests)
    write_json(path, kept)
    return kept


def same_contents(unit, against, pool, work, rows, files, theirs):
    """Compare the code and data of our files with the reference's, which is linked again for that, unless both had the same bytes before.

    Returns what `contents.examine` says of each link.
    """
    memos = {}
    for number, row in rows.items():
        other = theirs["links"][number]
        if "sha" in row and "sha" in other:
            memos[number] = ROOT/"memo"/f"contents-{contents.VERSION}"/row["sha"][:2]/f"{row['sha']}-{other['sha']}.json"
    for numbers in groups(unit):
        chosen = [number for number in numbers if str(number) in memos and not memos[str(number)].exists()]
        if chosen:
            place = work/"again"
            jobs = {number: pool.submit(contents.examine, files[number], one["file"]) for number, one in links_of(unit, against, place, chosen).items() if one["file"]}
            for number, job in jobs.items():
                write_json(memos[number], job.result())
            fresh(place).rmdir()
    return {number: read_json(memo) for number, memo in memos.items() if memo.exists()}


def judge(unit, linker, against, pool, work, keep):
    """Test one linker with one unit."""
    started = time.time()
    theirs = reference(unit, against, pool, work)
    rows, files, problems, linking = {}, {}, [], time.time()
    for i, group in enumerate(groups(unit)):
        done = links_of(unit, linker, work/f"ours{i}", group)
        rows |= outcome(done, pool, unit, work/f"ours{i}")
        files |= {number: one["file"] for number, one in done.items()}
    linking = time.time()-linking
    same = same_contents(unit, against, pool, work, rows, files, theirs)
    for number, row in rows.items():
        other, out = theirs["links"][number], short(unit["links"][int(number)]["out"])
        if row["code"] != other["code"]:
            problems.append((out, "link", f"exit {row['code']}, not {other['code']}: {row.get('error', '')[:600]}"))
            continue
        if row["code"] != 0:
            continue
        rules = {rule for rule, _ in other["broken"]}
        problems += [(out, f"invalid: {rule}", text[:400]) for rule, text in row["broken"] if rule not in rules]
        if row["warnings"] != other["warnings"]:
            problems.append((out, "warnings", f"{row['warnings'][:4]}, not {other['warnings'][:4]}"))
        kinds = {kind for kind in row["facts"].keys() | other["facts"].keys() if row["facts"].get(kind) != other["facts"].get(kind)}
        if against.path is None and unit["links"][int(number)]["name"] != "ld.lld":
            kinds -= compare.LOOSE_IN_GNU
        lines, right = row.get("lines", {}), other.get("lines", {})
        # Functions that were folded into one have one address, for which addr2line chooses any of them.
        folded = any(arg.startswith("--icf") for arg in against.extra)
        # The first name is of a symbol, and addr2line also chooses among those that the compiler gave one function.
        some = [name for name in lines.keys() & right.keys() if lines[name].partition(" at ")[2] != right[name].partition(" at ")[2] and not folded]
        again = None
        if some:
            again = links_of(unit, against, work/"again", [int(number)])[number]["file"]
            some = still_differ(sorted(some), files[number], again, work)
        if some:
            problems.append((out, "source lines", f"{len(some)} of {len(lines)}: "+"; ".join(f"{name}: {lines[name]!r}, not {right[name]!r}" for name in sorted(some)[:4])))
        before = len(problems)-bool(some)
        if same.get(number, {}).get("differ"):
            problems.append((out, "contents", f"{same[number]['differ']} of {same[number]['compared']}: "+"; ".join(f"{name}: {text}" for name, text in same[number]["first"])))
        if kinds or some or len(problems) > before:
            again = again or links_of(unit, against, work/"again", [int(number)])[number]["file"]
            problems += [(out, f"facts: {kind}", text[:1500]) for kind, text in compare.difference(files[number], again, folded) if kind in kinds]
            if keep:
                for name, file in (("ours", files[number]), ("theirs", again)) if len(problems) > before else ():
                    (keep/f"{number}-{os.path.basename(out)}").mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(file, keep/f"{number}-{os.path.basename(out)}"/name)
    relinks = None
    if len(unit["states"]) > 1 and not linker.reference:
        relinks, latest, wrong = relink(unit, linker, work)
        files |= latest
        problems += wrong
    state = tested_state(unit)
    if relinks is None:
        tests = test_unit(unit, work, state, rows, files)
    else:
        tests = test_unit(unit, work, state, {number: dict(sha=sha256(file)) for number, file in files.items() if file}, files)
    problems += recheck(unit, linker, against, work, state, rows, files, tests, theirs)
    counts = Counter(result for one in tests.values() for result in one.get("tests", {}).values())
    return dict(version=VERSION, unit=theirs["unit"], problems=problems, seconds=round(time.time()-started, 2), linking=round(linking, 2), relinks=relinks,
                links={number: {key: row[key] for key in ("sha", "size", "seconds") if key in row} for number, row in rows.items()},
                reference_seconds=round(sum(row["seconds"] for row in theirs["links"].values()), 2), tests=dict(counts), programs=len(tests))


def steadily(name, ours, theirs):
    """How a program's runs differ if none of ours ends like any of theirs. A test, or an exit status, that ever ends alike with both is flaky."""
    pairs = [(one, other) for one in ours for other in theirs]
    texts = [text for one, other in pairs for _, text in differing({name: one}, {name: other})]
    if len(texts) < len(pairs):
        return None
    if "tests" not in ours[0]:
        return texts[0]
    ends = [[{"exit status": one["code"], **one["tests"]} for one in pair] for pair in pairs]
    always = [test for test in sorted({test for pair in ends for one in pair for test in one}) if all(a.get(test) != b.get(test) for a, b in ends)]
    return f"{texts[0]}; always: {always[:10]}" if always else None


def recheck(unit, linker, against, work, state, rows, files, tests, theirs):
    """Run what differs three to ten more times with both linkers' files. What still never agrees is a difference."""
    wrong = dict(differing(tests, theirs["tests"]))
    if not wrong:
        return []
    group = sorted(set(programs(unit, state).values()))
    other = {}
    for numbers in groups(unit):
        chosen = [number for number in numbers if number in group]
        if chosen:
            other |= {number: one["file"] for number, one in links_of(unit, against, work/f"other{numbers.start}", chosen).items()}
    seen, result = {name: ([], []) for name in wrong}, []
    # Tests that often fail can do so three times with one linker only.
    for rounds in (3, 7):
        for _ in range(rounds):
            for side, those in enumerate((files, other)):
                for name, one in test_unit(unit, work, state, rows, those, only=set(seen)).items():
                    seen[name][side].append(one)
        result = [(name, "run", text) for name, runs in seen.items() if (text := steadily(name, *runs))]
        seen = {name: seen[name] for name, _, _ in result}
        if not seen:
            break
    return result


def changes(count):
    """An order of the states in which each follows each other one, and the last comes last."""
    order, left = [0], {(a, b) for a in range(count) for b in range(count) if a != b}

    def walk():
        if not left:
            return True
        here = order[-1]
        for there in sorted(range(count), key=lambda state: (state-here-1) % count):
            if (here, there) in left:
                left.remove((here, there))
                order.append(there)
                if walk():
                    return True
                order.pop()
                left.add((here, there))
        return False
    walk()
    return [*order, count-1] if order[-1] != count-1 else order


def relink(unit, linker, work):
    """Link a unit's states one after another through Bald's cache, and compare each file with a full link of its inputs."""
    place, problems, routes, full = fresh(work/"history"), [], Counter(), {}
    order = changes(len(unit["states"]))
    groups_, present = list(groups(unit)), {}
    # Only a program that every edit links again has a history.
    again = set.intersection(*({unit["links"][n]["out"] for n in group} for group in groups_))
    latest = {}
    for step, state in enumerate(order):
        numbers = [n for n in groups_[state] if unit["links"][n]["out"] in again]
        files = {}
        for number in numbers:
            files |= unit["links"][number]["files"]
        materialise({path: sha for path, sha in files.items() if present.get(path) != sha}, place, copy=True)
        present |= files
        search_directories(unit, numbers, place)
        binds = [(place/"w", "/w", False), *linker.binds]
        settings = {"BALD_INTERNAL_REPLACE_SPACING": "0"}
        jobs = link_jobs(unit, linker, numbers, "/out/{out}", ["--incremental", "--stats"], settings)
        live = run_jobs(place, binds, jobs, max(1, CORES//2), settle=True) if numbers else {}
        clean = link_jobs(unit, linker, numbers, "/out/clean{number}", ["--incremental"], {**settings, "BALD_CACHE": "0"})
        if numbers and str(numbers[0]) not in full:
            full |= run_jobs(place, binds, clean, max(1, CORES//2))
        for job, other in zip(jobs, clean):
            ours, theirs = live[job["id"]], full[job["id"]]
            paths = [place/path.lstrip("/") for path in (job["out"], other["out"])]
            said = [line for line in ours["text"].splitlines() if re.search("re-place|(null|patch|replace)-link: |declined|strategy", line)]
            taken = re.sub(r":\s+N\.N ms.*", "", compare.history.route(said))
            routes[taken if re.search("(null|patch|replace)-link", " ".join(said)) else f"full link: {taken}"] += 1
            if ours["code"] != theirs["code"]:
                problems.append((short(unit["links"][int(job["id"])]["out"]), "relink", f"step {step}: exit {ours['code']}, not {theirs['code']}: {ours['text'][-600:]}"))
            elif ours["code"] == 0 and sha256(paths[0]) != sha256(paths[1]):
                problems += [(short(unit["links"][int(job["id"])]["out"]), f"relink: {kind}", f"step {step}: {text[:1000]}")
                             for kind, text in compare.history.compare(paths[0], paths[1], [], None, [])]
            latest[job["out"]] = (job["id"], paths[0])
        if sum(path.stat().st_size for path in (place/"out").glob("clean*/*")) > CLEAN_BYTES:
            for path in (place/"out").glob("clean*"):
                shutil.rmtree(path)
            full = {}
    return dict(routes), dict(latest.values()), problems
