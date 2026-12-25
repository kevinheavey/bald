#!/usr/bin/env python3
"""Link recorded inputs of vcpkg ports again with a new Bald, and compare with what link.exe and LLD made of them.

    replay.py --bald target/release/bald-pe zlib curl      # these ports, or all

On Windows the inputs go to the paths that they had, and Microsoft's libraries are those of the machine. Elsewhere
everything is in a directory with short names, and --microsoft names a copy of Microsoft's libraries. See README.md."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import dataset
import facts
import pdb_facts
import run
import wine
from corpus_store import fresh, sha256

WINDOWS = sys.platform == "win32"
if not WINDOWS:
    facts.debugger = pdb_facts.debugger
# Options whose value is a path that a linker reads.
READS = {"def", "libpath", "manifestinput", "natvis", "order", "stub", "sourcelink", "assemblyresource", "wholearchive", "defaultlib"}
# A link with one of these needs Microsoft's debug runtime when it runs, which Wine has not.
DEBUG_RUNTIME = re.compile(r"\\(msvcrtd|msvcprtd|vcruntimed|ucrtd|libcmtd|libucrtd)\.lib$", re.I)
BY_MODE = ("debugger's functions", "debugger's publics")
XWIN = ["--crt-version", "14.44.17.14", "--sdk-version", "10.0.26100", "--arch", "x86,x86_64,aarch64", "--include-debug-runtime"]


def get_microsoft(place):
    """Let xwin download Microsoft's libraries from Microsoft's servers. Only for one who accepts their licence."""
    if not (tool := shutil.which("xwin")):
        raise SystemExit("needs xwin: cargo install xwin --version 0.10.0 --locked")
    subprocess.run([tool, "--accept-license", "--cache-dir", f"{place}-cache", *XWIN, "splat", "--include-debug-libs", "--include-debug-symbols", "--preserve-ms-arch-notation",
                    "--output", place], check=True)
    shutil.rmtree(f"{place}-cache")


class Paths:
    """Where the files of Windows' paths are here."""

    def __init__(self, top, microsoft):
        self.top, self.microsoft = top, microsoft

    def place(self, path):
        """The place of an absolute path. Off Windows all names are in small letters, as Windows does not tell them apart."""
        if WINDOWS:
            return Path(path)
        parts = [part for part in re.split(r"[\\/]+", path.lower()) if part]
        if parts[0] == "c:" and self.microsoft:
            if "msvc" in parts:
                return self.microsoft.joinpath("crt", *parts[parts.index("msvc")+2:])
            if "windows kits" in parts and "lib" in parts:
                return self.microsoft.joinpath("sdk", "lib", *parts[parts.index("lib")+2:])
        return self.top.joinpath(parts[0][0], *parts[1:])

    def word(self, value, cwd):
        """A path of a command, which can be relative, or the bare name of a library."""
        if WINDOWS:
            return value
        if re.match(r"[A-Za-z]:[\\/]", value):
            # An absolute one would look like an option.
            return os.path.relpath(self.place(value), cwd)
        return re.sub(r"[\\/]+", "/", value).lower()

    def command(self, words, cwd, side, name):
        """The recorded command with its outputs in `side`."""
        found, out = [], False
        for word in words:
            option = re.fullmatch(r"[/-](\w+):(@?)(.+)", word)
            kind = option and option[1].lower()
            if kind in run.OUTPUTS:
                out |= kind == "out"
                word = f"/{option[1]}:{side/re.split(r'[/\\]', option[3])[-1]}"
            elif kind in READS:
                word = f"/{option[1]}:{option[2]}{self.word(option[3], cwd)}"
            elif word[0] not in "/-":
                word = self.word(word, cwd)
            found.append(word)
        return found if out else [*found, f"/out:{side/name}"]


def lay_out(work, paths, present, files, later):
    """Put a link's inputs where its command looks for them, and drop those that no link needs from here on. An input can have
    other contents than for the link before."""
    wanted = {paths.place(path): (sha, re.split(r"[\\/]", path)[-1]) for path, sha in files.items()}
    kept = {*later, *files.values()}
    for target, sha in list(present.items()):
        if sha not in kept or target in wanted and wanted[target][0] != sha:
            target.unlink()
            del present[target]
    for own in (work/"files").iterdir():
        if own.name not in kept:
            own.unlink()
    unpack({sha for sha, _ in wanted.values() if not (work/"files"/sha).exists()}, work/"files")
    for target, (sha, leaf) in wanted.items():
        if target in present:
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        target.unlink(missing_ok=True)
        try:
            os.link(work/"files"/sha, target)
        except OSError:
            shutil.copyfile(work/"files"/sha, target)
        if not WINDOWS and leaf != target.name and not target.with_name(leaf).exists():
            # An object can name a library as the build spelled it.
            target.with_name(leaf).unlink(missing_ok=True)
            target.with_name(leaf).symlink_to(target.name)
        present[target] = sha


def unpack(shas, into):
    """The plain contents of the store's files, checked again: another program could have changed the store."""
    names = into.with_suffix(".txt")
    names.write_text("".join(f"{dataset.blob(sha)}\n" for sha in shas))
    if shas:
        subprocess.run(["zstd", "-dqf", f"--output-dir-flat={into}", "--filelist", names], check=True)
    names.unlink()
    for sha in shas:
        if sha256(into/sha) != sha:
            raise SystemExit(f"{sha} is damaged in the store: delete {dataset.blob(sha)} and the units, and fetch again")


def launch(command, cwd, environment):
    """The exit code and output of a linker. A timeout is code -1."""
    if WINDOWS:
        return run.run(command, cwd, env=environment)
    try:
        done = subprocess.run(command, cwd=cwd, env=environment, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    except subprocess.TimeoutExpired as late:
        return -1, (late.stdout or b"").decode("utf-8", "replace")
    return done.returncode, done.stdout.decode("utf-8", "replace")


def link_again(linker, link, paths, cwd, place, who):
    side, name = place/who, re.split(r"[\\/]", link["output"])[-1]
    side.mkdir(parents=True)
    response = place/f"{who}.rsp"
    response.write_text("\n".join(subprocess.list2cmdline([word]) for word in paths.command(link["arguments"], cwd, side, name)), encoding="utf-8")
    environment = {**run.environment(), **{key: link[key] for key in ("LINK", "_LINK_")}, "BALD_CACHE": "0",
                   "LIB": ";".join(str(paths.place(part)) for part in link["LIB"].split(";") if part)}
    started = time.monotonic()
    code, out = launch([linker, f"@{response}"], cwd, environment)
    return code, out, time.monotonic()-started


def one_unit(job):
    """Link all of a port's links again. For each what differs, and which of Microsoft's files were other ones."""
    (triplet, port), options, other = job
    unit, work = dataset.read_unit(triplet, port), fresh(options.work/triplet/(port if options.repeat == 1 else f"{port}.{os.getpid()}"))
    paths = Paths(work/"root", options.microsoft)
    (work/"files").mkdir()
    result = {"triplet": triplet, "port": port, "version": unit["version"], "bald": options.commit, "links": 0, "seconds": 0, "not repeated": [],
              "problems": [], "notes": 0, "control": [], "errors with both": []}
    present, again = {}, {}
    for number, link in enumerate(unit["links"]):
        name = re.split(r"[\\/]", link["output"])[-1]
        if gone := [path for path in link["system"] if other.get(path) == "missing"]:
            result["not repeated"].append(f"{name} ({link['id']}): this machine lacks {', '.join(gone)}")
            continue
        if link.get("ltcg") and sys.platform != "win32":
            result["not repeated"].append(f"{name} ({link['id']}): it has /GL objects, which need Microsoft's C2")
            continue
        lay_out(work, paths, present, link["files"], {sha for later in unit["links"][number+1:] for sha in later["files"].values()})
        cwd, place = paths.place(link["cwd"]), options.outputs/triplet/port/link["id"] if options.outputs else work/"out"/link["id"]
        cwd.mkdir(parents=True, exist_ok=True)
        fresh(place)
        # Other libraries can explain a difference, so say so beside it.
        hint = " [with another version of Microsoft's libraries]" if any(other.get(path) == "differs" for path in link["system"]) else ""
        about = f"{name} ({link['id']}){hint}"
        if options.reference:
            anew = {}
            for who, linker in (("link", options.reference), ("lld", options.lld)):
                code, out, _ = link_again(linker, link, paths, cwd, place, who) if linker and link[who] else (None, "", 0)
                anew[who] = run.read_output(place, who, name) if code == 0 else None
                rows = [] if code is None else [f"exit code {code}", *out.splitlines()[:10]] if not anew[who] else [
                    f"{row['what']}: {text}" for row in differences(link[who], anew[who]) for text in row["rows"]]
                if rows:
                    result["control"].append({"about": f"{who}: {about}", "rows": rows[:20]})
            again[link["id"]] = anew
            result["links"] += 1
            fresh(place)
            continue
        code, out, seconds = link_again(options.bald, link, paths, cwd, place, "bald")
        result["links"] += 1
        result["seconds"] += seconds
        seen = {"link": link["link"], "lld": link["lld"], "bald": None if code else run.read_output(place, "bald", name)}
        read = None
        if options.lld and link["lld"]:
            # The recorded LLD's result must come out again. What differs is due to this machine and not to Bald.
            done, said, _ = link_again(options.lld, link, paths, cwd, place, "lld")
            read = None if done else run.read_output(place, "lld", name)
            rows = [f"exit code {done}", *said.splitlines()[:10]] if read is None else [
                f"{row['what']}: {text}" for row in differences(link["lld"], read) for text in row["rows"]]
            if rows:
                result["control"].append({"about": about, "rows": rows[:20]})
                if read and hint:
                    # Then what LLD makes of the libraries that are here is the measure.
                    seen["link"] = seen["lld"] = read
                    about += " [compared with LLD's result here]"
        if any(re.fullmatch(r"[-/]debug:fastlink", word, re.I) for word in link["arguments"]):
            # The PDB of link.exe then only says where the objects are.
            seen = {who: read and {key: value for key, value in read.items() if not key.startswith("debugger's")} for who, read in seen.items()}
        elif only_publics(link["link"]):
            seen = {who: read and {key: value for key, value in read.items() if key not in BY_MODE} for who, read in seen.items()}
        if seen["bald"] is None:
            found = [("refused", about, [f"exit code {code}", *out.splitlines()[:20]])]
        else:
            found = run.judge(about, seen)
            if problems := facts.broken(place/"bald"/name):
                found.append(("broken image", about, problems))
        if options.keep and any(not kind.startswith("note") for kind, *_ in found):
            keep(options.keep/triplet/port/link["id"], place, name, seen["bald"])
        result["notes"] += sum(kind.startswith("note") for kind, *_ in found)
        result["problems"] += [{"kind": kind, "about": what, "rows": rows[:20]} for kind, what, rows in found if not kind.startswith("note")]
        if read:
            if options.wine and seen["bald"] and not any(map(DEBUG_RUNTIME.search, link["system"])):
                for who in ("bald", "lld"):
                    kept = options.work/"run"/triplet/who/port/link["id"]/name
                    kept.parent.mkdir(parents=True)
                    shutil.copyfile(place/who/name, kept)
        if not options.outputs:
            fresh(place)
    fresh(work).rmdir()
    if again:
        path = options.results/"facts"/triplet/f"{port}.json.gz"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(gzip.compress(json.dumps(again, separators=(",", ":")).encode(), 9, mtime=0))
    result["status"] = "problems" if result["problems"] else "ok"
    return result


def keep(into, place, name, first):
    """Copy what Bald made of a link that differs, and read it again: other facts now mean that the file was not ready, or not readable, at first."""
    if into.exists():
        # An earlier repetition's.
        into = into.with_name(f"{into.name}-{len(list(into.parent.glob(into.name+'*')))}")
    into.mkdir(parents=True)
    shutil.copyfile(place/"bald.rsp", into/"bald.rsp")
    if (place/"bald").exists():
        shutil.copytree(place/"bald", into/"bald")
    if first is not None:
        # From the copy, and by the reader that does not use dbghelp.
        second = run.read_output(into, "bald", name)
        pdbs = sorted((into/"bald").glob("*.pdb"))
        count = lambda read: {key: len(read[key]) for key in ("functions", "publics", "error") if key in read}
        run.save(into/"facts.json", {
            "read again": {key: "same" if first.get(key) == value else "other" for key, value in second.items()},
            "functions and publics": [len(read.get(f"debugger's {what}") or ()) for read in (first, second) for what in ("functions", "publics")],
            "pdb_facts": {pdb.name: count(pdb_facts.debugger(into/"bald"/name, pdb)) for pdb in pdbs}})


def only_publics(seen):
    """Whether the facts are from before 2771524d8f, when dbghelp was asked for public names only: a PDB has functions of the C runtime at least."""
    return not seen.get("debugger's functions") and bool(seen.get("debugger's publics"))


def differences(before, now):
    """What differs between two results of the same linker, which should be nothing at all."""
    skip = {"bytes", *(BY_MODE if only_publics(before) else ())}
    before, now = ({key: value for key, value in seen.items() if key not in skip} for seen in (before, now))
    rows = []
    for key in sorted({*before, *now}):
        a, b = before.get(key), now.get(key)
        if json.dumps(a, sort_keys=True) != json.dumps(b, sort_keys=True):
            both = facts.difference({key: a}, {key: b}) if key != "exports" else []
            rows += both or [{"what": key, "rows": [f"{str(a)[:150]} -> {str(b)[:150]}"]}]
    return rows


def run_programs(options, results):
    """Load the DLLs and start the programs that both linkers made. Adds what differs to the results."""
    units = {(result["triplet"], result["port"]): result for result in results}
    for triplet in sorted({triplet for triplet, _ in units if not triplet.startswith("arm64")}):
        files = [{(path.parts[-3], path.parts[-2]): path for path in (options.work/"run"/triplet/who).glob("*/*/*")} for who in ("bald", "lld")]
        if not files[0]:
            continue
        changed, good, failed = wine.compare(options.work, *files)
        for port, number, how, ours, theirs in changed:
            rows = [f"{who}: {code} {out.strip()[:300]!r}" for who, (code, out) in (("bald", ours), ("lld", theirs))]
            units[triplet, port]["problems"].append({"kind": "runs differently", "about": f"{files[0][port, number].name} ({number}) {how}", "rows": rows})
            units[triplet, port]["status"] = "problems"
        for port, number, how, (code, out) in failed:
            units[triplet, port]["errors with both"].append({"about": f"{files[0][port, number].name} ({number}) {how}", "rows": [f"exit code {code}", out.strip()[:300]]})
        print(f"{triplet} under Wine: {len(files[0])} files, {good+len(failed)+len(changed)} runs: {good} work with both linkers, {len(failed)} end with an error with both, "
              f"{len(changed)} differ", flush=True)
        for port, number, how, ours, theirs in changed:
            print(f"  runs differently: {port} {files[0][port, number].name} ({number}) {how}\n      bald: {ours}\n      lld: {theirs}"[:1500], flush=True)
    fresh(options.work/"run")


def compare_microsoft(paths):
    """Which of Microsoft's files that the links need are missing here, or are not those of the original build."""
    other = {}
    with open(dataset.ROOT/"microsoft.csv", encoding="utf-8", newline="") as file:
        rows = list(csv.DictReader(file))
    digests = {}
    for row in rows:
        digests.setdefault(row["path"], set()).add(row["sha256"])
    for name, known in digests.items():
        path = paths.place(name)
        if not path.is_file():
            other[name] = "missing"
        elif sha256(path) not in known:
            other[name] = "differs"
    return digests, other


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("ports", nargs="*", help="ports, or all")
    parser.add_argument("--bald", type=Path, help="Bald, as bald-pe or under another name")
    parser.add_argument("--reference", type=Path, help="instead link with this link.exe, and with --lld, and write their facts to --results: `dataset.py publish` takes them")
    parser.add_argument("--commit", default="", help="its commit, to record")
    parser.add_argument("--triplet", action="append", default=[])
    parser.add_argument("--from", dest="place", type=Path, help="a directory with the dataset (default: the pinned revision on Hugging Face)")
    parser.add_argument("--here", action="store_true", help="only what the store has: fetch nothing")
    parser.add_argument("--microsoft", type=Path, default=None if WINDOWS else dataset.ROOT/"microsoft", help="where Microsoft's libraries are, as xwin lays them out")
    parser.add_argument("--accept-microsoft-license", action="store_true",
                        help="download them there with xwin. You accept the licence of Visual Studio by this: https://go.microsoft.com/fwlink/?LinkId=2086102")
    parser.add_argument("--lld", type=Path, help="also link with this LLD, which must make what was recorded: a test of the machine")
    parser.add_argument("--wine", action="store_true", help="also load the DLLs and start the programs that Bald and --lld made, under Wine in a sandbox")
    parser.add_argument("--outputs", type=Path, help="keep what the linkers made here")
    parser.add_argument("--keep", type=Path, help="copy Bald's output and command of each link that differs here")
    parser.add_argument("--repeat", type=int, default=1, help="link each port this many times, to find what goes wrong only sometimes")
    parser.add_argument("--results", type=Path, help="write a JSON file for each unit here")
    parser.add_argument("--work", type=Path, default=dataset.ROOT/"replay")
    options = parser.parse_args()
    if bool(options.bald) == bool(options.reference) or options.reference and not options.results:
        parser.error("needs either --bald, or --reference with --results")
    if options.repeat > 1 and (options.wine or options.reference or options.outputs):
        parser.error("--repeat is only for comparisons with --bald, without --wine and --outputs")
    if options.wine and (WINDOWS or not options.lld or not options.bald):
        parser.error("--wine needs --bald and --lld, and is not for Windows")
    if options.accept_microsoft_license and not (options.microsoft/"crt").exists():
        get_microsoft(options.microsoft)
    if not WINDOWS and not (options.microsoft/"crt").exists():
        raise SystemExit(f"{options.microsoft} has no libraries of Microsoft's: --accept-microsoft-license downloads them, if you accept their licence")
    for name in ("bald", "reference", "lld", "outputs", "keep", "results", "work", "microsoft"):
        if getattr(options, name):
            setattr(options, name, getattr(options, name).resolve())
    if options.here:
        units = [(path.parent.name, path.name.removesuffix(".json.gz")) for path in sorted((dataset.ROOT/"units").glob("*/*.json.gz"))]
        units = [unit for unit in units if (not options.triplet or unit[0] in options.triplet) and (not options.ports or unit[1] in options.ports)]
    else:
        units = dataset.fetch(options.ports, options.triplet, options.place)
    # Both linkers go by the name that they are called by. LLD finds its libraries beside its true place.
    tools = fresh(options.work/"tools")
    for name in ("bald", "lld"):
        if (tool := getattr(options, name)) and tool.stem != "lld-link":
            (tools/name).mkdir()
            own = tools/name/f"lld-link{'.exe' if WINDOWS else ''}"
            shutil.copy2(tool, own) if WINDOWS else own.symlink_to(tool)
            setattr(options, name, own)
    rows, other = compare_microsoft(Paths(options.work, options.microsoft))
    counts = Counter(other.values())
    print(f"Microsoft's files: {len(rows)-len(other)} of {len(rows)} are those of the original builds, {counts['differs']} differ, {counts['missing']} are missing")
    for path, what in sorted(other.items()):
        print(f"  {what}: {path}")
    fresh(options.work/"run")
    # On Windows ports share the original paths, so there one at a time.
    workers = 1 if WINDOWS else os.cpu_count()
    results = []
    for path in [options.keep/unit[0]/unit[1] for unit in units] if options.keep else []:
        shutil.rmtree(path, ignore_errors=True)
    with ProcessPoolExecutor(workers) as pool:
        for result in pool.map(one_unit, [(unit, options, other) for unit in units for _ in range(options.repeat)]):
            results.append(result)
            print(f"## {result['triplet']} {result['port']}: {result['status']}, {result['links']} links in {result['seconds']:.1f} s, "
                  f"{result['notes']} known differences", flush=True)
            for row in result["not repeated"]:
                print(f"  not repeated: {row}")
            for problem in result["problems"]:
                print("\n      ".join([f"  {problem['kind']}: {problem['about']}", *problem["rows"][:10]]), flush=True)
            for row in result["control"]:
                print("\n      ".join([f"  not as recorded: {row['about']}", *row["rows"][:10]]), flush=True)
    if options.wine:
        run_programs(options, results)
    if options.results:
        # Of several repetitions, one with problems says more.
        for result in sorted(results, key=lambda result: bool(result["problems"])):
            run.save(options.results/result["triplet"]/f"{result['port']}.json", result)
    bad = [result for result in results if result["status"] != "ok"]
    print(f"{sum(result['links'] for result in results)} links of {len(results)} units, {sum(len(result['not repeated']) for result in results)} not repeated; "
          f"{len(bad)} units with problems, {sum(len(result['control']) for result in results)} results of link.exe or LLD that are not as recorded")
    sys.exit(1 if bad or not sum(result["links"] for result in results) else 0)


if __name__ == "__main__":
    main()
