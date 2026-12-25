#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Popular Rust crates as a test of linkers: compile each once, then link it again with any Bald. See README.md."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
import multiprocessing
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request

import build
import dataset
import replay
import store
from store import ROOT, crates, fresh, read_json, write_json


def chosen(options):
    """The units, (crate, mode), that the command line selects."""
    pins = crates()
    unknown = set(options.crate)-pins.keys()
    if unknown:
        sys.exit(f"not in crates.toml: {', '.join(sorted(unknown))}")
    part, parts = map(int, options.shard.split("/"))
    for name, pin in sorted(pins.items()):
        if options.crate and name not in options.crate or int(store.key_of(name), 16) % parts != part-1:
            continue
        for mode in pin["modes"]:
            if not options.mode or mode in options.mode:
                yield name, mode


def pin(options):
    """Pin the newest version of each crate, or the one after `@`, with a Cargo.lock of today's newest dependencies."""
    pins, (packages, locks) = crates(), store.read_locks()
    place = store.base()
    known = {package: i for i, package in enumerate(packages)}
    for word in options.crate:
        name, _, version = word.partition("@")
        low = name.lower()
        folder = f"{len(low)}" if len(low) < 3 else f"3/{low[0]}" if len(low) == 3 else f"{low[:2]}/{low[2:4]}"
        with urllib.request.urlopen(urllib.request.Request(f"https://index.crates.io/{folder}/{low}", headers={"User-Agent": "rust-link-corpus"})) as answer:
            rows = [json.loads(line) for line in answer.read().splitlines()]
        row = next((row for row in reversed(sorted(rows, key=lambda row: [int(part) for part in re.split(r"[.+-]", row["vers"])[:3]]))
                    if (row["vers"] == version if version else not row["yanked"] and "-" not in row["vers"])), None)
        if not row:
            print(f"{word}: no such version")
            continue
        store.download(row["cksum"], store.crate_url(name, row["vers"]))
        work = fresh(ROOT/"work"/"pin")
        store.unpack_crate(row["cksum"], name, row["vers"], work/"source")
        (work/"home").mkdir()
        lock = work/"source/Cargo.lock"
        if not (options.own_lock and lock.exists()):
            # Without a file, Cargo would choose an older format for crates that support old compilers.
            lock.write_text("version = 4\n")
            env = {"PATH": "/rust/bin:/usr/bin", "HOME": "/w/home", "CARGO_HOME": "/w/home"}
            env |= {key: os.environ[key] for key in ("HTTPS_PROXY",) if key in os.environ}
            binds = [(work, "/w", True), ("/etc/resolv.conf", "/etc/resolv.conf", False)]
            bundle = os.environ.get("SSL_CERT_FILE", "/etc/ssl/certs/ca-certificates.crt")
            env["CARGO_HTTP_CAINFO"] = "/job/ca.crt"
            (work/"job").mkdir()
            shutil.copy(bundle, work/"job/ca.crt")
            code, text = store.sandbox(place, [*binds, (work/"job", "/job", False)], ["/rust/bin/cargo", "update"], env, "/w/source", 300, network=True)
            if code != 0:
                print(f"{word}: {text[-1500:]}")
                continue
        try:
            version, parts = store.split_lock(lock.read_text())
        except ValueError as error:
            print(f"{word}: {error}")
            continue
        assert store.join_lock(version, parts) == lock.read_text()
        if any("source = " in part and "registry+https://github.com/rust-lang/crates.io-index" not in part for part in parts):
            print(f"{word}: needs a package that is not on crates.io")
            continue
        for part in parts:
            if part not in known:
                known[part] = len(packages)
                packages.append(part)
        locks[name] = [version, *(known[part] for part in parts)]
        old = pins.get(name, {})
        pins[name] = {**old, "version": row["vers"], "sha256": row["cksum"], "modes": options.mode or old.get("modes", ["debug", "release"])}
        print(f"{name} {row['vers']}: {len(parts)-1} dependencies", flush=True)
        store.write_crates(pins)
        store.write_locks(packages, locks)
        packages, locks = store.read_locks()
        known = {package: i for i, package in enumerate(packages)}


def build_(options):
    units = [unit for unit in chosen(options) if options.again or not build.is_built(*unit)]
    # The crates with few dependencies come first, so that a run that is stopped has covered many.
    _, locks = store.read_locks()
    units.sort(key=lambda unit: len(locks[unit[0]]))
    print(f"{len(units)} units to build", flush=True)
    store.fetch(sorted({name for name, _ in units}))
    for i, (name, mode) in enumerate(units, 1):
        free = shutil.disk_usage(ROOT).free >> 30
        if free < options.min_free_gb:
            sys.exit(f"stopped: {free} GB of disk space are left")
        started = time.time()
        try:
            build.compile_(name, mode)
        except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
            print(f"[{i}/{len(units)}] {name} {mode}: could not be built: {error!r}", flush=True)
            continue
        unit = read_json(build.unit_path(name, mode))
        print(f"[{i}/{len(units)}] {name} {mode}: {len(unit['links'])} links, {len(unit['tests'])} test programs, {time.time()-started:.0f} s"
              + ("" if unit["complete"] else ", some targets do not compile"), flush=True)


def fetch(options):
    """Get the recorded units from the pinned dataset, or from one in a directory."""
    dataset.fetch(list(chosen(options)), options.from_, options.sources)


def publish(options):
    """Write the store's units to a dataset's directory, and with `--upload` send it to Hugging Face."""
    options.directory.mkdir(parents=True, exist_ok=True)
    if options.base_sources:
        dataset.publish_sources(options.directory)
    else:
        dataset.publish(list(chosen(options)), options.directory)
    if options.upload:
        dataset.upload(options.directory, options.base_sources)


def result_path(linker, name, mode):
    return ROOT/"results"/linker/name/f"{mode}.json"


def runs():
    path = ROOT/"runs.jsonl"
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def previous(linker, name, mode, against):
    """A unit's newest result from another linker that ran under the same name."""
    def kind(linker):
        return re.sub("^bald-[0-9a-f]+", "", linker)
    for run in reversed(runs()):
        path = result_path(run["linker"], name, mode)
        if run["linker"] != linker and kind(run["linker"]) == kind(linker) and run["against"] == against and path.exists():
            return read_json(path)
    return None


def test(options):
    """Replay the units' links, and say what is wrong and what changed since the run before."""
    label = options.label or subprocess.run(["git", "-C", store.HERE, "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
    linker = replay.Linker("lld" if options.bald == "lld" else os.path.realpath(options.bald), options.name, label, options.with_)
    against = replay.Linker("lld" if options.against == "lld" else None, extra=options.with_)
    units = [unit for unit in chosen(options) if build.is_built(*unit)]
    if options.failed:
        def failed(unit):
            last = result_path(linker.id, *unit)
            last = read_json(last) if last.exists() else previous(linker.id, *unit, against.id)
            return last and last["problems"]
        units = [unit for unit in units if failed(unit)]
    if not any(run["linker"] == linker.id and run["against"] == against.id for run in runs()):
        with open(ROOT/"runs.jsonl", "a") as file:
            file.write(json.dumps(dict(linker=linker.id, label=label, against=against.id, time=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))+"\n")
    keep = Path(options.keep).resolve() if options.keep else None
    started = time.time()

    def one(unit, pool):
        name, mode = unit
        path = result_path(linker.id, name, mode)
        recorded = read_json(build.unit_path(name, mode))
        if path.exists() and not options.again:
            old = read_json(path)
            if old["version"] == replay.VERSION and old["against"] == against.id and \
                    old["unit"] == replay.unit_key(recorded):
                return unit, old, False
        work = Path(tempfile.mkdtemp(prefix="test.", dir=ROOT/"work"))
        try:
            result = dict(replay.judge(recorded, linker, against, pool, work, keep and keep/f"{name}-{mode}"), against=against.id, label=label)
        finally:
            fresh(work).rmdir()
        write_json(path, result)
        return unit, result, True
    results, crashed = {}, []
    store.base()
    with ProcessPoolExecutor(os.cpu_count(), multiprocessing.get_context("spawn")) as pool, ThreadPoolExecutor(options.jobs) as threads:
        for future in [threads.submit(one, unit, pool) for unit in units]:
            try:
                unit, result, new = future.result()
            except (RuntimeError, OSError, KeyError, subprocess.CalledProcessError) as error:
                crashed.append(repr(error)[:1500])
                print(f"could not be tested: {crashed[-1]}", flush=True)
                continue
            results[unit] = result
            if new:
                print(f"{unit[0]} {unit[1]}: {len(result['links'])} links, {sum(result['tests'].values())} tests, {result['seconds']} s, "
                      f"{len(result['problems'])} problems", flush=True)
    show(results, linker.id, against.id, options.verbose)
    print(f"{time.time()-started:.0f} s")
    sys.exit(bool(crashed or any(result["problems"] for result in results.values())))


def names(result):
    return {(where, kind) for where, kind, _ in result["problems"]}


def show(results, linker, against, verbose):
    """The totals, each kind of problem, and what changed since the units' last results."""
    kinds, changed, bytes_, compared = {}, [], 0, 0
    for (name, mode), result in results.items():
        for where, kind, text in result["problems"]:
            kinds.setdefault(kind, []).append(f"{name} {mode} {where}: {text}")
        old = previous(linker, name, mode, against)
        if old and old["unit"] == result["unit"]:
            compared += 1
            changed += [f"new: {name} {mode} {where}: {kind}" for where, kind in sorted(names(result)-names(old))]
            changed += [f"gone: {name} {mode} {where}: {kind}" for where, kind in sorted(names(old)-names(result))]
            bytes_ += sum(old["links"].get(number, {}).get("sha") != row.get("sha") for number, row in result["links"].items())
    for kind, rows in sorted(kinds.items(), key=lambda pair: -len(pair[1])):
        print(f"\n{len(rows)} × {kind}")
        for row in rows[:None if verbose else 4]:
            print(f"    {row[:3000 if verbose else 700]}")
    links = sum(len(result["links"]) for result in results.values())
    tests = sum((Counter(result["tests"]) for result in results.values()), Counter())
    print(f"\n{len(results)} units, {links} links, {sum(result['programs'] for result in results.values())} program runs, {sum(tests.values())} tests "
          f"({tests['ok']} pass and {tests['FAILED']} fail), {sum(len(result['problems']) for result in results.values())} problems")
    if compared:
        print(f"since the last results of {compared} of these units: {bytes_} files differ, {len(changed)} problems came or went")
        print("".join(f"    {line}\n" for line in changed), end="")


def status(options):
    """What is built and what each run found."""
    units = list(chosen(options))
    built = [read_json(build.unit_path(*unit)) for unit in units if build.is_built(*unit)]
    print(f"{len(crates())} crates; of {len(units)} units {len(built)} are built, {sum(not unit['complete'] for unit in built)} of them in part: "
          f"{sum(len(unit['links']) for unit in built)} links, {sum(len(unit['tests']) for unit in built)} test programs, {sum(unit['seconds'] for unit in built)/3600:.1f} h")
    for part in ("base", "dl", "src", "cas", "hot", "units", "refs", "results", "memo", "work"):
        print(f"    {part:8} {build.size_of(ROOT/part)/1e9:6.1f} GB")
    for run in runs():
        results = [read_json(path) for path in (ROOT/"results"/run["linker"]).glob("*/*.json")]
        print(f"{run['time']} {run['label']} {run['linker']} against {run['against']}: {len(results)} units, {sum(bool(one['problems']) for one in results)} with problems")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)

    def command(name, action, text, select=True):
        one = commands.add_parser(name, help=text, description=text)
        one.set_defaults(action=action)
        if select:
            one.add_argument("crate", nargs="*", help="all if none is named")
            one.add_argument("--mode", action="append", choices=build.MODES)
            one.add_argument("--shard", default="1/1", help="I/N: only the Ith of N parts, for runs on several machines")
        return one
    one = command("pin", pin, "add crates to the corpus or move them to new versions; needs the network", False)
    one.add_argument("crate", nargs="+", help="NAME or NAME@VERSION")
    one.add_argument("--mode", action="append", choices=build.MODES)
    one.add_argument("--own-lock", action="store_true", help="use the Cargo.lock in the crate's archive")
    one = command("build", build_, "fetch, compile and record what is not recorded yet; only the fetching uses the network")
    one.add_argument("--again", action="store_true")
    one.add_argument("--min-free-gb", type=int, default=10, help="stop when less disk space is left")
    one = command("test", test, "link everything with a Bald, compare, and show what changed since the last run")
    one.add_argument("--bald", required=True, help="the linker's file, or `lld` for the toolchain's LLD")
    one.add_argument("--as", dest="name", choices=("ld", "ld.lld", "ld.bfd"), help="the name to run it under (default: the one that the build used)")
    one.add_argument("--against", choices=("default", "lld"), default="default", help="the reference: the linker that the build used, or LLD")
    one.add_argument("--with", dest="with_", metavar="ARGUMENT", action="append", default=[], help="add an argument to every link of both linkers, such as --with=--icf=all")
    one.add_argument("--label", help="what to call this Bald (default: this repository's commit)")
    one.add_argument("--failed", action="store_true", help="only units that had problems last time")
    one.add_argument("--again", action="store_true", help="also units that this linker has done")
    one.add_argument("--jobs", type=int, default=2, help="units at a time")
    one.add_argument("--keep", metavar="DIR", help="copy the files of both linkers there when their facts differ")
    one.add_argument("--verbose", action="store_true")
    command("status", status, "what is built, how large it is, and the runs so far")
    one = command("fetch", fetch, "get recorded links, reference results, the base system and the toolchain from the dataset instead of compiling")
    one.add_argument("--from", dest="from_", metavar="DIR", type=Path, help="a directory with the dataset (default: the pinned revision on Hugging Face)")
    one.add_argument("--sources", action="store_true", help="also the archives of all dependencies, which `build` needs")
    one = command("publish", publish, "write the store's units to a dataset's directory; new objects go to new packs", False)
    one.add_argument("directory", type=Path)
    one.add_argument("--base-sources", action="store_true", help="write the sources of the base system's packages instead, for a dataset of their own")
    one.add_argument("--upload", action="store_true", help=f"then add the files to {dataset.CORPUS.folder}/ in the dataset on Hugging Face and pin its new revision")
    one.set_defaults(crate=[], mode=None, shard="1/1")
    one = command("export", lambda options: store.export(options.file), "write what replays need to a tar archive", False)
    one.add_argument("file", type=Path)
    one = command("import", lambda options: store.import_(options.file), "add an exported archive to the store", False)
    one.add_argument("file", type=Path)
    options = parser.parse_args()
    if os.getuid() == 0:
        sys.exit("run this as an ordinary user: the sandbox keeps the user's rights")
    options.action(options)


if __name__ == "__main__":
    main()
