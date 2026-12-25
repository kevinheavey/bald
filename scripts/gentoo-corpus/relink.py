#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = ["zstandard"]
# ///
"""Relink the captured links of many packages with a new Bald.

    relink.py --linker BALD --llvm-plugin LLVMgold.so --out run.jsonl \\
        --source WORK/full=WORK/store --source WORK/inputs=WORK/inputs-store --sample 6000

Each --source is RESULTS=STORE: a results directory of run-builds.py or
rebuild.py (it has pkgs/; a quoted pattern names several) and the store
holding its inputs. Only builds that finished are read, and a package that
several sources have is taken from the last of them. Every link runs in an
empty sandbox as in replay.py.

By default every link is run. --sample N draws N of them at random,
--shipped keeps the links whose output the package installs, and --packages
names packages.

Results are appended to --out as they come, and a rerun with the same --out
does only the rest. The summary lists the links that Bald should have made
but did not. With --baseline OLD.jsonl, the results of an earlier Bald, it
lists only the links whose result changed for the worse. The exit status is 1
if there are any.
"""

import argparse
import collections
import glob
import importlib.util
import json
import multiprocessing
import os
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("replay", HERE / "replay.py")
replay = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(replay)

CHUNK = 100
CHUNK_SECONDS = 60  # a chunk of slow links hands the rest back after this long
# What Bald says of LLVM bitcode when it has no plugin to read it with.
NEEDS_PLUGIN = "needs LLVMgold.so"
GOOD = {"linked", "same-failure", "different-failure"}


def read_records(path: Path) -> list[dict]:
    """The records of one links*.jsonl.zst (JSON objects, with or without newlines)."""
    text = subprocess.run(["zstd", "-q", "-d", "-c", str(path)], stdout=subprocess.PIPE,
                          check=True).stdout.decode(errors="surrogateescape")
    decoder, records, i = json.JSONDecoder(), [], 0
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if i == len(text):
            return records
        record, i = decoder.raw_decode(text, i)
        records.append(record)


def sources(ap: argparse.ArgumentParser, values: list[str]) -> dict[str, list[tuple[Path, Path]]]:
    """The (results, store) places of each package, in the order given."""
    packages: dict[str, list[tuple[Path, Path]]] = {}
    for source in values:
        pattern, _, store = source.partition("=")
        found = [Path(p) for p in sorted(glob.glob(f"{pattern}/pkgs/*"))]
        if not found or not Path(store or "?").is_dir():
            ap.error(f"--source {source}: expected RESULTS=STORE, with packages in RESULTS/pkgs")
        for package in found:
            packages.setdefault(package.name.replace("__", "/", 1), []).append((package, Path(store)))
    return packages


def finished(package: Path) -> bool:
    """Whether some build of the package got to its end, so its links are all here."""
    try:
        if (package / "done.json").exists():
            done = json.loads((package / "done.json").read_text())
            return 0 in (done.get("lld_exit"), done.get("bfd_exit"))
        return json.loads((package / "result.json").read_text())["status"] == "captured"
    except (OSError, ValueError, KeyError):
        return False


def link_files(package: Path) -> list[Path]:
    """Directories of records and packed records under one package's results."""
    found = [d for d in package.glob("records/links-*") if d.is_dir()]
    return sorted(found + list(package.glob("ref/links*.jsonl.zst")))


def shipped_ids(package: Path) -> set[str]:
    for name in ("records/installed.json", "ref/installed.json"):
        try:
            target = json.loads((package / name).read_text())["target_elf"]
        except (OSError, ValueError, KeyError):
            continue
        return {e["output_build_id"] for e in target if e.get("output_build_id")}
    return set()


def list_links(job: tuple[str, Path, Path]) -> list[tuple]:
    """(ID, source file, index or None, store) of each link of a package."""
    cp, package, store = job
    shipped = shipped_ids(package) if ARGS.shipped else None
    links = []
    for path in link_files(package):
        attempt = path.name.removesuffix(".jsonl.zst")
        if path.is_dir():
            entries = [(p.stem, p, None) for p in sorted(path.glob("*.json"))]
        elif shipped is None:
            entries = [(str(i), path, i) for i in range(len(read_records(path)))]
        else:
            entries = [(str(i), path, i) for i, r in enumerate(read_records(path))
                       if r["exit"] == 0 and r.get("output_build_id") in shipped]
        if shipped is not None and path.is_dir():
            entries = [e for e in entries if is_shipped(e[1], shipped)]
        links += [(f"{cp}/{attempt}/{name}", file, index, store) for name, file, index in entries]
    return links


def is_shipped(path: Path, shipped: set[str]) -> bool:
    record = json.loads(path.read_text(errors="surrogateescape"))
    return record["exit"] == 0 and record.get("output_build_id") in shipped


def relink(chunk: list[tuple]) -> tuple[list[dict], list[tuple]]:
    """The results of a chunk's links, and the links it did not get to."""
    results, packed, start = [], {}, time.monotonic()
    for i, (name, path, index, store) in enumerate(chunk):
        if i and time.monotonic() - start > CHUNK_SECONDS:
            return results, chunk[i:]
        try:
            if index is None:
                record = json.loads(path.read_text(errors="surrogateescape"))
            else:
                if path not in packed:
                    packed = {path: read_records(path)}
                record = packed[path][index]
            for plugin, tools in TOOLS.items():
                args = argparse.Namespace(**{**vars(ARGS), "store": store, "llvm_plugin": plugin})
                tool, prefix = tools.get(record.get("flavor", "lld")) or next(iter(tools.values()))
                result = replay.replay_record(args, tool, prefix, record, name)
                if NEEDS_PLUGIN not in result.get("stderr", ""):
                    break
            result["output"] = record.get("output")
        except Exception as e:  # noqa: BLE001 - report it and go on
            result = {"record": name, "status": "error", "stderr": repr(e)}
        results.append(result)
    return results, []


def load(path: Path) -> dict[str, dict]:
    """Results by link; a run that was stopped can leave half a line at the end."""
    results = {}
    for line in path.read_text().splitlines():
        try:
            result = json.loads(line)
        except ValueError:
            continue
        results[result["record"]] = result
    return results


def worse(results: dict[str, dict], baseline: dict[str, dict] | None) -> list[dict]:
    """Links Bald handles worse than the reference, or than the baseline did.

    Linking what the reference rejected is not worse: Bald reads GCC's LTO
    objects, for example, and LLD does not."""
    bad = []
    for name, r in results.items():
        if r["status"] in GOOD or (r["status"] == "exit-mismatch" and r.get("exit") == 0):
            continue
        old = (baseline or {}).get(name)
        if baseline is not None and (old is None or old["status"] == r["status"]):
            continue
        bad.append(r)
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--source", action="append", required=True, metavar="RESULTS=STORE")
    ap.add_argument("--linker", required=True, help="the Bald binary to test, or `ref` for the reference linkers")
    ap.add_argument("--llvm-plugin", type=Path, help="see replay.py; ROCm packages link LLVM bitcode")
    ap.add_argument("--base", type=Path, default=Path("/root/gentoo-corpus/base"))
    ap.add_argument("--scratch", type=Path, help="fast scratch space (default: a temporary directory)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--baseline", type=Path)
    ap.add_argument("--sample", type=int)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--shipped", action="store_true")
    ap.add_argument("--packages", nargs="+")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--timeout", type=int, default=1200)
    args = ap.parse_args()
    if args.llvm_plugin and args.linker == "ref":
        ap.error("--llvm-plugin requires a test linker")

    packages = sources(ap, args.source)
    if args.packages:
        if missing := set(args.packages) - packages.keys():
            ap.error(f"not in any source: {' '.join(sorted(missing))}")
        packages = {cp: packages[cp] for cp in args.packages}

    # Creating and deleting a network namespace takes a lock that the whole
    # host shares, and thousands a minute stall it. All links use one that has
    # no network at all.
    try:
        os.unshare(os.CLONE_NEWNET)
        args.offline = True
    except PermissionError:  # not root: each sandbox makes its own
        args.offline = False
    args.argv0, args.keep_outputs = None, None
    args.compare_bytes = args.linker == "ref"
    args.root_links = replay.base_root_links(args.base)
    # A cache in the sandbox would be thrown away with it.
    linker_env = replay.linker_env
    replay.linker_env = lambda record: [*linker_env(record), "--setenv", "BALD_CACHE", "0"]
    global ARGS, TOOLS
    ARGS = args
    context = multiprocessing.get_context("fork")
    with tempfile.TemporaryDirectory(prefix="relink-", dir=args.scratch) as scratch:
        args.scratch = Path(scratch)
        # The plugin's bundle holds this host's libm and others, which the linker
        # would find before the case's own. Only links that need the plugin get it.
        TOOLS = {plugin: replay.prepare_tools(argparse.Namespace(**{**vars(args), "llvm_plugin": plugin}))
                 for plugin in dict.fromkeys([None, args.llvm_plugin])}
        with context.Pool(args.jobs) as pool:
            jobs = []
            for cp, places in sorted(packages.items()):
                done = [p for p in places if finished(p[0])]
                if done:
                    jobs.append((cp, *done[-1]))
            links = [link for found in pool.imap(list_links, jobs, 8) for link in found]
            print(f"{len(links)} links of {len(jobs)} packages", flush=True)
            if args.sample and args.sample < len(links):
                links = sorted(random.Random(args.seed).sample(links, args.sample), key=lambda link: link[0])
            results = load(args.out) if args.out.exists() else {}
            links = [link for link in links if link[0] not in results]
            # Short chunks at the end of the run keep every worker busy.
            size = min(CHUNK, max(1, len(links) // (args.jobs * 20)))
            chunks = [links[i:i + size] for i in range(0, len(links), size)]
            random.Random(args.seed).shuffle(chunks)
            start = last = time.monotonic()
            done = 0
            with open(args.out, "a") as out:
                while chunks:
                    slow = []
                    for finished_links, rest in pool.imap_unordered(relink, chunks):
                        for result in finished_links:
                            results[result["record"]] = result
                            out.write(json.dumps(result, separators=(",", ":")) + "\n")
                        out.flush()
                        slow += rest
                        done += len(finished_links)
                        if time.monotonic() - last > 60:
                            last = time.monotonic()
                            rate = done / (last - start)
                            print(f"{done}/{len(links)}, {rate:.1f} a second, "
                                  f"{(len(links) - done) / rate / 60:.0f} minutes left", flush=True)
                    # The links that slow chunks handed back, now one at a time.
                    chunks = [[link] for link in slow]
    print(json.dumps(collections.Counter(r["status"] for r in results.values()), sort_keys=True))
    if args.compare_bytes:
        bad = [r for r in results.values() if r["status"] not in ("identical", "same-failure")]
    else:
        bad = worse(results, load(args.baseline) if args.baseline else None)
    for r in sorted(bad, key=lambda r: r["record"]):
        reason = replay.first_error(r.get("stderr", "")) or "; ".join(r.get("problems", []))
        print(f"{r['status']}: {r['record']} ({r.get('output')}): {reason}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
