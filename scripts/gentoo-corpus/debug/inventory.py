#!/usr/bin/env python3
"""Compare the release invocation index with every published Gentoo debug shard."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest, sha256
import json
import posixpath
from pathlib import Path
import re
import shutil
from tempfile import NamedTemporaryFile
import time
from urllib.request import urlopen

import duckdb

HUB = "https://huggingface.co"
DATASET = "kheavey/gentoo-linker-corpus"


def download(url, path):
    """Read anonymous public metadata only. Retry transient Hub errors."""
    for attempt in range(5):
        try:
            with urlopen(url, timeout=120) as response, path.open("wb") as out:
                shutil.copyfileobj(response, out)
                return response.headers.get("Link", "")
        except OSError:
            if attempt == 4:
                raise
            time.sleep(2**attempt)


def tree(repo, revision, prefix=""):
    base = f"{HUB}/api/datasets/{repo}/tree/{revision}{prefix}"
    url = base + ("?recursive=true" if prefix else "")
    seen = set()
    while url:
        if url in seen or (url != base and not url.startswith(base + "?")):
            raise ValueError(f"invalid pagination at {base}")
        seen.add(url)
        with NamedTemporaryFile() as tmp:
            links = download(url, Path(tmp.name))
            yield from json.load(tmp)
        match = re.search(r'<([^>]+)>;\s*rel="next"', links)
        url = match[1] if match else None


def fetch(cache, repo, revision, entry, offline):
    name = entry["path"]
    if ".." in Path(name).parts or Path(name).is_absolute():
        raise ValueError(name)
    path = cache / repo / revision / name
    path.parent.mkdir(parents=True, exist_ok=True)
    digest = entry["lfs"]["oid"]

    def valid(file):
        if not file.exists() or file.stat().st_size != entry["size"]:
            return False
        with file.open("rb") as stream:
            return file_digest(stream, sha256).hexdigest() == digest

    if not valid(path):
        if offline:
            raise ValueError(f"missing or corrupt cached index {name}")
        with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            temp = Path(tmp.name)
        try:
            download(f"{HUB}/datasets/{repo}/resolve/{revision}/{name}", temp)
            if not valid(temp):
                raise ValueError(f"bad size or digest for {name}")
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)
    return path


def indexes(cache, revision, sources_revision, offline):
    manifest = cache / f"{revision}-{sources_revision}.json"
    if offline:
        entries = json.loads(manifest.read_text())
    else:
        release = {e["path"]: e for e in tree(DATASET, revision)}
        sources = {e["path"]: e for e in tree(DATASET + "-sources", sources_revision)}
        debug = [e for e in tree(DATASET, revision, "/gentoo-debug")
                 if e["path"].endswith("/invocations.parquet")]
        entries = [release["invocations.parquet"], sources["sources.parquet"],
                   sources["configurations.parquet"], *sorted(debug, key=lambda e: e["path"])]
    if len(entries) < 4 or len({e["path"] for e in entries}) != len(entries):
        raise ValueError("missing or repeated debug indexes")

    def get(entry):
        if entry["path"] in ("sources.parquet", "configurations.parquet"):
            return fetch(cache, DATASET + "-sources", sources_revision, entry, offline)
        return fetch(cache, DATASET, revision, entry, offline)

    with ThreadPoolExecutor(max_workers=6) as pool:
        paths = list(pool.map(get, entries))
    if not offline:
        manifest.write_text(json.dumps(entries, sort_keys=True))
    return paths


def rows(paths, columns):
    # Project only narrow metadata, even for the large release index.
    with duckdb.connect(config={"threads": 4}) as db:
        result = db.execute(
            f"SELECT {columns} FROM read_parquet(?, filename=true, union_by_name=true)",
            [[str(p) for p in paths]],
        )
        while batch := result.fetchmany(8192):
            yield from batch


def write_lines(path, records):
    with path.open("w") as stream:
        for record in records:
            print(json.dumps(record, sort_keys=True, separators=(",", ":")), file=stream)


def inventory(paths, out, revision, sources_revision):
    release, archives, configs, *debug = paths
    files = defaultdict(set)
    for cpv, file in rows([archives], "cpv, file"):
        files[cpv].add(file)
    configured = set()
    complete = set()
    for cpv, required in rows([configs], "cpv, files"):
        configured.add(cpv)
        if required is not None and files.get(cpv, set()).issuperset(required):
            complete.add(cpv)

    def source(cpv):
        if cpv in complete:
            return "indexed" if files.get(cpv) else "no-distfiles"
        if cpv in configured:
            return "incomplete"
        return "archives-only" if files.get(cpv) else "unindexed"

    # One canonical case can appear in multiple publications. Preserve every
    # occurrence for auditing, but give it at most one vote in coverage.
    columns = "cpv, case_id, role, cwd, output, exit"
    locations = defaultdict(list)
    cases = {}
    by_shard = defaultdict(set)
    for *row, filename in rows(debug, columns + ", filename"):
        cpv, case, role, cwd, output, status = row
        shard = Path(filename).parent.relative_to(release.parent).as_posix()
        locations[case].append(shard)
        by_shard[cpv].add(shard)
        if cases.setdefault(case, row) != row:
            raise ValueError(f"conflicting debug case {case}")

    debug_roles = defaultdict(Counter)
    targets = Counter()
    target_cases = defaultdict(list)
    for cpv, case, role, cwd, output, status in cases.values():
        debug_roles[cpv][role] += 1
        if status == 0 and role != "configure-probe":
            key = cpv, posixpath.normpath(posixpath.join(cwd, output))
            targets[key, role] += 1
            target_cases[key].append(case)

    release_roles = defaultdict(Counter)
    matches = defaultdict(Counter)
    output_matches = Counter()
    available = Counter({key: len(ids) for key, ids in target_cases.items()})
    shipped_paths = Counter(available)
    shipped_candidates = Counter()
    seen = {}
    repeated = Counter()
    for cpv, case, role, cwd, output, status in rows([release], columns):
        identity = (cpv, role, cwd, output, status)
        if case in seen:
            if seen[case] != identity:
                raise ValueError(f"conflicting release case {case}")
            repeated[case] += 1
            continue
        seen[case] = identity
        release_roles[cpv][role] += 1
        if status != 0 or role == "configure-probe":
            continue
        key = cpv, posixpath.normpath(posixpath.join(cwd, output))
        if key[1] == "/dev/null":
            continue
        if role == "shipped" and shipped_paths[key]:
            shipped_candidates[cpv] += 1
            shipped_paths[key] -= 1
        if available[key]:
            available[key] -= 1
            output_matches[cpv] += 1
        if targets[key, role]:
            targets[key, role] -= 1
            matches[cpv][role] += 1

    gap = sorted(release_roles.keys() - debug_roles.keys())
    records = []
    for cpv in sorted(release_roles.keys() | debug_roles.keys()):
        records.append(dict(cpv=cpv, source=source(cpv),
                            release_roles=release_roles.get(cpv, {}),
                            debug_roles=debug_roles.get(cpv, {}),
                            matched_roles=matches.get(cpv, {}),
                            shipped_path_candidates=shipped_candidates[cpv],
                            matched_outputs=output_matches[cpv],
                            shards=sorted(by_shard.get(cpv, ()))))
    queue = [r for r in records if not r["debug_roles"]]
    duplicates = dict(
        release_cases={case: n + 1 for case, n in repeated.items()},
        debug_cases={case: sorted(v) for case, v in locations.items() if len(v) > 1},
        shared_cases=sorted(seen.keys() & cases.keys()),
        multi_shard_cpvs={k: sorted(v) for k, v in by_shard.items() if len(v) > 1},
        repeated_outputs=[dict(cpv=k[0], output=k[1], cases=sorted(v))
                          for k, v in sorted(target_cases.items()) if len(v) > 1],
    )

    def totals(groups):
        counts = Counter()
        for roles in groups.values():
            counts.update(roles)
        return dict(cpvs=len(groups), links=counts.total(), roles=counts,
                    shipped_cpvs=sum(bool(v["shipped"]) for v in groups.values()))

    summary = dict(revision=revision, sources_revision=sources_revision, shards=len(debug),
                   release=totals(release_roles), debug=totals(debug_roles),
                   missing_cpvs=len(gap), debug_only=sorted(debug_roles.keys() - release_roles.keys()),
                   gap_sources=Counter(source(cpv) for cpv in gap),
                   matched_roles=totals(matches), matched_outputs=output_matches.total(),
                   shipped_path_candidates=shipped_candidates.total(),
                   shipped_path_cpvs=len(shipped_candidates),
                   shipped_gap=sum(v["shipped"] for v in release_roles.values())
                               - sum(v["shipped"] for v in matches.values()),
                   matched_output_cpvs=len(output_matches),
                   duplicates={k: len(v) for k, v in duplicates.items()})
    out.mkdir(parents=True, exist_ok=True)
    write_lines(out / "coverage.jsonl", records)
    write_lines(out / "queue.jsonl", queue)
    (out / "gap.txt").write_text("".join(cpv + "\n" for cpv in gap))
    for name, data in [("duplicates", duplicates), ("summary", summary)]:
        (out / f"{name}.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    return summary


def pin(value):
    if not re.fullmatch("[0-9a-f]{40}", value):
        raise argparse.ArgumentTypeError("expected full lowercase commit SHA")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True, type=pin)
    parser.add_argument("--sources-revision", required=True, type=pin)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--offline", action="store_true", help="require a previously fetched manifest")
    args = parser.parse_args()
    paths = indexes(args.cache, args.revision, args.sources_revision, args.offline)
    print(json.dumps(inventory(paths, args.out, args.revision, args.sources_revision), sort_keys=True))


if __name__ == "__main__":
    main()
