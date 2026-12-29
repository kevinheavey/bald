#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard"]
# ///
"""Audit Gentoo capture JSON and local invocation indexes for duplicate case IDs."""

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

import pyarrow.parquet as pq


def load_dataset():
    path = Path(__file__).resolve().parents[1] / "build-dataset.py"
    spec = importlib.util.spec_from_file_location("dataset", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


dataset = load_dataset()
REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
RELEASE = "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5"
# SHA-256 of sorted sha256sum lines made from the revision's debug LFS entries.
DEBUG = "87c122afe5758c642c8e0c2021348b0fcef81d6801e707ec8498cfb921679b4c"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pinned(root):
    release = root / "invocations.parquet"
    debug = sorted((root / "gentoo-debug").rglob("invocations.parquet"))
    lines = sorted(f"{digest(p)}  {p.relative_to(root).as_posix()}\n" for p in debug)
    if hashlib.sha256("".join(lines).encode()).hexdigest() != DEBUG or digest(release) != RELEASE:
        raise ValueError(f"incomplete or changed invocation indexes for {REVISION}")
    return [release, *debug]


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def evidence(record, public):
    """Compare beyond the ID, retaining argument-to-temp bindings and response roles."""
    args = record["args"]
    env = record.get("env", {})
    if public and isinstance(env, str):
        env = json.loads(env)
    if not (isinstance(args, list) and isinstance(env, dict)
            and all(isinstance(s, str) for s in [record["argv0"], record["cwd"], *args])
            and all(isinstance(v, str) for v in env.values())):
        raise ValueError("invalid command or environment")
    record = dict(record, env=env)
    # A plain replacement collapses /tmp/ccAAAAAA.o and /tmp/ccBBBBBB.o.
    # Index names by first argument use so swapping their digests is visible.
    names = {}

    def bind(match):
        return f"cc#{names.setdefault(match[0], len(names))}#"

    command = [record["argv0"], record["cwd"], args, dataset.replay_env(record)]
    ordered = [dataset.TEMP_NAME.sub(bind, arg.replace("#", "##")) for arg in args]
    normalized = [record["argv0"], record["cwd"], ordered, dataset.replay_env(record)]
    files = []
    for key in ("inputs", "response_files"):
        items = record.get(key, []) if key == "response_files" else record[key]
        if not isinstance(items, list):
            raise ValueError(f"invalid {key}")
        for item in items:
            path, sha = item["path"], item["sha256"]
            response = item["response_file"] if public else key == "response_files"
            if not (isinstance(response, bool) and isinstance(path, str) and path
                    and re.fullmatch("[0-9a-f]{64}", sha)):
                raise ValueError("invalid input or response file")
            real = item.get("real_path" if public else "real", "")
            if public and real is None:
                real = ""
            links = item.get("symlinks", [])
            if public and isinstance(links, str):
                links = json.loads(links)
            if not isinstance(real, str) or not isinstance(links, list):
                raise ValueError("invalid path resolution")
            chain = tuple((link["link"], link["target"]) for link in links)
            files.append((path, sha, response, real, chain))

    def resolve(match):
        return bind(match) if match[0] in names else match[0]

    bound = sorted((dataset.TEMP_NAME.sub(resolve, path.replace("#", "##")), *details)
                   for path, *details in files)
    canonical = dataset.case_id(record)
    published = record["case_id"] if public else None
    if public and not re.fullmatch("[0-9a-f]{24}", published):
        raise ValueError("invalid published case ID")
    return dict(canonical=canonical, published=published, cpv=record.get("cpv"),
                command=fingerprint(normalized), inputs=fingerprint(bound),
                exact=fingerprint([command, sorted(files)]),
                exit=record.get("exit"), output_sha256=record.get("output_sha256"))


def rows(path):
    table = pq.ParquetFile(path)
    columns = ["case_id", "argv0", "cwd", "args", "env"]
    columns += ["inputs.list.element." + key for key in (
        "path", "sha256", "response_file", "real_path", "symlinks"
    )]
    columns += [k for k in ("cpv", "exit", "output_sha256") if k in table.schema_arrow.names]
    if not table.metadata.num_rows:
        raise ValueError(f"empty index {path}")
    for batch in table.iter_batches(columns=columns, batch_size=512):
        yield from batch.to_pylist()


def audit(captures, indexes):
    groups = defaultdict(list)
    counts = Counter(captures=0, public=0, published_id_mismatches=0,
                     exact_replay=0, normalized_replay=0, differing_inputs=0)
    seen = set()

    def add(record, source, location, public):
        try:
            row = evidence(record, public)
        except (KeyError, TypeError, AttributeError, ValueError) as exc:
            raise ValueError(f"{source} {location}: {exc}") from exc
        row.update(source=source, location=location)
        counts["public" if public else "captures"] += 1
        groups[row["canonical"]].append(row)
        if public and row["published"] != row["canonical"]:
            counts["published_id_mismatches"] += 1
            groups[row["published"]].append(row)

    def claim(path):
        if path.resolve() in seen:
            raise ValueError(f"repeated file {path}")
        seen.add(path.resolve())

    for root in sorted(captures):
        files = [root] if root.is_file() else sorted(root.rglob("links-*/*.json"))
        if not files:
            raise ValueError(f"no capture records in {root}")
        for path in files:
            claim(path)
            location = path.relative_to(root) if path != root else path.name
            add(json.loads(path.read_bytes()), str(root), str(location), False)
    for path in sorted(indexes):
        claim(path)
        for number, record in enumerate(rows(path), 1):
            add(record, str(path), number, True)

    duplicates = []
    for cid in sorted(key for key, group in groups.items() if len(group) > 1):
        members = groups[cid]
        sources = Counter(r["source"] for r in members)
        changed = [key for key in ("command", "inputs", "exact", "exit", "output_sha256")
                   if len({r[key] for r in members}) > 1]
        if "inputs" in changed or "command" in changed:
            kind = "differing_inputs"
        elif "exact" in changed:
            kind = "normalized_replay"
        else:
            kind = "exact_replay"
        counts[kind] += 1
        duplicates.append(dict(case_id=cid, classification=kind, differences=changed,
                               within=max(sources.values()) > 1, across=len(sources) > 1,
                               occurrences=members))
    return dict(counts=dict(counts), duplicates=duplicates, indexes=len(indexes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, action="append", default=[],
                        help="raw record or directory containing links-*/*.json (repeatable)")
    parser.add_argument("--index", type=Path, action="append", default=[],
                        help="individual invocations.parquet (repeatable, unverified)")
    parser.add_argument("--public-root", type=Path, help=f"complete local index at {REVISION}")
    args = parser.parse_args()
    if not (args.capture or args.index or args.public_root):
        parser.error("supply --capture, --index or --public-root")
    try:
        if args.public_root:
            args.index.extend(pinned(args.public_root))
        report = audit(args.capture, args.index)
        report["public_revision"] = REVISION if args.public_root else None
        print(json.dumps(report, indent=2, sort_keys=True))
        return int(bool(report["counts"].get("differing_inputs")))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
