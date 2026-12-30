#!/usr/bin/env python3
"""Plan and checkpoint exact Gentoo debug captures offline. See queue-plan.md."""

import argparse
import csv
import hashlib
import heapq
import json
from pathlib import Path
import re
import sqlite3
import tempfile
from contextlib import closing
from fractions import Fraction

DATASET = "kheavey/gentoo-linker-corpus"
REVISION = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
FIELDS = "cpv cp links shipped seconds bytes files license restrict tree_commit".split()
VERSION = r"[0-9]+(?:\.[0-9]+)*[a-z]?(?:_(?:alpha|beta|pre|rc|p)[0-9]*)*(?:-r[0-9]+)?"


def read_rows(path):
    seen = set()
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, strict=True)
        if sorted(reader.fieldnames or []) != sorted(FIELDS):
            raise ValueError(f"expected fields: {','.join(FIELDS)}")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"wrong column count on line {reader.line_num}")
            cp, cpv = row["cp"], row["cpv"]
            if not (re.fullmatch(r"[\w+][\w+.~-]*/[\w+][\w+-]*", cp, re.ASCII)
                    and re.fullmatch(re.escape(cp) + "-" + VERSION, cpv)):
                raise ValueError(f"invalid exact cpv for {cp}: {cpv}")
            if cpv in seen:
                raise ValueError(f"duplicate cpv: {cpv}")
            seen.add(cpv)
            if row["tree_commit"] not in ("", TREE):
                raise ValueError(f"{cpv}: expected Gentoo tree {TREE}")
            for field in ("links", "shipped", "bytes", "files"):
                if not row[field] and field in ("bytes", "files"):
                    row[field] = "0"
                if not re.fullmatch("[0-9]+", row[field]):
                    raise ValueError(f"{cpv}: invalid {field}")
                row[field] = int(row[field])
            if row["shipped"] > row["links"] or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", row["seconds"]):
                raise ValueError(f"{cpv}: inconsistent counts or invalid seconds")
            yield row


def bucket(row):
    # Test-only restrictions occur in the public debug recipes.
    restrictions = set(re.findall(r"[a-zA-Z0-9_-]+", row["restrict"]))
    if restrictions - {"test"} or not row["license"].strip():
        return "restricted"
    if not row["tree_commit"] or not row["files"] or not row["bytes"]:
        return "source-gaps"
    return "ready"


def cost(row):
    return max(Fraction(row["seconds"]), 1)


def priority(row):
    shipped = row["shipped"]
    useful = shipped or row["links"]
    return (not shipped, -useful / cost(row), -useful, -row["links"], row["bytes"], row["cpv"])


def write_csv(path, rows):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def plan(args):
    if args.workers < 1:
        raise ValueError("workers must be positive")
    groups = {"ready": [], "restricted": [], "source-gaps": []}
    for row in sorted(read_rows(args.csv), key=priority):
        groups[bucket(row)].append(row)

    queues = {f"w{i:03d}": [] for i in range(1, args.workers + 1)}
    loads = [(0, worker) for worker in queues]
    heapq.heapify(loads)
    for row in groups["ready"]:
        load, worker = loads[0]
        queues[worker].append(row)
        heapq.heapreplace(loads, (load + cost(row), worker))

    revision = getattr(args, "revision", REVISION)
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("expected a full inventory revision")
    manifest = dict(dataset=DATASET, revision=revision, sources=DATASET + "-sources",
                    sources_revision=SOURCES, tree_commit=TREE, format=1,
                    counts={name: len(rows) for name, rows in groups.items()},
                    workers={name: len(rows) for name, rows in queues.items()})
    out = args.out
    if out.exists():
        raise ValueError(f"{out} already exists; resume or choose a fresh directory")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        root = Path(tmp)
        for name, rows in queues.items():
            write_csv(root / f"{name}.csv", rows)
        for name in ("restricted", "source-gaps"):
            write_csv(root / f"{name}.csv", groups[name])
        manifest["sha256"] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in sorted(root.glob("*.csv"))}
        content = json.dumps(manifest, sort_keys=True, indent=2) + "\n"
        (root / "manifest.json").write_text(content, encoding="utf-8")
        with closing(sqlite3.connect(root / "claims.db")) as db, db:
            db.execute("CREATE TABLE jobs (cpv TEXT PRIMARY KEY, worker TEXT, position INTEGER, "
                       "state TEXT DEFAULT 'pending', attempt INTEGER DEFAULT 0, payload TEXT)")
            db.execute("CREATE UNIQUE INDEX active ON jobs(worker) WHERE state='claimed'")
            db.execute("CREATE TABLE identity (digest TEXT)")
            db.execute("INSERT INTO identity VALUES (?)", (hashlib.sha256(content.encode()).hexdigest(),))
            for worker, rows in queues.items():
                db.executemany("INSERT INTO jobs(cpv, worker, position, payload) VALUES (?,?,?,?)",
                               ((r["cpv"], worker, i, json.dumps(r)) for i, r in enumerate(rows)))
        root.rename(out)
    return manifest


def checkpoint(args):
    root = args.out
    data = (root / "manifest.json").read_bytes()
    manifest = json.loads(data)
    revision = manifest["revision"]
    if (not re.fullmatch("[0-9a-f]{40}", revision)
            or (manifest["sources_revision"], manifest["tree_commit"]) != (SOURCES, TREE)):
        raise ValueError("revision mismatch")
    if args.worker not in manifest["workers"]:
        raise ValueError("unknown worker")
    uri = (root / "claims.db").resolve().as_uri() + "?mode=rw"
    with closing(sqlite3.connect(uri, uri=True)) as db, db:
        db.row_factory = sqlite3.Row
        db.execute("BEGIN IMMEDIATE")
        if db.execute("SELECT digest FROM identity").fetchone()[0] != hashlib.sha256(data).hexdigest():
            raise ValueError("manifest does not match ledger")
        if args.action == "status":
            return [dict(row) for row in db.execute(
                "SELECT cpv, state, attempt FROM jobs WHERE worker=? ORDER BY position", (args.worker,))]
        if args.action in ("claim", "resume"):
            job = db.execute("SELECT * FROM jobs WHERE worker=? AND state='claimed'", (args.worker,)).fetchone()
            if args.action == "resume":
                return receipt(job, revision) if job else None
            if job:
                raise ValueError("worker has an active claim; use resume")
            job = db.execute("SELECT * FROM jobs WHERE worker=? AND state='pending' "
                             "ORDER BY attempt, position LIMIT 1", (args.worker,)).fetchone()
            if not job:
                return None
            db.execute("UPDATE jobs SET state='claimed', attempt=attempt+1 WHERE cpv=?", (job["cpv"],))
        else:
            job = db.execute("SELECT * FROM jobs WHERE worker=? AND cpv=?", (args.worker, args.cpv)).fetchone()
            expected = "failed" if args.action == "retry" else "claimed"
            if not job or job["attempt"] != args.attempt or job["state"] != expected:
                raise ValueError("unknown, stale or conflicting claim")
            state = "pending" if args.action == "retry" else args.action
            db.execute("UPDATE jobs SET state=? WHERE cpv=?", (state, args.cpv))
        return receipt(db.execute("SELECT * FROM jobs WHERE cpv=?", (job["cpv"],)).fetchone(), revision)


def receipt(job, revision):
    return dict(json.loads(job["payload"]), worker=job["worker"], state=job["state"],
                attempt=job["attempt"], revision=revision, sources_revision=SOURCES)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    create = actions.add_parser("plan", help="create immutable queues and a fresh local ledger")
    create.add_argument("--csv", type=Path, required=True)
    create.add_argument("--workers", type=int, required=True)
    create.add_argument("--revision", default=REVISION, help="inventory dataset commit")
    create.add_argument("--out", type=Path, required=True)
    for name in ("status", "claim", "resume", "completed", "failed", "retry"):
        sub = actions.add_parser(name)
        sub.add_argument("--out", type=Path, required=True)
        sub.add_argument("--worker", required=True)
        if name not in ("status", "claim", "resume"):
            sub.add_argument("--cpv", required=True)
            sub.add_argument("--attempt", type=int, required=True)
    args = parser.parse_args()
    try:
        result = plan(args) if args.action == "plan" else checkpoint(args)
    except (ValueError, OSError, csv.Error, sqlite3.Error, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
