# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Generate private case-role hints from local inputs. See role-evidence.md."""

import argparse
from collections import defaultdict
from hashlib import file_digest
import json
from pathlib import Path
import posixpath
import re
import shlex

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq


REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
RELEASE_SHA256 = "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5"
COLUMNS = ["cpv", "case_id", "cwd", "output", "exit", "output_kind"]
CPV = re.compile(r"([\w+-]+/([\w+.-]+))-[0-9][\w.]*?(?:-r[0-9]+)?")
ROLES = {"shipped", "build-internal", "test"}


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def rows(path, columns, packages=None):
    if packages is not None:
        packages = pa.array(sorted(packages))
    for batch in pq.ParquetFile(path).iter_batches(columns=columns, batch_size=8192):
        if set(batch.schema.names) != set(columns):
            raise ValueError(f"missing columns in {path}")
        if packages is not None:
            batch = batch.filter(pc.is_in(batch.column("cpv"), value_set=packages))
        yield from batch.to_pylist()


def candidates(path):
    if path.suffix == ".parquet":
        # Do not use an existing public role as evidence for itself.
        yield from rows(path, COLUMNS)
    else:
        for cpv, package in json.loads(path.read_bytes())["packages"].items():
            for capture, case in package["candidates"].items():
                yield dict(cpv=cpv, capture_sha256=capture, case_id=case["case_id"],
                           cwd=case["cwd"], output=case["output"])


def target(row):
    if not posixpath.isabs(row["cwd"]) or not row["output"]:
        raise ValueError(f"invalid output location for {row['case_id']}")
    return posixpath.normpath(posixpath.join(row["cwd"], row["output"]))


def release_index(records, wanted):
    index = defaultdict(dict)
    for row in records:
        if row["cpv"] not in wanted or row["exit"] != 0 or not row["output"]:
            continue
        path = target(row)
        name = posixpath.basename(path)
        if name not in wanted[row["cpv"]] or path == "/dev/null":
            continue
        # Keep distinct links even when they overwrite the very same output.
        key = row["cpv"], name
        case = row["case_id"]
        item = dict(case_id=case, path=path, role=row["role"], kind=row["output_kind"])
        if index[key].setdefault(case, item) != item:
            raise ValueError(f"conflicting release case {case}")
    return index


def install_sources(line):
    """Read literal sources only. Never expand or execute shell or make code."""
    try:
        words = shlex.split(line, comments=True)
    except ValueError:
        return []
    if not words or any(re.search(r"[;&|<>]", w) for w in words):
        return []
    command, *args = words
    if command in {"dobin", "dosbin", "doexe", "dolib.so"}:
        return args
    if command in {"newbin", "newsbin", "newexe", "newlib.so"} and len(args) == 2:
        return args[:1]
    if command == "install":
        if args[:1] == ["-m"] and len(args) >= 2 and re.fullmatch("0?[0-7]{3}", args[1]):
            args = args[2:]
        if not any(a.startswith("-") for a in args):
            return args[:-1]
    return []


def rules(files, wanted):
    evidence = defaultdict(list)
    for cpv, filename in sorted(files):
        if cpv not in wanted:
            raise ValueError(f"unexpected install rules for {cpv}")
        path = Path(filename)
        sha = digest(path)
        for number, line in enumerate(path.read_text().splitlines(), 1):
            for source in install_sources(line):
                name = posixpath.basename(source)
                if name in wanted[cpv]:
                    evidence[cpv, name].append(dict(file=path.name, sha256=sha, line=number,
                                                    source=source, rule=line.strip()))
    return evidence


def suggest(case, index, installs):
    cpv = case["cpv"]
    package = CPV.fullmatch(cpv)
    if not package:
        raise ValueError(f"invalid CPV {cpv}")
    path = target(case)
    name = posixpath.basename(path)
    key = cpv, name
    matches = sorted(index.get(key, {}).values(), key=lambda m: m["case_id"])
    exact = [m for m in matches if m["path"] == path]
    roles = {m["role"] for m in exact}
    hints = installs.get(key, [])
    suggestion = None
    kind = case.get("output_kind")
    if case.get("exit", 0) != 0 or path == "/dev/null" or (
        "output_kind" in case and kind not in ("dyn", "exec")
    ):
        reason = "ineligible-debug-link"
    elif len(roles) > 1:
        reason = "conflicting-release-roles"
    elif not exact:
        reason = "basename-only" if matches else "no-release-match"
    elif not roles <= ROLES:
        reason = "unsupported-release-role"
    elif any(m["kind"] not in ("dyn", "exec") or (kind and m["kind"] != kind) for m in exact):
        reason = "output-kind-mismatch"
    elif hints and roles != {"shipped"}:
        reason = "install-conflict"
    else:
        suggestion = exact[0]["role"]
        reason = "release-and-install" if hints else "exact-release"
    return dict(**case, path=path, package_name_match=name == package[2],
                exact=exact, basename_only=[m for m in matches if m["path"] != path],
                install_rules=hints, suggested_role=suggestion, reason=reason, role=None)


def report(debug, release, files):
    if digest(release) != RELEASE_SHA256:
        raise ValueError(f"release invocations do not match {REVISION}")
    cases = list(candidates(debug))
    if not cases:
        raise ValueError("no debug candidates")
    wanted = defaultdict(set)
    for case in cases:
        wanted[case["cpv"]].add(posixpath.basename(target(case)))
    records = rows(release, COLUMNS + ["role"], wanted)
    index = release_index(records, wanted)
    installs = rules(files, wanted)
    cases.sort(key=lambda c: (c["cpv"], c["case_id"], c.get("capture_sha256", "")))
    return dict(draft=True, release_revision=REVISION, release_sha256=RELEASE_SHA256,
                debug_sha256=digest(debug), cases=[suggest(c, index, installs) for c in cases])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--debug", required=True, type=Path,
                        help="debug invocations.parquet or review_owners draft JSON")
    parser.add_argument("--release", required=True, type=Path, help="root invocations.parquet")
    parser.add_argument("--rules", action="append", nargs=2, metavar=("CPV", "FILE"), default=[])
    args = parser.parse_args()
    try:
        print(json.dumps(report(args.debug, args.release, args.rules), indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
