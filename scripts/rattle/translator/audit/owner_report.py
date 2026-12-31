"""Check evidence and pool independent trials of the generated export consumers."""
import argparse
import hashlib
import json
from pathlib import Path

from link_report import matching, timing
from link_workload import ALL, CASES, MAX_MAP_ATTEMPTS, TIMED
from owner_workload import DSOS, dso_name


def observations(rows):
    result = {}
    for w in (1, 2, 4):
        result[str(w)] = timing([r[str(w)] for r in rows], w)
    for row in rows:
        if set(row["mappings"]) != set(TIMED):
            raise ValueError("missing mapping trace")
        for entry in row["mappings"].values():
            discarded = entry["discarded_incomplete"]
            if type(discarded) is not int or not 0 <= discarded < MAX_MAP_ATTEMPTS:
                raise ValueError("invalid number of discarded traces")
            if not set(entry["syscalls"]) <= {"mmap", "munmap", "mremap", "mprotect", "madvise"}:
                raise ValueError("unrecognized mapping call")
            for group in ("syscalls", "errors", "files", "advice"):
                if any(type(count) is not int or count < 1 for count in entry[group].values()):
                    raise ValueError("invalid mapping count")
            for op in ("mmap", "munmap"):
                if entry["syscalls"].get(op, 0) <= 0:
                    raise ValueError("missing mapping lifecycle")
    result["mappings"] = [r["mappings"] for r in rows]
    return result


def hits(data, expected):
    names = data["trace"]
    if not names or names != sorted(set(names)) or not set(names) <= expected:
        raise ValueError("missing, duplicate or unrecognized operations")
    return set(names)


def operations(manifest):
    operations = manifest["operations"]
    expected = set(operations.values())
    if (not expected or len(expected) != len(operations) or sorted(operations) != manifest["producer"]["symbols"]
            or set(manifest["images"]) != set(ALL)):
        raise ValueError("incomplete consumer manifest")
    return expected


def aggregate(paths):
    if len(paths) < 2 or len(set(p.resolve() for p in paths)) != len(paths):
        raise ValueError("provide at least two independent runs")
    inputs = matching([(p / "inputs.json").read_bytes() for p in paths], "build manifest")
    manifest = json.loads(inputs)
    expected = operations(manifest)
    report = dict(manifest_sha256=hashlib.sha256(inputs).hexdigest(), workloads={})
    libraries = [json.loads((p / "exports.json").read_bytes()) for p in paths]
    names = {dso_name(*case) for case in DSOS}
    if any(set(data) != names for data in libraries):
        raise ValueError("unexpected dynamic test set")
    covered = set()
    for case in DSOS:
        name = dso_name(*case)
        rows = [data[name] for data in libraries]
        fields = ("object_sha256", "sha256", "symbols", "trace")
        result = {k: matching([r[k] for r in rows], name + " " + k) for k in fields}
        if result["symbols"] != case[0]:
            raise ValueError("wrong number of symbols")
        covered.update(hits(result, expected))
        report["workloads"][name] = dict(result, **observations(rows))
    if covered != expected:
        raise ValueError(("unmatched public operations", sorted(covered ^ expected)))
    for label, members, count, gap in CASES:
        rows = [json.loads((p / (label + ".json")).read_bytes()) for p in paths]
        fields = ["output", "members", "sites", "gap"]
        if label == "small":
            fields.extend(("errors", "other"))
        result = {k: matching([r[k] for r in rows], label + " " + k) for k in fields}
        hits(result["output"], expected)
        if (result["members"], result["sites"], result["gap"]) != (members, members * count, gap):
            raise ValueError("wrong relocation workload")
        if label == "small" and (len(result["errors"]) != 5
                                 or set(result["other"]) != {"zlib", "zstd", "thin", "full", "rela", "i386"}):
            raise ValueError("missing diagnostic or output variants")
        report["workloads"][label] = dict(result, **observations(rows))
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folders", type=Path, nargs="+")
    print(json.dumps(aggregate(cli.parse_args().folders), sort_keys=True, indent=2))
