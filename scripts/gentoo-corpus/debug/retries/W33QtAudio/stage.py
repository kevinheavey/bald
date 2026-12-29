"""Extend the pinned Qt retry with the exact QtAudio build providers."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
from retries.Qt import retry_qt as qt

TARGETS = json.loads((HERE / "targets.json").read_bytes())

# The runtime subsets omit build tools and some SVG plugins. These release
# jobs reference the exact binary builds recorded in the targets' VDBs.
TOOLS = "dev-qt/qttools-6.11.3"
SVG = "dev-qt/qtsvg-6.11.3"
DONORS = {
    TOOLS: ("app-crypt/xca-2.9.0-r2", "kde-apps/kde-dev-utils-26.08.3"),
    SVG: ("app-admin/calamares-3.4.2-r1", "media-sound/kmetronome-1.4.1"),
}

# VMPK's man page names this DTD by an absolute path. The release VDB
# includes it, but the base and runtime GPKGs do not.
VMPK = "media-sound/vmpk-0.9.1-r1"
DTD = {
    "cpv": "app-text/docbook-xml-dtd-4.4-r3",
    "file": "docbook-xml-4.4.zip",
    "sha256": "02f159eb88c4254d95e831c51c144b1863b216d909b5ff45743a1ce6f5273090",
    "url": "https://www.oasis-open.org/docbook/xml/4.4/docbook-xml-4.4.zip",
}


def stage_dtd(cache, out, seed, build, online):
    if DTD["cpv"] not in dict(json.loads(build["dependencies"])):
        raise ValueError("wrong DocBook dependency")
    manifest = out / "tree/app-text/docbook-xml-dtd/Manifest"
    entry, = [line.split() for line in manifest.read_text().splitlines()
              if line.startswith("DIST " + DTD["file"] + " ")]
    archive = qt.obtain(cache / DTD["file"], DTD["url"], DTD["sha256"], online)
    qt.check(archive, entry[entry.index("SHA512") + 1], "sha512")
    shutil.copy(archive, seed)


def rows(cache, table, keys, column="cpv"):
    data = pq.read_table(cache / (table + ".parquet"), filters=[(column, "in", sorted(keys))])
    result = {r[column]: r for r in data.to_pylist()}
    if len(result) != len(data) or result.keys() != set(keys):
        raise ValueError(f"missing or duplicate {table} row")
    return result


def supplements(build, providers, donors):
    installed = dict(json.loads(build["dependencies"]))
    extra = {}
    for cpv, jobs in DONORS.items():
        if cpv in providers or (cpv == SVG and cpv not in installed):
            continue
        # Comparing only CPV and USE confuses distinct Qt builds.
        expected = installed[cpv]
        matches = [(job, donors[job][cpv]) for job in jobs if cpv in donors[job]
                   and all(donors[job][cpv].get(k) == v for k, v in expected.items())]
        if len(matches) != 1:
            raise ValueError(f"{build['cpv']}: no unique exact provider for {cpv}")
        job, item = matches[0]
        extra[cpv] = dict(item, runtime_cpv=job)
    return extra


def checked_plan(path):
    plan = json.loads(path.read_bytes())
    target = TARGETS[plan["recipe"]["cpv"]]
    qt.check(path, target["plan_sha256"])
    archive, = plan["recipe"]["archives"]
    if (archive["file"], archive["sha256"]) != (target["archive"], target["sha256"]):
        raise ValueError("wrong source archive")
    qt.check(path.parent / "distfiles" / archive["file"], archive["sha256"])
    if plan["recipe"]["cpv"] == VMPK:
        qt.check(path.parent / DTD["file"], DTD["sha256"])
    return plan


def prepare(cache, out, targets, online):
    if not targets or set(targets) - TARGETS.keys() or len(set(targets)) != len(targets):
        raise ValueError("supply distinct exact QtAudio CPVs")
    # Verifies the pilot, base, tree, release and source indexes, recipe
    # files, distfiles and the per-target runtime GPKGs even on cache hits.
    qt.prepare(cache, out, targets, online)
    pins = json.loads((cache / "provenance.json").read_bytes())
    jobs = {c for names in DONORS.values() for c in names}
    builds = rows(cache, "packages", jobs | set(targets))
    runtime = rows(cache, "runtime", jobs)
    objects = rows(cache, "objects", {d["sha256"] for r in runtime.values()
                                       for d in r["dependencies"]}, "sha256")
    donors = {c: qt.join(builds[c], runtime[c], objects, pins) for c in jobs}

    with tarfile.open(cache / "tree.tgz", "r|gz") as tree:
        for member in tree:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(("dev-qt/qttools/", "dev-qt/qtsvg/")) or (
                    VMPK in targets and member.name == "app-text/docbook-xml-dtd/Manifest"):
                tree.extract(member, out / "tree", filter="data")

    # Use the shared target-scoped compile hook. It rejects absent, stale
    # or disagreeing A observations and preserves the pilot's compile.sh.
    subprocess.run([sys.executable, DEBUG / "capture_archives.py", "--out", out / "capture.sh"],
                   check=True)
    for cpv in targets:
        seed = out / cpv.replace("/", "__")
        plan = json.loads((seed / "retry.json").read_bytes())
        build = builds[cpv]
        if cpv == VMPK:
            stage_dtd(cache, out, seed, build, online)
            plan["docbook"] = DTD
        providers = plan["providers"]
        for name, item in supplements(build, providers, donors).items():
            path = qt.binary(cache, item, online)
            shutil.copy(path, seed / "binpkgs" / (name + ".gpkg.tar"))
            providers[name] = item
        archive, = plan["recipe"]["archives"]
        (seed / "distfile.sha256").write_text(f"{archive['sha256']}  {archive['file']}\n")
        shutil.copy(out / "capture.sh", seed)
        shutil.copy(HERE / "guest.sh", seed)
        plan.update(output=TARGETS[cpv]["output"], release_ldflags=build["ldflags"],
                    package_use=build["package_use"], linker=pins["linker_sha256"])
        (seed / "retry.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
        checked_plan(seed / "retry.json")
        print(cpv, len(providers), "providers,", archive["file"], archive["sha256"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(TARGETS)
    if args.fetch:
        with tempfile.TemporaryDirectory() as out:
            prepare(args.cache, Path(out), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)


if __name__ == "__main__":
    main()
