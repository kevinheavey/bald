"""Stage verified distfiles for the reviewed Apps gap. Never evaluate ebuilds."""

import argparse
import json
import re
import shutil
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from source_gaps.Haskell import resolve as snapshot
from source_gaps.Libraries import resolve as mirrors

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG_HASH = "07aa4ff58dd08588c931b8fa1bf76df902cc5d6e605f1ebf05c5c0923eaad463"
CATEGORIES = ("app-misc/", "app-text/", "app-admin/")


def missing(release, debug, indexed):
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    gap = set()
    for category in CATEGORIES:
        versions = {c for c in release if c.startswith(category)}
        pending = versions - done
        print(category, "release", len(versions), "debug", len(versions & done),
              "exact", len(pending & indexed), "gap", len(pending - indexed))
        gap.update(pending - indexed)
    return gap


def inputs(cache, pool):
    base = f"{snapshot.BASE}/resolve/{REV}/"
    for name, (url, digest) in snapshot.INPUTS.items():
        # The root indexes and Gentoo snapshot have unchanged digests.
        path = mirrors.download(url.replace(snapshot.RELEASE, base), cache / name)
        sources.verify(path, digest, None, name)
    listing = mirrors.download(
        f"https://huggingface.co/api/datasets/{snapshot.DATA}/revision/{REV}", cache / "info"
    )
    paths = sorted(r["rfilename"] for r in json.loads(listing.read_text())["siblings"]
                   if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", r["rfilename"]))

    def fetch(name):
        return mirrors.download(base + name, cache / "debug" / name)

    files = list(pool.map(fetch, paths))
    sums = "".join(f"{name}:{mirrors.digest(path)}\n" for name, path in zip(paths, files))
    if snapshot.sha(sums.encode()) != DEBUG_HASH:
        raise ValueError("incomplete or corrupt debug tables")
    debug = pq.read_table(files, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])["cpv"].to_pylist()
    index = pq.read_table(cache / "sources.parquet").to_pylist()
    gap = missing(release, debug, {r["cpv"] for r in index})
    cols = ["cp", "cpv", "use", "license", "restrict", "tree_commit"]
    rows = [r for r in pq.read_table(cache / "release.parquet", columns=cols).to_pylist()
            if r["cpv"] in gap]
    if Counter(r["cpv"] for r in rows) != Counter(gap) or any(
        r["tree_commit"] != snapshot.TREE for r in rows
    ):
        raise ValueError("missing, ambiguous or unpinned recipe")
    return rows, {Path(r["file"]).name: r for r in index}


# Reviewed SRC_URI at snapshot.TREE, including renames and Go bundles.
SUFFIX = {
    "chroot_safe": ".tgz", "hcloud": ".tar.xz", "rnv": ".tar.xz",
    "zathura-cb": ".tar.xz", "zathura-ps": ".tar.xz",
    **dict.fromkeys("exo ttyplot battop jf pet siegfried".split(), ".gh.tar.gz"),
}
DEPS = set("cli53 filebeat faq go-jira mkcert pet siegfried wally-cli".split())
RENAMES = {
    "apache-tools": "httpd-2.4.72.tar.bz2",
    "chrootuid": "chrootuid1.3.tar.gz",
    "doas": "OpenDoas-6.8.2.tar.gz",
    "logmon": "LogMon-0.4.4.tar.bz2",
    "sudo": "sudo-1.9.17p2.tar.gz",
    "qlcplus": "QLC+_4.14.4.tar.gz",
}


def select(row, recipe, manifest):
    if mirrors.restricted(row, recipe):
        raise mirrors.Restricted("release or ebuild restriction")
    use = set(row["use"].split())
    if use & {"verify-sig", "test"}:
        raise ValueError("unreviewed USE flags")
    pn = Path(row["cp"]).name
    p = re.sub(r"-r\d+$", "", Path(row["cpv"]).name)
    if pn == "manpager":
        return []
    if pn in {"oneko", "xtail", "fbpdf"}:
        # Every DIST entry belongs to this recipe, including images and patches.
        return list(manifest)
    names = [RENAMES.get(pn, p + SUFFIX.get(pn, ".tar.gz"))]
    if pn in DEPS or (pn == "jpipe" and "python" not in use):
        names.append(p + "-deps.tar.xz")
    if pn in {"kubectx", "fx"}:
        names.append(p + "-vendor.tar.xz")
    if pn == "siegfried":
        names.append(p + "-data.zip")
    if "${CARGO_CRATE_URIS}" in recipe:
        crates, = re.findall(r'^CRATES="([^"]+)"', recipe, re.M)
        names.extend(crate.replace("@", "-") + ".crate" for crate in crates.split())
    return names


def plan(rows, files):
    jobs, plans, blocked = {}, {}, {}
    for row in rows:
        cpv, directory = row["cpv"], row["cp"] + "/"
        recipe = files[directory + Path(cpv).name + ".ebuild"].decode()
        manifest = {}
        for line in files.get(directory + "Manifest", b"").decode().splitlines():
            if line.startswith("DIST "):
                fields = line.split()
                if fields[1] in manifest:
                    raise ValueError("duplicate DIST " + fields[1])
                manifest[fields[1]] = fields
        try:
            names = select(row, recipe, manifest)
        except mirrors.Restricted as exc:
            blocked[cpv] = str(exc)
            continue
        if not names and (cpv != "app-text/manpager-1" or not files.get(directory + "files/manpager.c")):
            raise ValueError("no sources for " + cpv)
        for name in names:
            if jobs.setdefault(name, manifest[name]) != manifest[name]:
                raise ValueError("conflicting DIST " + name)
        plans[cpv] = names
    return jobs, plans, blocked


def stage(cache, out, row, files, archives):
    cpv, directory = row["cpv"], row["cp"] + "/"
    recipe = directory + Path(cpv).name + ".ebuild"
    dest = out / cpv
    hashes = {}
    for name, data in files.items():
        if name in (recipe, directory + "Manifest", directory + "metadata.xml") or name.startswith(
            directory + "files/"
        ):
            target = dest / "tree" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[name] = snapshot.sha(data)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in archives:
        name = item["file"]
        shutil.copyfile(mirrors.cached(cache, item["url"], name), dist / name)
    config = dict(row, ebuild="gentoo/" + recipe, ebuild_sha256=hashes[recipe],
                  files=[a["file"] for a in archives], base_recipe=False)
    record = dict(cpv=cpv, revision=snapshot.TREE, configurations=[config],
                  files=hashes, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), dest / "sources.parquet")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache, out = args.cache, args.out
    out.mkdir(parents=True)
    with ThreadPoolExecutor(8) as pool:
        rows, index = inputs(cache, pool)
        files = snapshot.recipes(cache / "tree.tgz", rows)
        jobs, plans, blocked = plan(rows, files)

        def fetch(name):
            return mirrors.archive(cache, name, index, jobs[name])

        results = dict(zip(jobs, pool.map(fetch, jobs)))
    report, staged = [], []
    for row in rows:
        cpv = row["cpv"]
        if cpv in blocked:
            report.append(dict(cpv=cpv, status="restricted", reason=blocked[cpv]))
            continue
        items = [results[n] for n in plans[cpv]]
        if items and mirrors.status(items) != "resolved":
            report.append(dict(cpv=cpv, status=mirrors.status(items), archives=items))
            continue
        archives = [dict(cpv=cpv, license=row["license"], **item) for item in items]
        stage(cache, out, row, files, archives)
        staged.extend(archives)
        report.append(dict(cpv=cpv, status="staged", configurations=1, archives=len(archives)))
    pq.write_table(pa.Table.from_pylist(staged, schema=sources.SOURCE_SCHEMA), out / "sources.parquet")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    counts = Counter(r["status"] for r in report)
    print(dict(counts), len(staged), "archive rows")
    return int(counts["staged"] != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())
