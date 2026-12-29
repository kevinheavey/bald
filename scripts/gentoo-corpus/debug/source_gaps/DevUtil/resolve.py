"""Stage reviewed dev-util sources for the pinned Gentoo debug gap."""

import argparse
import hashlib
import json
import re
import shutil
import sys
import tempfile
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
BASE = f"{mirrors.HF}/resolve/{REV}/"
DEBUG = "51a9e0319ffde84b42b1c3d69bbe2b5962996fd34a2ffd739bb1f39edea1a49e"


def gap(invocations, debug, indexed):
    release = {c for c in invocations if c.startswith("dev-util/")}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    remaining = release - done
    missing = remaining - {r["cpv"] for r in indexed}
    print(f"release={len(release)} debug={len(release & done)} "
          f"exact={len(remaining - missing)} gap={len(missing)}")
    return missing


def inputs(cache, pool):
    root = cache / "data/info"
    listing = mirrors.download(
        f"https://huggingface.co/api/datasets/{snapshot.DATA}/revision/{REV}", cache / "info"
    )
    paths = sorted(
        (x["rfilename"] for x in json.loads(listing.read_bytes())["siblings"]
         if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", x["rfilename"])),
        key=Path,
    )
    debug = list(pool.map(lambda p: mirrors.download(BASE + p, root / p), paths))
    fingerprint = hashlib.sha256()
    for name, path in zip(paths, debug):
        fingerprint.update(name.encode() + bytes.fromhex(mirrors.digest(path)))
    if fingerprint.hexdigest() != DEBUG:
        raise ValueError("incomplete or corrupt debug package tables")

    def checked(url, path, key):
        mirrors.download(url, path)
        sources.verify(path, snapshot.INPUTS[key][1], None, key)
        return path

    inv = checked(BASE + "invocations.parquet", root / "invocations.parquet", "invocations.parquet")
    pkg = checked(BASE + "packages.parquet", root / "packages.parquet", "release.parquet")
    src = checked(sources.BASE + "sources.parquet", cache / "data/si/sources.parquet", "sources.parquet")
    indexed = pq.read_table(src).to_pylist()
    missing = gap(
        pq.read_table(inv, columns=["cpv"])["cpv"].to_pylist(),
        pq.read_table(debug, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist(),
        indexed,
    )
    columns = ["cp", "cpv", "tree_commit", "use", "restrict", "license"]
    rows = [r for r in pq.read_table(pkg, columns=columns).to_pylist() if r["cpv"] in missing]
    if len(rows) != len(missing) or {r["cpv"] for r in rows} != missing:
        raise ValueError("missing or ambiguous release metadata")
    tree = checked(snapshot.INPUTS["tree.tgz"][0], cache / "tree.tgz", "tree.tgz")
    return rows, snapshot.recipes(tree, rows), {Path(r["file"]).name: r for r in indexed}


# Audited against the pinned tree and release flags. Most recipes use P.tar.gz.
def select(row, text):
    if mirrors.restricted(row, text):
        raise sources.Restricted("release or recipe RESTRICT")
    if row["tree_commit"] != snapshot.TREE or {"doc", "test", "verify-sig"} & set(row["use"].split()):
        raise ValueError("unreviewed tree or USE flags")
    pn = Path(row["cp"]).name
    p = re.sub(r"-r\d+$", "", Path(row["cpv"]).name)
    pv = p.removeprefix(pn + "-")
    main = {
        "cargo-pgrx": f"pgrx-{pv}.tar.gz",
        "dissembler": f"dissembler_{pv}.tgz",
        "docker-distribution-pruner": f"{pn}-v{pv}.tar.bz2",
        "gitlab-cli": p + ".tar.bz2",
        "hipify-clang": f"HIPIFY-{pv}.tar.gz",
        "mesa_clc": f"mesa-{pv}.tar.xz",
        "tea": p + ".gitea.tar.gz",
        "wayland-scanner": f"wayland-{pv}.tar.xz",
    }
    if pn == "makeheaders":
        ids = dict(re.findall(r'^ARTIFACT_(C|HTML)="([a-f0-9]{64})"', text, re.M))
        return [f"{pn}-{ids[ext]}.{ext.lower()}" for ext in ("C", "HTML")]
    if pn in {"cargo-tarpaulin", "clang-extract", "shards", "wasm3"}:
        main[pn] = p + ".gh.tar.gz"
    if pn in {"libabigail", "lxqt-build-tools", "mdds", "re2c", "shader-slang"}:
        main[pn] = p + ".tar.xz"
    names = [main.get(pn, p + ".tar.gz")]
    uris = " ".join(re.findall(r'^\s*SRC_URI\+?="([^"]*)"', text, re.M))
    for suffix in ("-deps.tar.xz", "-vendor.tar.xz"):
        if suffix in uris:
            names.append(p + suffix)
    if "-crates.tar.xz" in uris:
        base = p
        if pn == "bindgen":
            base = "rust-" + p
        elif pn in {"cargo-pgrx", "cargo-tarpaulin"}:
            base = p.removeprefix("cargo-")
        names.append(base + "-crates.tar.xz")
    if "${CARGO_CRATE_URIS}" in uris:
        crates = re.search(r'^CRATES="([^"]*)"', text, re.M)[1].split()
        names.extend(crate.replace("@", "-") + ".crate" for crate in crates)
    extra = {
        "amdsmi": ["esmi_ib_library-5.2.1.1.tar.gz"],
        "diffball": [p + "-bug_543310_stack_buffer_overflows.patch",
                     p + "-bug_708736_cseek_xz_reset_avail_in_out.patch"],
        "hip": [f"rocm-clr-{pv}.tar.gz"],
        "libabigail": [p + "-docs.tar.xz"],
        "shards": ["crystal-molinillo-0.2.0.gh.tar.gz"],
    }
    return names + extra.get(pn, [])


def plan(rows, files):
    jobs, plans = {}, {}
    for row in rows:
        cpv, cp = row["cpv"], row["cp"]
        recipe = cp + "/" + Path(cpv).name + ".ebuild"
        try:
            names = select(row, files[recipe].decode())
        except sources.Restricted:
            continue
        manifest = files[cp + "/Manifest"].decode().splitlines()
        if not names or len(names) != len(set(names)):
            raise ValueError(f"empty or duplicate selection for {cpv}")
        for name in names:
            if Path(name).name != name or name in (".", ".."):
                raise ValueError(name)
            matches = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
            if len(matches) != 1 or jobs.setdefault(name, matches[0]) != matches[0]:
                raise ValueError(f"missing or conflicting DIST for {cpv} {name}")
        plans[cpv] = names
    return plans, jobs


def stage(cache, out, row, files, archives):
    cpv, directory = row["cpv"], row["cp"] + "/"
    recipe = directory + Path(cpv).name + ".ebuild"
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        dest = Path(tmp) / "stage"
        dist = dest / "build/distfiles"
        dist.mkdir(parents=True)
        for item in archives:
            name = item["file"]
            shutil.copyfile(mirrors.cached(cache, item["url"], name), dist / name)
        hashes = {}
        for name, data in files.items():
            if name in (recipe, directory + "Manifest", directory + "metadata.xml") or name.startswith(
                directory + "files/"
            ):
                path = dest / "tree" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                hashes[name] = snapshot.sha(data)
        config = dict(row, ebuild=recipe, ebuild_sha256=hashes[recipe],
                      files=[a["file"] for a in archives])
        record = dict(cpv=cpv, revision=snapshot.TREE, configurations=[config],
                      files=hashes, archives=archives)
        (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
        pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), dest / "sources.parquet")
        dest.rename(out / cpv)


def resolve(cache, out, rows, files, index, pool):
    plans, jobs = plan(rows, files)
    out.mkdir(parents=True)
    (out / "dev-util").mkdir()

    def fetch(name):
        return mirrors.archive(cache, name, index, jobs[name])

    results = dict(zip(jobs, pool.map(fetch, jobs)))
    report, records = [], []
    for row in rows:
        cpv = row["cpv"]
        if cpv not in plans:
            report.append(dict(cpv=cpv, status="restricted", reason="release or recipe RESTRICT"))
            continue
        items = [results[name] for name in plans[cpv]]
        status = mirrors.status(items)
        if status == "resolved":
            archives = [dict(cpv=cpv, license=row["license"], **item) for item in items]
            stage(cache, out, row, files, archives)
            records.extend(archives)
            status = "staged"
        report.append(dict(cpv=cpv, status=status, archives=items))
    pq.write_table(pa.Table.from_pylist(records, schema=sources.SOURCE_SCHEMA), out / "sources.parquet")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    counts = Counter(r["status"] for r in report)
    print(dict(counts), len(records), "verified rows")
    return int(counts["staged"] != len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with ThreadPoolExecutor(10) as pool:
        return resolve(args.cache, args.out, *inputs(args.cache, pool), pool)


if __name__ == "__main__":
    raise SystemExit(main())
