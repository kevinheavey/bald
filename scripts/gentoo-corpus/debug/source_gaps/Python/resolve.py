"""Recover verified dev-python distfiles for the pinned debug gap."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote

import pyarrow as pa
import pyarrow.parquet as pq

from python_gap import SOURCE_BASE, TREE, fetch, inputs, sha

RAW = f"https://raw.githubusercontent.com/gentoo/gentoo/{TREE}/"


def verify(path, manifest):
    rows = [
        line.split() for line in manifest.splitlines() if line.split()[:2] == ["DIST", path.name]
    ]
    if len(rows) != 1:
        raise ValueError(f"missing or ambiguous DIST for {path.name}")
    _, _, size, blake, b2, sha512, s5 = rows[0]
    if (blake, sha512) != ("BLAKE2B", "SHA512") or int(size) != path.stat().st_size:
        raise ValueError(f"bad DIST metadata for {path.name}")
    for algo, expected in (("blake2b", b2), ("sha512", s5)):
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, algo).hexdigest() != expected:
                raise ValueError(f"{algo} mismatch for {path.name}")


def archive(cache, name, manifest, index, alternatives):
    bucket = hashlib.blake2b(name.encode()).hexdigest()[:2]
    relative = f"distfiles/{bucket}/{quote(name)}"
    urls = []
    if name in index:
        urls.append((SOURCE_BASE + quote(index[name]["file"]), index[name]["sha256"]))
    urls.append(("https://distfiles.gentoo.org/" + relative, None))
    urls.extend((url, None) for url in alternatives)
    errors = []
    for url, expected in urls:
        try:
            path = fetch(url, cache / hashlib.sha256(url.encode()).hexdigest() / name, expected)
            verify(path, manifest)
            return path, url
        except (subprocess.CalledProcessError, ValueError) as exc:
            errors.append(str(exc))
    raise ValueError(" | ".join(errors))


# Reviewed SRC_URI overrides at TREE. All 72 configurations disable test and
# verify-provenance. The optional rust/native-extensions crate sets are enabled.
GITHUB = set(
    """blake3 cheetah3 cwcwidth hiredis line-profiler logbook lzallright
ml-dtypes multidict peewee pybind11 pycryptodome pyh2o rfc3161-client scikit-learn
tagpy watchfiles zstandard""".split()
)
RENAME = {
    "blake3": "blake3-py",
    "hiredis": "hiredis-py",
    "line-profiler": "line_profiler",
    "ml-dtypes": "ml_dtypes",
    "zstandard": "python-zstandard",
}
SPECIAL = {
    "apsw": "apsw-3.53.4.0.zip",
    "protobuf": "protobuf-7.35.1.py.tar.gz",
    "pyarrow": "apache-arrow-26.0.1.tar.gz",
    "pyaudio": "PyAudio-0.2.14.tar.gz",
    "pyicu": "pyicu-v2.17.tar.bz2",
    "pypy-exe": "pypy2.7-v8.0.1-src.tar.gz pypy2.7-gentoo-patches-8.0.1.tar.xz",
}
EXTRA = {
    "ast-serialize": "ast_serialize-0.13.1-crates.tar.xz",
    "ml-dtypes": "eigen-bc3b39870ecb690a623a3f49149a358b95c5781d.tar.bz2",
    "pydantic": "pydantic_core-2.50.4.tar.gz",
    "rfc3161-client": "cryptography-ffde75a2b594822c740a2e4748b56c00548302bf.gh.tar.gz",
}


def select(row, recipe):
    pn = Path(row["cp"]).name
    pv = re.sub(r"-r\d+$", "", row["cpv"].removeprefix(row["cp"] + "-"))
    use = set(row["use"].split())
    if use & {"test", "verify-provenance"}:
        raise ValueError("unsupported test or provenance flags")
    if pn in SPECIAL:
        names = SPECIAL[pn].split()
    elif pn in GITHUB:
        names = [f"{RENAME.get(pn, pn)}-{pv}.gh.tar.gz"]
    else:
        names = [f"{pn.replace('-', '_')}-{pv.replace('_p', '.post')}.tar.gz"]
    if pn in EXTRA:
        names.append(EXTRA[pn])
    result = {name: [] for name in names}
    if "CARGO_CRATE_URIS" in recipe:
        crates = re.search(r'^CRATES="([^"]*)"', recipe, re.M)[1].split()
        for crate in crates:
            project, version = crate.split("@")
            name = f"{project}-{version}.crate"
            result[name] = [f"https://static.crates.io/crates/{project}/{name}"]
    return result


def recipe_paths(row, cache):
    directory = Path(row["cp"])
    if row["tree_commit"] != TREE or directory.parent != Path("dev-python"):
        raise ValueError("unexpected release recipe")
    ebuild = directory / (Path(row["cpv"]).name + ".ebuild")
    recipe = fetch(RAW + str(ebuild), cache / ebuild).read_text()
    files = [ebuild, directory / "Manifest"]
    # The pinned recipes reference only literal, PN and P patch names.
    for name in re.findall(r'\$\{FILESDIR\}"?/([^"\s]+)', recipe):
        name = name.replace("${PN}", directory.name)
        name = name.replace("${P}", re.sub(r"-r\d+$", "", ebuild.stem))
        if Path(name).name != name or not name.endswith(".patch"):
            raise ValueError(f"unknown patch expression {name}")
        files.append(directory / "files" / name)
    for path in files[1:]:
        fetch(RAW + str(path), cache / path)
    return files


def stage(row, files, cache, index, out, pool):
    cpv = row["cpv"]
    recipe = (cache / files[0]).read_text()
    if set(row["restrict"].split()) - {"test"} or re.search(
        r"RESTRICT.*\b(fetch|mirror|bindist)\b", recipe
    ):
        return dict(cpv=cpv, status="restricted", reason="release or ebuild restriction")
    manifest = (cache / files[1]).read_text()
    wanted = select(row, recipe)
    archives, errors = [], {}
    dest = out / cpv
    dist = dest / "build/distfiles"

    def resolve(item):
        name, alternatives = item
        try:
            path, url = archive(cache / "archives", name, manifest, index, alternatives)
            return dict(
                cpv=cpv,
                file=name,
                url=url,
                sha256=sha(path),
                size=path.stat().st_size,
                license=row["license"],
            ), path
        except ValueError as exc:
            return None, str(exc)

    for name, (record, path) in zip(wanted, pool.map(resolve, wanted.items())):
        if record is None:
            errors[name] = path
        else:
            archives.append((record, path))
    if errors:
        return dict(
            cpv=cpv,
            status="partial" if archives else "missing",
            verified=[a for a, _ in archives],
            errors=errors,
        )

    dist.mkdir(parents=True)
    for record, path in archives:
        shutil.copyfile(path, dist / record["file"])
    hashes = {}
    for path in files:
        target = dest / "tree" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(cache / path, target)
        hashes[str(path)] = sha(target)
    rows = [a for a, _ in archives]
    pq.write_table(pa.Table.from_pylist(rows), dest / "sources.parquet")
    config = dict(
        cpv=cpv,
        use=row["use"],
        ebuild="gentoo/" + str(files[0]),
        ebuild_sha256=hashes[str(files[0])],
        base_recipe=False,
        files=[a["file"] for a in rows],
    )
    evidence = dict(cpv=cpv, revision=TREE, configurations=[config], files=hashes, archives=rows)
    (dest / "recipe.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return dict(cpv=cpv, revision=TREE, status="staged", configurations=1, archives=len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache = args.cache
    packages, index = inputs(cache)
    with ThreadPoolExecutor(8) as pool:
        groups = list(pool.map(lambda r: recipe_paths(r, cache), packages))
        paths = sorted(p for group in groups for p in group)
        sums = "".join(f"{p} {sha(cache / p)}\n" for p in paths)
        if hashlib.sha256(sums.encode()).hexdigest() != (
            "acc332644457472a18883cac0d7b21bc090ada6e5aba62d82203c703fa5a8db2"
        ):
            raise ValueError("pinned recipe, patch or Manifest mismatch")
        args.out.mkdir(parents=True)
        results = [
            stage(r, files, cache, index, args.out, pool) for r, files in zip(packages, groups)
        ]
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    counts = Counter(r["status"] for r in results)
    print(dict(counts), "archives", sum(r.get("archives", 0) for r in results))
    return int(counts["staged"] != len(results))


if __name__ == "__main__":
    raise SystemExit(main())
