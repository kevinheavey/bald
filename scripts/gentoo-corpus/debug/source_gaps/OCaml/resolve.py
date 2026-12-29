#!/usr/bin/env python3
"""Stage verified dev-ml source gaps from the December 29 public snapshot."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import quote

import pyarrow as pa
import pyarrow.parquet as pq

PUBLIC = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCE = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
PINS = {
    "invocations.parquet": "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5",
    "packages.parquet": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "src/sources.parquet": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
}
DEBUG = "a39342aafcd315c89f1862696cfb4d28ce6e1afa6709168d988cba93bcb27f40"
RECIPES = "e7314e83d105c659004a2c9595b5837d86b052a4f5b4a2fe2bdfb4929b18d590"
SCHEMA = pa.schema([
    ("cpv", pa.string()), ("file", pa.string()), ("url", pa.string()),
    ("sha256", pa.string()), ("size", pa.int64()), ("license", pa.string()),
])


def digest(path, algorithm="sha256"):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, algorithm).hexdigest()


def check_set(root, paths, expected):
    checksum = hashlib.sha256()
    for path in sorted(paths, key=str):
        checksum.update(str(path).encode() + bytes.fromhex(digest(root / path)))
    if checksum.hexdigest() != expected:
        raise ValueError(f"incomplete or changed inputs under {root} (expected {expected})")


def rows(path, columns):
    return pq.ParquetFile(path).read(columns=columns.split()).to_pylist()


def gap(release, debug, sources):
    cpvs = {r["cpv"] for r in release if r["cpv"].startswith("dev-ml/")}
    remaining = cpvs - {r["cpv"] for r in debug if r["exit"] == 0}
    missing = remaining - {r["cpv"] for r in sources}
    print(f"release={len(cpvs)} debug={len(cpvs - remaining)} "
          f"indexed={len(remaining - missing)} gap={len(missing)}")
    return sorted(missing)


def inventory(root):
    for name, expected in PINS.items():
        if digest(root / name) != expected:
            raise ValueError(f"wrong revision or corrupt {name}")
    shards = [p.relative_to(root) for p in root.glob("gentoo-debug/**/invocations.parquet")]
    check_set(root, shards, DEBUG)
    debug = (r for p in shards for r in rows(root / p, "cpv exit"))
    sources = rows(root / "src/sources.parquet", "cpv file size sha256")
    missing = gap(rows(root / "invocations.parquet", "cpv"), debug, sources)
    packages = {}
    for r in rows(root / "packages.parquet", "cpv cp use license restrict tree_commit"):
        if r["cpv"] in missing:
            if r["tree_commit"] != TREE or r["cpv"] in packages:
                raise ValueError(f"unexpected package record {r['cpv']}")
            packages[r["cpv"]] = r
    paths = [Path("eclass/llvm.org.eclass")]
    for cpv in missing:
        package = packages[cpv]
        directory = Path(package["cp"])
        files = [p.relative_to(root) for p in (root / directory).rglob("*")
                 if p.is_file() and ("files" in p.relative_to(root).parts
                                     or p.name in ("Manifest", "metadata.xml", cpv[7:] + ".ebuild"))]
        package["paths"] = sorted(files)
        paths.extend(files)
    check_set(root, paths, RECIPES)
    indexed = defaultdict(list)
    for r in sources:
        indexed[Path(r["file"]).name].append(r)
    return [packages[c] for c in missing], indexed


def distfile(package, recipe):
    cpv = package["cpv"]
    # llvm.org_set_globals, tar case for major >=19. No patchset or manpages.
    if cpv == "dev-ml/llvm-23.1.7" and "verify-sig" not in package["use"].split():
        name = "llvm-project-23.1.7.src.tar.xz"
        return name, "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.7/" + name
    p = re.sub(r"-r\d+$", "", cpv[7:])
    pn = Path(package["cp"]).name
    pv = p.removeprefix(pn + "-")
    values = {"P": p, "PN": pn, "PV": pv}
    if pn == "charinfo_width":
        values["MY_PN"] = "charInfo_width"
    if pn == "ppx_tools" and pv == "6.6":
        values["MY_PV"] = pv  # ver_rs 2 leaves the sole separator alone
    uri, = re.findall(r'(?m)^\s*SRC_URI="([^"]*)"', recipe)
    for key, value in values.items():
        uri = uri.replace("${" + key + "}", value)
    match = re.fullmatch(r"(https?://[\w./+-]+)(?:\s+->\s+([\w.+-]+))?", uri)
    if not match:
        raise ValueError("unsupported SRC_URI")
    url, name = match.groups()
    return name or url.split("/")[-1], url.replace("http://", "https://")


def manifest(text, name):
    entry, = [line.split() for line in text.splitlines() if line.startswith(f"DIST {name} ")]
    _, _, size, blake, b, sha, s = entry
    if (blake, sha) != ("BLAKE2B", "SHA512"):
        raise ValueError("unexpected Manifest algorithms")
    return dict(size=int(size), blake2b=b, sha512=s)


def verify(path, expected, indexed_sha=None):
    if path.stat().st_size != expected["size"]:
        raise ValueError("size mismatch")
    for algorithm in ("blake2b", "sha512"):
        if digest(path, algorithm) != expected[algorithm]:
            raise ValueError(algorithm + " mismatch")
    actual = digest(path)
    if indexed_sha and actual != indexed_sha:
        raise ValueError("index mismatch")
    return actual


def candidates(name, url, expected, indexed):
    for r in indexed.get(name, []):
        if r["size"] == expected["size"]:
            yield ("https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/"
                   f"resolve/{SOURCE}/" + quote(r["file"]), r["sha256"])
    prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
    yield f"https://distfiles.gentoo.org/distfiles/{prefix}/{name}", None
    yield url, None


def resolve(root, out, package, indexed):
    cpv = package["cpv"]
    result = dict(cpv=cpv, revision=TREE, status="missing")
    directory = Path(package["cp"])
    ebuild = directory / (cpv[7:] + ".ebuild")
    recipe = (root / ebuild).read_text()
    if set(package["restrict"].split()) - {"strip", "test"} or re.search(
            r"RESTRICT.*\b(fetch|mirror|bindist)\b", recipe):
        return dict(result, status="restricted", reason="recipe or package restriction")
    try:
        name, url = distfile(package, recipe)
        expected = manifest((root / directory / "Manifest").read_text(), name)
    except ValueError as exc:
        return dict(result, status="partial", reason=str(exc))
    errors = []
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        stage = Path(tmp) / "stage"
        dist = stage / "build/distfiles" / name
        dist.parent.mkdir(parents=True)
        for link, indexed_sha in candidates(name, url, expected, indexed):
            request = subprocess.run([
                "curl", "-q", "-fsL", "--proto", "=https", "--max-time", "480",
                "--max-filesize", str(expected["size"]), "-o", str(dist),
                "-w", "%{http_code}", link], capture_output=True, text=True)
            if request.stdout in ("401", "403", "451"):
                return dict(result, status="restricted", reason=f"HTTP {request.stdout} {link}")
            if request.returncode:
                errors.append(f"{link} HTTP {request.stdout} curl {request.returncode}")
                continue
            try:
                sha = verify(dist, expected, indexed_sha)
            except ValueError as exc:
                errors.append(f"{link} {exc}")
                continue
            break
        else:
            return dict(result, reason=errors)
        files = {}
        for path in package["paths"]:
            target = stage / "tree" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / path, target)
            files[str(path)] = digest(target)
        archive = dict(cpv=cpv, file=name, url=link, sha256=sha,
                       size=expected["size"], license=package["license"])
        pq.write_table(pa.Table.from_pylist([archive], schema=SCHEMA), stage / "sources.parquet")
        config = dict(cpv=cpv, use=package["use"], ebuild="gentoo/" + str(ebuild),
                      ebuild_sha256=files[str(ebuild)], files=[name])
        record = dict(cpv=cpv, revision=TREE, files=files, archives=[archive],
                      configurations=[config], manifest=expected)
        (stage / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
        stage.rename(out / cpv)
    return dict(result, status="staged", configurations=1, archives=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    packages, indexed = inventory(args.inputs)
    args.out.mkdir(parents=True)
    (args.out / "dev-ml").mkdir()
    with ThreadPoolExecutor(8) as pool:
        results = list(pool.map(lambda p: resolve(args.inputs, args.out, p, indexed), packages))
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    print(Counter(r["status"] for r in results))
    return int(any(r["status"] != "staged" for r in results))


if __name__ == "__main__":
    raise SystemExit(main())
