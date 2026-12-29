#!/usr/bin/env python3
"""Check a complete Gentoo debug shard offline. Requires Python 3.11+,
pyarrow, zstandard and GNU readelf. Never executes shard code.
"""

import argparse
from collections import defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq
import zstandard


# Fixed release inputs from ccdc15369331c3f30017552b19ee2e2250848f6e,
# gentoo-debug/recovery-20261229-b/w001/part-01. Flags vary by shard.
PINS = {
    "bald": "f15fd196e30a6a5f5f352730675f6e95a00b7712",
    "bald_scripts": {
        "collect.py": "ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139",
        "ld-capture.py": "cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80"
    },
    "base_tar_sha256": "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843",
    "capture": "ebuild clean compile",
    "configuration": "debug",
    "linker_sha256": "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf",
    "profile": "default/linux/amd64/23.0",
    "release": "40f33a94d8b040ddd770db6f50aab95fea256127",
    "release_files": {
        "SHA256SUMS": "15fcf78035ec77548649f4b21c7240e33208027383ad06aaa8165511c6765f02",
        "data/pack-00004.tar": "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b",
        "invocations.parquet": "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5",
        "licenses.parquet": "3bdd8d43c5c84f43a58961b5012b7adf263c17d81df14fb56609ddadf6472678",
        "objects.parquet": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
        "packages.parquet": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
        "src/SHA256SUMS": "4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3",
        "src/configurations.parquet": "2f86eeb062d831007f9f3ba6cd129f72691986908936dfe891e9d452863756e1",
        "src/sources.parquet": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79"
    },
    "sources": "d816a027f196fc4fa25e17e3fa50815deac0e394",
    "tree": "57dec8dc002a965c647f8d7acd4ffb459e7a31fc",
    "tree_archive_sha256": "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0"
}
ROOT_LINKS = [
    {
        "link": "/bin",
        "target": "usr/bin"
    },
    {
        "link": "/lib",
        "target": "usr/lib"
    },
    {
        "link": "/lib64",
        "target": "usr/lib64"
    },
    {
        "link": "/sbin",
        "target": "usr/bin"
    },
    {
        "link": "/usr/sbin",
        "target": "bin"
    }
]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def string(value):
    return isinstance(value, str) and value.strip() and "\0" not in value


def integer(value, minimum=0):
    return type(value) is int and value >= minimum


def digest(value):
    require(re.fullmatch("[0-9a-f]{64}", value), f"invalid SHA-256 {value!r}")
    return value


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def parse(text):
    return json.loads(text, object_pairs_hook=unique)


def index(rows, field="cpv"):
    require(isinstance(rows, list) and rows, f"empty or invalid {field} index")
    return unique((row[field], row) for row in rows)


def table(root, name):
    return pq.ParquetFile(root / f"{name}.parquet").read().to_pylist()


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def raise_error(error):
    raise error


def inventory(root, expected):
    files = set()
    require(root.is_dir() and not root.is_symlink(), "expected shard directory")
    for directory, dirs, names in os.walk(root, onerror=raise_error):
        for name in dirs + names:
            path = Path(directory) / name
            require(not path.is_symlink(), f"symlink {path}")
            if name in names:
                require(path.is_file() and path.stat().st_size, f"empty or special file {path}")
                files.add(path.relative_to(root).as_posix())
    manifest = root / "SHA256SUMS"
    if expected is not None:
        require(file_hash(manifest) == digest(expected), "untrusted SHA256SUMS")
    sums = unique((name, digest(sha)) for sha, name in (
        line.split("  ", 1) for line in manifest.read_text().splitlines()))
    files.remove("SHA256SUMS")
    require(files == sums.keys(), f"manifest difference {files ^ sums.keys()}")
    for name, sha in sums.items():
        require(file_hash(root / name) == sha, f"checksum mismatch {name}")
    required = ("README.md", "LICENSES.md", "tools/LICENSE", "tools/replay.py",
                 "tools/fetch-case.py", "build/prepare.py", "build/run.sh", "build/filter.py",
                 "build/compile.sh", "build/configure.sh", "build/capture.sh")
    known = set(required) | {"build/packages", "packages.parquet", "invocations.parquet",
                             "sources.parquet", "objects.parquet", "licenses.parquet",
                             "exclusions.parquet", "root-symlinks.json", "provenance.json",
                             "recipes.json", "base-recipes.json", "ledger.json",
                             "producers.json", "evidence.json", "summary.json"}
    for name in files - known:
        require(re.fullmatch(r"notices/[^/]+[.]txt|data/pack-[0-9]{5}[.]tar", name),
                f"unexpected file {name}")
    for name in required:
        require(string((root / name).read_text()), f"missing content {name}")
    return files


def check_sources(root, packages, recipes, base):
    licenses = index(table(root, "licenses"))
    require(licenses.keys() == packages.keys() | base.keys(), "license coverage")
    legal = (root / "LICENSES.md").read_text()
    require(PINS["sources"] in legal and PINS["tree"] in legal, "legal source pins")
    sources = unique(((s["cpv"], s["file"]), s) for s in table(root, "sources"))
    distfiles = {}
    for cpv, recipe in (recipes | base).items():
        require(re.fullmatch(r"[\w+.-]+/[\w+.-]+-\d[\w+.-]*", cpv)
                and cpv.split("/")[0] not in (".", ".."), f"invalid CPV {cpv}")
        row = licenses[cpv]
        expression = row["license"]
        uses = ["target", "input"] if cpv in packages else ["input"]
        require(string(expression) and row["license_variants"] == [expression]
                and sorted(row["uses"]) == sorted(uses)
                and f"| {cpv} | {expression} |" in legal.splitlines(), f"license {cpv}")
        for token in expression.split():
            if token not in ("||", "(", ")") and not token.endswith("?"):
                name = token if token.endswith("++") else token.removesuffix("+")
                require(re.fullmatch(r"[\w+.-]+", name)
                        and string((root / "notices" / f"{name}.txt").read_text()),
                        f"license notice {token}")
        if cpv in packages:
            notice = root / "notices" / (cpv.replace("/", "__") + ".txt")
            require(string(notice.read_text()), f"notice {cpv}")
            pkg = packages[cpv]
            require(pkg["license"] == expression, f"license mismatch {cpv}")
            require(sources[cpv, pkg["archive"]]["sha256"] == pkg["source_sha256"],
                    f"primary source {cpv}")
        else:
            require(recipe["location"] == f"var/db/pkg/{cpv}" and recipe["flags"],
                    f"installed recipe {cpv}")
            digest(recipe["build_environment_sha256"])
            digest(recipe["ebuild_sha256"])
        require(recipe["archives"], f"no sources {cpv}")
        for archive in recipe["archives"]:
            name = archive["file"]
            source = sources.pop((cpv, name))
            require(re.fullmatch(r"[\w.+~-]+", name) and name not in (".", ".."),
                    f"unsafe distfile {name}")
            sha = digest(source["sha256"])
            require(distfiles.setdefault(name, sha) == sha, f"conflicting distfile {name}")
            prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
            mirror = f"https://distfiles.gentoo.org/distfiles/{prefix}/{name}"
            release = ("https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/"
                       f"resolve/{PINS['sources']}/distfiles/{prefix}/{name}")
            require(source["url"] in (mirror, release) and integer(source["size"], 1)
                    and source["license"] == expression and integer(archive["size"], 1)
                    and all(archive[k] == source[k] for k in ("file", "url", "size", "sha256")),
                    f"source mismatch {cpv} {name}")
    require(not sources, "unreferenced sources")


def check_package(pkg, recipe):
    cpv = pkg["cpv"]
    cp = pkg["cp"]
    require(re.fullmatch(r"[\w+.-]+/[\w+.-]+", cp)
            and re.fullmatch(re.escape(cp) + r"-\d[\w.]*(-r\d+)?", cpv), f"CP {cpv}")
    require(pkg["configuration"] == "debug" and pkg["profile"] == PINS["profile"]
            and pkg["tree_commit"] == PINS["tree"]
            and pkg["stage"] == "stage3-amd64-openrc-20261206T170153Z"
            and pkg["toolchain"] == "GCC 16.2.1_p20260926 / GNU ld 2.47"
            and pkg["build_ok"] is True and integer(pkg["bfd_exit"]) and pkg["bfd_exit"] == 0
            and math.isfinite(pkg["seconds"]) and pkg["seconds"] > 0, f"build {cpv}")
    for field in ("cflags", "cxxflags", "ldflags", "use", "license", "restrict"):
        require(recipe["effective"][field.upper()] == pkg[field], f"{cpv} {field}")
    for field in ("cflags", "cxxflags"):
        flags = pkg[field].split()
        require("-g" in flags and [f for f in flags if f.startswith("-O")] == ["-O0"]
                and "-g0" not in flags, f"debug flags {cpv}")
    require(not {"bindist", "mirror", "fetch"}.intersection(pkg["restrict"].split()),
            f"restricted package {cpv}")
    files = recipe["files"]
    for path, sha in files.items():
        require(path.startswith((cp + "/", "eclass/")) and ".." not in path.split("/"), path)
        digest(sha)
    require(files[f"{cp}/{cpv.split('/')[1]}.ebuild"] == pkg["ebuild_sha256"]
            and f"{cp}/Manifest" in files, f"recipe {cpv}")


def check_case(case, evidence, objects, owners, users):
    cid = case["case_id"]
    cpv = case["cpv"]
    require(case["origin"] == "debug-build" and case["attempt"] == case["flavor"] == "bfd"
            and case["machine"] == "x86-64" and case["needs_base"] is False
            and case["role"] in ("shipped", "build-internal", "test", "build-tool")
            and case["output_kind"] in ("dyn", "exec", "rel")
            and string(case["argv0"]) and case["cwd"].startswith("/")
            and string(case["output"]) and isinstance(case["args"], list)
            and case["args"] and all(map(string, case["args"])), f"invocation {cid}")
    env = parse(case["env"])
    require(isinstance(env, dict) and all(string(k) and isinstance(v, str)
                                         for k, v in env.items()), f"environment {cid}")
    sha = digest(case["output_sha256"])
    require(case["replay_status"] == "identical" and integer(case["exit"])
            and integer(evidence["exit"]) and evidence["exit"] == case["exit"] == 0
            and evidence["identical"] is True and evidence["error"] == ""
            and evidence["reference"] == evidence["actual"] == sha
            and integer(case["output_size"], 1) and integer(evidence["size"], 1)
            and evidence["size"] == case["output_size"], f"replay {cid}")
    count = 0
    args = set(case["args"])
    responses = {arg[1:] for arg in args if arg.startswith("@")}
    require(responses <= {i["path"] for i in case["inputs"] if i["response_file"]},
            f"missing response file {cid}")
    output = case["output"]
    require(responses or output in args or "-o" + output in args or "--output=" + output in args
            or output == "a.out", f"output argument {cid}")
    paths = set()
    for item in case["inputs"]:
        path = item["path"]
        require(string(path) and path not in paths and isinstance(item["real_path"], str)
                and type(item["response_file"]) is bool, f"input {cid} {path}")
        paths.add(path)
        links = parse(item["symlinks"])
        require(isinstance(links, list) and all(string(link["link"]) and string(link["target"])
                                               for link in links), f"symlinks {path}")
        sha = digest(item["sha256"])
        obj = objects[sha]
        owner = item["owner"]
        owners[sha].add(owner)
        users[sha].add(cpv)
        direct = owner == cpv and path.endswith((".lo", ".o", ".os", ".obj"))
        require(integer(item["size"], 1) and item["size"] == obj["size"]
                and item["direct_object"] is direct and obj["direct_object"] is direct
                and item["dwarf"] is direct and obj["dwarf"] is direct
                and integer(item["debug_info_bytes"]) and item["debug_info_bytes"] == obj["debug_info_bytes"]
                and (item["debug_info_bytes"] > 0) == direct, f"object metadata {cid} {path}")
        if direct:
            require(not item["response_file"] and (responses or path in args),
                    f"direct object argument {cid} {path}")
        count += direct
    require(integer(case["direct_objects"], 1) and integer(case["with_debug_info"], 1)
            and count == case["direct_objects"] == case["with_debug_info"], f"DWARF count {cid}")


def check_records(root, packages, base, objects, ledger, evidence):
    cases = index(table(root, "invocations"), "case_id")
    excluded = unique((r["case_id"], r) for r in table(root, "exclusions"))
    require(cases.keys() == evidence.keys() and not cases.keys() & excluded.keys(), "case coverage")
    owners = defaultdict(set)
    users = defaultdict(set)
    package_owners = defaultdict(set)
    included = defaultdict(list)
    omitted = defaultdict(list)
    for cid, row in (cases | excluded).items():
        cpv = row["cpv"]
        require(re.fullmatch("[a-f0-9]{24}", cid) and row["cp"] == packages[cpv]["cp"]
                and row["configuration"] == "debug", f"case identity {cid}")
        if cid in excluded:
            require(string(row["reason"]) and string(row["role"]) and integer(row["exit"])
                    and row["expected_failure"] is (row["exit"] != 0), f"exclusion {cid}")
            omitted[cpv].append(row)
        else:
            check_case(row, evidence[cid], objects, owners, users)
            included[cpv].append(cid)
            package_owners[cpv].update(i["owner"] for i in row["inputs"])
    require(objects.keys() == users.keys(), "unreferenced objects")
    require(set().union(*owners.values()) == packages.keys() | base.keys(), "owner coverage")
    for cpv, pkg in packages.items():
        require(integer(pkg["cases"], 1) and pkg["cases"] == len(included[cpv])
                and integer(pkg["excluded"]) and pkg["excluded"] == len(omitted[cpv])
                and sorted(pkg["owners"]) == sorted(package_owners[cpv])
                and sorted(ledger[cpv]["included"]) == sorted(included[cpv])
                and [{k: v for k, v in row.items() if k not in ("output", "record")}
                     for row in ledger[cpv]["excluded"]] == omitted[cpv], f"package ledger {cpv}")
    for sha, obj in objects.items():
        require(sorted(obj["owners"]) == sorted(owners[sha]) and integer(obj["packages"], 1)
                and obj["packages"] == len(users[sha]) and obj["shared"] is (len(users[sha]) > 1)
                and type(obj["release_match"]) is bool and integer(obj["size"], 1)
                and integer(obj["debug_info_bytes"]), f"object ownership {sha}")
    return len(cases)


def dwarf(data):
    # Do not follow separate debug-file references or contact debuginfod.
    with tempfile.NamedTemporaryFile() as f:
        f.write(data)
        f.flush()
        result = subprocess.run(
            ["readelf", "-WS", "-wN", "-wi", "--dwarf-depth=1", f.name],
            capture_output=True, timeout=60, check=True,
            env=dict(os.environ, LC_ALL="C", DEBUGINFOD_URLS=""))
    output = result.stdout.decode(errors="replace")
    sizes = re.findall(r"\.debug_info\s+PROGBITS\s+\w+\s+\w+\s+([a-fA-F0-9]+)", output)
    producers = [line.split("DW_AT_producer", 1)[1].split(": ")[-1].strip()
                 for line in output.splitlines() if "DW_AT_producer" in line]
    require(data[:6] == b"\x7fELF\x02\x01" and data[16:20] == b"\x01\x00\x3e\x00"
            and not result.stderr and sizes and producers and all(map(string, producers)),
            f"invalid x86-64 DWARF {result.stderr[:200]!r}")
    for producer in producers:
        options = producer.split()
        optimization = [flag for flag in options if flag.startswith("-O")]
        require(optimization and optimization[-1] == "-O0" and "-g" in options,
                f"non-debug producer {producer}")
    return sum(int(size, 16) for size in sizes), producers


def decode_member(compressed, size):
    # ld-capture compresses chunks independently. Require complete frames,
    # including the last one, even if the expected bytes were already read.
    decoder = zstandard.ZstdDecompressor()
    frame = decoder.decompressobj()
    data = bytearray()
    for offset in range(0, len(compressed), 4096):
        pending = compressed[offset:offset + 4096]
        while pending:
            if frame.eof:
                require(len(data) < size, "extra frame")
                frame = decoder.decompressobj()
            data.extend(frame.decompress(pending))
            require(len(data) <= size, "frame size")
            pending = frame.unused_data
    require(frame.eof, "truncated frame")
    return bytes(data)


def check_packs(root, files, objects, producers):
    packs = defaultdict(list)
    require(producers.keys() == {k for k, v in objects.items() if v["direct_object"]},
            "producer coverage")
    for sha, obj in objects.items():
        require(re.fullmatch(r"data/pack-\d{5}\.tar", obj["pack"])
                and obj["member"] == sha + ".zst" and integer(obj["offset"], 512)
                and integer(obj["stored_size"], 1), f"pack index {sha}")
        packs[obj["pack"]].append(obj)
    require(packs.keys() == {f for f in files if f.startswith("data/")}, "pack coverage")
    for pack, rows in packs.items():
        # Read physical headers, rejecting aliases, gaps, extra members and hidden trailers.
        with (root / pack).open("rb") as stream:
            for row in sorted(rows, key=lambda r: r["offset"]):
                sha = row["sha256"]
                header = tarfile.TarInfo.frombuf(stream.read(512), "utf8", "strict")
                require(header.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                        and header.name == row["member"] and header.size == row["stored_size"]
                        and stream.tell() == row["offset"], f"tar range {sha}")
                compressed = stream.read(header.size)
                padding = -header.size % 512
                require(len(compressed) == header.size and stream.read(padding) == bytes(padding),
                        f"truncated member or bad padding {sha}")
                data = decode_member(compressed, row["size"])
                require(len(data) == row["size"] and hashlib.sha256(data).hexdigest() == sha,
                        f"object digest {sha}")
                if row["direct_object"]:
                    require(dwarf(data) == (row["debug_info_bytes"], producers[sha]),
                            f"DWARF mismatch {sha}")
            tail = stream.read()
            require(len(tail) >= 1024 and len(tail) % 512 == 0 and not any(tail),
                    f"invalid tar trailer {pack}")


def release_rows(path, name, columns):
    require(file_hash(path) == PINS["release_files"][name], f"untrusted release {name}")
    for batch in pq.ParquetFile(path).iter_batches(columns=columns):
        yield from batch.to_pylist()


def check_release(root, objects, release_sources, release_objects):
    if release_sources is not None:
        fields = ("cpv", "file", "size", "sha256", "license")
        records = {tuple(row[k] for k in fields) for row in
                   release_rows(release_sources, "src/sources.parquet", list(fields))}
        for row in table(root, "sources"):
            if row["url"].startswith("https://huggingface.co/"):
                row["file"] = "distfiles/" + row["url"].split("/distfiles/")[1]
                require(tuple(row[k] for k in fields) in records,
                        f"release source mismatch {row['file']}")
    if release_objects is not None:
        matches = set()
        for row in release_rows(release_objects, "objects.parquet", ["sha256", "size"]):
            sha = row["sha256"]
            if sha in objects:
                require(objects[sha]["size"] == row["size"], f"release size {sha}")
                matches.add(sha)
        for sha, obj in objects.items():
            require(obj["release_match"] is (sha in matches), f"release match {sha}")


def validate(root, expected=None, release_sources=None, release_objects=None):
    files = inventory(root, expected)

    def load(name):
        return parse((root / f"{name}.json").read_text())

    pins = load("provenance")
    require("-O0 -g" in pins.pop("flags") and pins == PINS, "release provenance")
    require(load("root-symlinks") == ROOT_LINKS, "runtime symlinks")
    packages = index(table(root, "packages"))
    recipes = index(load("recipes"))
    installed = load("base-recipes")
    base = index(installed) if installed != [] else {}
    ledger = load("ledger")
    require(packages.keys() == recipes.keys() == ledger.keys()
            and not packages.keys() & base.keys()
            and sorted(packages) == sorted((root / "build/packages").read_text().splitlines()),
            "package coverage")
    for cpv, pkg in packages.items():
        check_package(pkg, recipes[cpv])
    check_sources(root, packages, recipes, base)
    objects = index(table(root, "objects"), "sha256")
    count = check_records(root, packages, base, objects, ledger, load("evidence"))
    if "summary.json" in files:
        summary = load("summary")
        counts = dict(packages=len(packages), cases=count,
                      excluded=sum(pkg["excluded"] for pkg in packages.values()))
        require(summary == dict(counts, publishable=True)
                and summary["publishable"] is True and all(integer(summary[k]) for k in counts),
                "invalid or diagnostic summary")
    check_release(root, objects, release_sources, release_objects)
    producers = load("producers")
    check_packs(root, files, objects, producers)
    return dict(packages=len(packages), cases=count, objects=len(objects), direct=len(producers))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", type=Path)
    parser.add_argument("--manifest-sha256", help="trusted SHA-256 of SHA256SUMS")
    parser.add_argument("--release-sources", type=Path,
                        help="cross-check hosted source rows against pinned sources.parquet")
    parser.add_argument("--release-objects", type=Path,
                        help="cross-check release_match against pinned objects.parquet")
    args = parser.parse_args()
    try:
        summary = validate(args.shard, args.manifest_sha256, args.release_sources, args.release_objects)
        print(json.dumps(summary))
    except Exception as exc:
        print(f"invalid shard: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
