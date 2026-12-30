"""Read the pinned public Expat evidence. No capture commands are executed."""

import subprocess
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

import duckdb
import zstandard

import validate
from base_evidence import require, sha, verify
from expat_installed import LIB, TOOL, WIDE
from expat_sources import CP, CPV, SIBLING, SIBLING_SUM
from review_notices import decode, unique
from shared_inputs.Flex.recover_flex import MANIFESTS, PILOT, ROOT, SOURCE, TREE, Release

# One shared library, then the target GPKG and the target's own link inputs.
# These inclusive spans start at tar headers. Check individual members too.
RANGES = {
    "data/pack-00009.tar": (
        4453376,
        4542466,
        "790d14253f57e1b3386308b9720faaf1d91ab79b0cf67d634dfcbf08c9f3e382",
    ),
    "data/pack-00067.tar": (
        128462848,
        129376761,
        "a10e14ad508cd6bc45a8107c7b9fd8ea635df3c4a4bd78f028c1a6d6c4411386",
    ),
}
# The root release lacks three spellings. Check a public example of each.
SAMPLES = {
    "gentoo-debug/recovery-20261229/w021/part-01": "76537c96a943bbe843191c6207b1623c4d7532101aa98869319591db8bbec647",
    "gentoo-debug/recovery-20261229/w022/part-02": "fa582b5332f4a34a32a32eb79bbc7de6309fd58c60c33a0a87280138d45214f4",
    SIBLING.removeprefix(ROOT).rstrip(
        "/"
    ): "af20459b7b5871a87946162a8190a2544a2b5ac2f30c434790b57ca8595696f7",
}
BASE_PACK = "data/pack-00004.tar"


def download(release, name, url, digest, span=None):
    path = release.cache / name
    if not path.exists() and not release.offline:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as scratch:
            temp = Path(scratch) / "file"
            cmd = ["curl", "-qfsSL", "--proto", "=https", "--retry", "3"]
            if span:
                start, end = span
                cmd += ["--range", f"{start}-{end}", "--max-filesize", str(end - start + 1)]
            subprocess.run([*cmd, "-o", temp, url], check=True)
            verify(temp, digest)
            temp.replace(path)
    verify(path, digest)
    return path


def public(cache, fetch):
    require(fetch or cache.is_dir(), "missing offline cache")
    release = Release(cache, offline=not fetch)
    manifest = release.file(SIBLING, "SHA256SUMS", SIBLING_SUM)
    release.hashes[SIBLING] = unique(
        s.split("  ", 1)[::-1] for s in manifest.read_text().splitlines()
    )
    pins = decode(release.file(PILOT, "provenance.json").read_bytes())
    for key in (
        "base_tar_sha256",
        "tree",
        "tree_archive_sha256",
        "release",
        "release_files",
        "sources",
    ):
        require(pins[key] == validate.PINS[key], f"pilot mismatch {key}")
    for name, digest in pins["release_files"].items():
        bucket = SOURCE if name.startswith("src/") else ROOT
        key = name.removeprefix("src/")
        expected = MANIFESTS[bucket] if key == "SHA256SUMS" else release.hashes[bucket][key]
        require(digest == expected, f"wrong pin for {name}")
    for name in ("recipes.json", "base-recipes.json"):
        require(
            all(row["cpv"] != CPV for row in decode(release.file(PILOT, name).read_bytes())),
            "unexpected pilot recipe",
        )
    for name in ("licenses", "packages"):
        require(
            not release.rows(PILOT, name, "SELECT cpv FROM read_parquet(?) WHERE cpv=?", [CPV]),
            f"unexpected pilot {name}",
        )
    require(
        not release.rows(
            PILOT,
            "objects",
            "SELECT sha256 FROM read_parquet(?) WHERE list_contains(owners, ?)",
            [CPV],
        ),
        "unexpected pilot object",
    )
    return release, pins


def pilot_cases(release, elf):
    digests = sorted(e["sha256"] for e in elf.values())
    require(
        not query(
            release.file(PILOT, "objects.parquet"),
            "SELECT sha256 FROM read_parquet(?) WHERE list_contains(?,sha256)",
            digests,
        ),
        "unexpected pilot ELF object",
    )
    cases = query(
        release.file(PILOT, "invocations.parquet"),
        "SELECT cpv,case_id,len(inputs) AS input_count,role,exit FROM read_parquet(?) ORDER BY case_id",
    )
    require(len(cases) == 2 and sum(r["input_count"] for r in cases) == 38, "unexpected pilot size")
    return cases


def query(path, query, *args):
    result = duckdb.execute(query, [str(path), *args])
    names = [c[0] for c in result.description]
    return [dict(zip(names, row, strict=True)) for row in result.fetchall()]


def target(release):
    def rows(name, columns):
        return query(
            release.file(ROOT, name + ".parquet"),
            f"SELECT {columns} FROM read_parquet(?) WHERE cpv=?",
            CPV,
        )

    [package] = rows("packages", "*")
    [license] = rows("licenses", "*")
    [runtime] = rows("runtime", "base_sha256,target_binpkgs,outputs,unpublished_outputs")
    require(
        package["cp"] == CP
        and package["tree_commit"] == TREE
        and package["build_ok"]
        and package["license"] == license["license"] == "MIT"
        and license["license_variants"] == ["MIT"]
        and set(license["uses"]) == {"input", "target", "runtime"}
        and runtime["base_sha256"] == validate.PINS["base_tar_sha256"]
        and not runtime["unpublished_outputs"],
        "wrong Expat release metadata",
    )
    package["self"] = unique(decode(package.pop("dependencies")))[CPV]
    links = rows(
        "invocations",
        "case_id,origin,role,flavor,machine,cwd,output,exit,output_kind,"
        "output_sha256,output_size,output_build_id,args,inputs",
    )
    return package, license, runtime, links


def member(row, buf, start):
    pos = row["offset"] - start
    size = row["stored_size"]
    require(pos >= 512 and pos + size <= len(buf) and row["offset"] % 512 == 0, "pack bounds")
    header = tarfile.TarInfo.frombuf(buf[pos - 512 : pos], "utf8", "strict")
    require(
        header.isfile() and header.name == row["sha256"] + ".zst" and header.size == size,
        "wrong compressed member",
    )
    data = validate.decode_member(buf[pos : pos + size], row["size"])
    require(len(data) == row["size"] and sha(data) == row["sha256"], "wrong decompressed object")
    return data


def objects(release, base, gpkg, links, elf):
    wanted = {
        i["sha256"]
        for row in links
        if row["role"] == "shipped"
        for i in row["inputs"]
        if not i["path"].startswith("/")
    }
    wanted.update((base, gpkg, elf[LIB]["sha256"]))
    absent = {elf[k]["sha256"] for k in (TOOL, WIDE)}
    rows = query(
        release.file(ROOT, "objects.parquet"),
        "SELECT * FROM read_parquet(?) WHERE list_contains(?, sha256)",
        sorted(wanted | absent),
    )
    index = unique((r["sha256"], r) for r in rows)
    require(
        index.keys() == wanted
        and index[base]["pack"] == BASE_PACK
        and index[elf[LIB]["sha256"]]["shared"]
        and not index[gpkg]["shared"],
        "unexpected objects",
    )
    ranges = {}
    for pack, (start, end, digest) in RANGES.items():
        path = download(release, digest, ROOT + pack, digest, (start, end))
        ranges[pack] = path.read_bytes()
    raw = {}
    for digest, row in index.items():
        if digest != base:
            pack = row["pack"]
            raw[digest] = member(row, ranges[pack], RANGES[pack][0])
    return index, raw


def base_tar(release, pins):
    digest = pins["base_tar_sha256"]
    checksum = release.hashes[ROOT][BASE_PACK]
    pack = download(release, checksum, ROOT + BASE_PACK, checksum)
    path = release.cache / "base.tar"
    with tarfile.open(pack, "r:") as archive:
        [entry] = archive.getmembers()
        require(entry.isfile() and entry.name == digest + ".zst", "wrong base member")
        if not path.exists() and not release.offline:
            with tempfile.TemporaryDirectory(dir=release.cache) as tmp:
                file = Path(tmp) / "base"
                with file.open("xb") as out:
                    zstandard.ZstdDecompressor().copy_stream(archive.extractfile(entry), out)
                verify(file, digest)
                file.replace(path)
    verify(path, digest)
    return path, (entry.offset_data, entry.size, path.stat().st_size)


def references(release, base, installed, index):
    digest = installed["elf"][LIB]["sha256"]
    aliases, cases = {}, []
    samples = {
        part: release.file(ROOT, part + "/invocations.parquet", pin)
        for part, pin in SAMPLES.items()
    }
    inputs = {
        "pilot": release.file(PILOT, "invocations.parquet"),
        "release": release.file(ROOT, "invocations.parquet"),
        **samples,
    }
    for label, path in inputs.items():
        rows = query(
            path,
            """
            SELECT cpv, case_id, origin, role, exit, output, input_index, i,
                   list_contains(args, i.path) AS literal, list_contains(args, '-lexpat') AS by_name
            FROM (SELECT cpv, case_id, origin, role, exit, args, output,
                         generate_subscripts(inputs, 1) - 1 AS input_index, unnest(inputs) i
                  FROM read_parquet(?))
            WHERE i.owner=? OR i.sha256=? ORDER BY case_id, input_index
        """,
            CPV,
            digest,
        )
        require(not rows if label == "pilot" else rows, f"unexpected owner coverage in {label}")
        for row in rows:
            item = row.pop("i")
            require(
                row["cpv"] != CPV
                and item["owner"] == CPV
                and item["sha256"] == digest
                and item["size"] == index[digest]["size"]
                and not item["response_file"]
                and (item["real_path"] or item["path"]) == LIB,
                "conflicting shared input",
            )
            name = item["path"]
            links = decode(item["symlinks"])
            if name not in aliases:
                probe = base.inspect(name, item=dict(item, symlinks=links, real=LIB))
                if "/15/" in name:
                    require(
                        probe["issues"]
                        == [
                            "missing or non-directory component /usr/lib/gcc/x86_64-pc-linux-gnu/15"
                        ],
                        "unexpected GCC 15 evidence",
                    )
                else:
                    require(probe["owner"] == CPV and not probe["issues"], f"bad alias {name}")
                aliases[name] = dict(
                    symlinks=links,
                    real=item["real_path"],
                    issues=probe["issues"],
                    occurrences=Counter(),
                )
            alias = aliases[name]
            require(
                (alias["real"], alias["symlinks"]) == (item["real_path"], links), "alias conflict"
            )
            alias["occurrences"][label] += 1
            cases.append(dict(row, path=name, index=label))

    full = [r for r in cases if r["index"] == "release"]
    consumers = sorted({r["cpv"] for r in full})
    require(index[digest]["packages"] == len(consumers), "shared package count")
    packages = query(
        release.file(ROOT, "packages.parquet"),
        "SELECT cpv, dependencies FROM read_parquet(?) WHERE list_contains(?,cpv)",
        consumers,
    )
    expected = {k: installed["flags"][k] for k in ("SLOT", "USE", "BUILD_TIME", "BINPKGMD5")}
    snapshots = unique(
        (p["cpv"], [v for k, v in decode(p["dependencies"]) if k == CPV]) for p in packages
    )
    require(
        sorted(snapshots) == consumers and all(v == [expected] for v in snapshots.values()),
        "release dependency differs from base",
    )
    runtime = query(
        release.file(ROOT, "runtime.parquet"),
        "SELECT cpv, outputs FROM read_parquet(?) WHERE list_contains(?,cpv)",
        consumers,
    )
    mappings = unique((p["cpv"], {}) for p in runtime)
    for package in runtime:
        for entry in package["outputs"]:
            mappings[package["cpv"]].setdefault(entry["case_id"], []).append(entry["path"])
    shipped = Counter()
    for row in full:
        outputs = mappings.get(row["cpv"])
        paths = (outputs or {}).get(row["case_id"], [])
        require(not paths or row["role"] == "shipped", "unexpected installed role")
        if row["role"] == "shipped":
            row["runtime_paths"] = sorted(paths)
            status = (
                "mapped"
                if paths
                else ("case_missing" if outputs is not None else "package_missing")
            )
            row["runtime_status"] = status
            shipped[status] += 1

    shared = dict(owner=CPV, installed_path=LIB, aliases=aliases, **index[digest])
    summary = dict(
        consumers=len(consumers),
        cases=len({r["case_id"] for r in full}),
        occurrences=len(full),
        roles=Counter(r["role"] for r in full),
        shipped_runtime=shipped,
        failures=sum(r["exit"] != 0 for r in full),
        dependency_fields=expected,
    )
    return shared, cases, summary
