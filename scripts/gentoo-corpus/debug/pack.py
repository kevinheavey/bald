#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "pyelftools>=0.32", "zstandard>=0.22"]
# ///
"""Pack approved local Gentoo debug links. See pack-contract.md."""

import argparse
import hashlib
import importlib.util
import io
import json
import re
import tarfile
import tempfile
from collections import defaultdict
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq
import zstandard as zstd
from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile


def protocol():
    spec = importlib.util.spec_from_file_location(
        "dataset", Path(__file__).resolve().parents[1] / "build-dataset.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


dataset = protocol()
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
SOURCE_INDEX = "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79"
SOURCE_URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{SOURCES}/"
LINKER = "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf"
BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
HEX = re.compile("[0-9a-f]{64}")
PACK_SIZE = 512 << 20


def schema(fields):
    types = {
        "s": pa.string(),
        "n": pa.int64(),
        "b": pa.bool_(),
        "f": pa.float64(),
        "l": pa.list_(pa.string()),
    }
    if "inputs:i" in fields:
        types["i"] = pa.list_(pa.struct(INPUT))
    return pa.schema(
        [
            (name, types[kind])
            for name, kind in (field.split(":") for field in fields.split())
        ]
    )


INPUT = schema("""path:s sha256:s size:n real_path:s symlinks:s owner:s response_file:b
                  direct_object:b dwarf:b debug_info_bytes:n""")
TABLES = {
    "invocations": schema("""case_id:s cp:s cpv:s configuration:s attempt:s origin:s flavor:s machine:s
        argv0:s args:l cwd:s output:s role:s exit:n output_kind:s output_sha256:s output_size:n
        output_build_id:s stderr:s reference_seconds:f inputs:i ebuild_phase:s env:s needs_base:b
        direct_objects:n with_debug_info:n replay_status:s"""),
    "objects": schema("""sha256:s size:n owners:l direct_object:b dwarf:b debug_info_bytes:n
        pack:s member:s offset:n stored_size:n packages:n shared:b release_match:b"""),
    "packages": schema("""cp:s cpv:s configuration:s profile:s toolchain:s stage:s tree_commit:s
        use:s cflags:s cxxflags:s ldflags:s license:s restrict:s build_ok:b bfd_exit:n seconds:f
        cases:n excluded:n archive:s source_sha256:s ebuild_sha256:s owners:l"""),
    "licenses": schema("cpv:s uses:l license:s license_variants:l"),
    "sources": schema("cpv:s file:s url:s sha256:s size:n license:s"),
    "exclusions": schema(
        "cp:s cpv:s case_id:s configuration:s role:s exit:n expected_failure:b reason:s"
    ),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


class Skip(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Skip(reason)


def clean(data):
    require(not any(v in data for v in dataset.HOST.NEEDLES.values()), "host detail")


def metadata(args, out, review):
    needles = json.loads(args.needles.read_bytes())
    require(
        {"hostname", "kernel-release", "kernel-version", "corpus"} <= needles.keys()
        and all(isinstance(v, str) and v.strip() for v in needles.values()),
        "missing host needles",
    )
    dataset.HOST.NEEDLES = {k: v.encode() for k, v in needles.items()}
    required = {
        "recipes.json",
        "base-recipes.json",
        "root-symlinks.json",
        "provenance.json",
        "LICENSES.md",
        "tools/LICENSE",
        "tools/fetch-case.py",
        "tools/replay.py",
        "build/compile.sh",
        "build/run.sh",
        "build/packages",
        "build/configure.sh",
        "build/filter.py",
        "build/prepare.py",
        "build/capture.sh",
    }
    require(required <= review["files"].keys(), "missing recovery metadata")
    for name, digest in review["files"].items():
        require(
            name in required or re.fullmatch(r"(build|notices)/[\w+][\w.+-]*", name),
            "unexpected attachment",
        )
        data = (args.metadata / name).read_bytes()
        require(data.strip() and sha(data) == digest, "attachment checksum")
        clean(data)
        path = out / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
    provenance = json.loads((out / "provenance.json").read_bytes())
    require(
        provenance["configuration"] == "debug"
        and provenance["sources"] == SOURCES
        and provenance["linker_sha256"] == LINKER
        and provenance["tree"] == TREE
        and provenance["base_tar_sha256"] == BASE,
        "wrong debug base",
    )
    require(
        json.loads((out / "root-symlinks.json").read_bytes())
        == [
            {"link": "/" + k, "target": v}
            for k, v in (
                ("bin", "usr/bin"),
                ("lib", "usr/lib"),
                ("lib64", "usr/lib64"),
                ("sbin", "usr/bin"),
                ("usr/sbin", "bin"),
            )
        ],
        "wrong root symlinks",
    )
    return provenance


def source_index(path):
    if not path:
        return set()
    data = path.read_bytes()
    require(sha(data) == SOURCE_INDEX, "wrong source index")
    return {
        (r["cpv"], r["file"], r["sha256"], r["size"])
        for r in pq.read_table(io.BytesIO(data)).to_pylist()
    }


def check_recipe(recipe, review, index, distfiles, target):
    cpv = recipe["cpv"]
    approval = review["owners"][cpv]
    flags = recipe["effective" if target else "flags"]
    license = flags["LICENSE"].strip()
    require(
        license
        and approval["license"] == license
        and approval["redistributable"] is True,
        "license clearance",
    )
    require(
        approval["notices"]
        and all(
            n.startswith("notices/") and n in review["files"]
            for n in approval["notices"]
        ),
        "missing notices",
    )
    require(
        not dataset.restrict_tokens(flags.get("RESTRICT", ""))
        & (dataset.WITHHOLD_RESTRICT | {"fetch"}),
        "restricted",
    )
    if target:
        for key in ("CFLAGS", "CXXFLAGS"):
            tokens = flags[key].split()
            require(
                [t for t in tokens if t.startswith("-O")][-1:] == ["-O0"]
                and [t for t in tokens if re.fullmatch("-g[0-3]?", t)][-1:]
                in (["-g"], ["-g2"], ["-g3"]),
                "debug flags",
            )
        require(
            all(HEX.fullmatch(h) for h in recipe["files"].values()), "recipe hashes"
        )
    else:
        require(
            HEX.fullmatch(recipe["ebuild_sha256"])
            and HEX.fullmatch(recipe["build_environment_sha256"])
            and recipe["location"] == "var/db/pkg/" + cpv,
            "base recipe",
        )
    require(recipe["archives"], "missing sources")
    rows = []
    for a in recipe["archives"]:
        name, url, digest, size = (a[k] for k in ("file", "url", "sha256", "size"))
        require(
            re.fullmatch(r"[\w+][\w.+~-]*", name)
            and HEX.fullmatch(digest)
            and size > 0,
            "source metadata",
        )
        if url.startswith(SOURCE_URL):
            key = url.removeprefix(SOURCE_URL)
            require(
                Path(key).name == name and (cpv, key, digest, size) in index,
                "unverified release source",
            )
        else:
            require(
                re.fullmatch(
                    r"https://distfiles\.gentoo\.org/distfiles/(?:[0-9a-f]{2}/)?"
                    + re.escape(name),
                    url,
                ),
                "unapproved source URL",
            )
            path = distfiles / name
            require(
                path.is_file()
                and path.stat().st_size == size
                and file_hash(path) == digest,
                "unverified distfile",
            )
        rows.append(dict(cpv=cpv, license=license, **a))
    return rows


def inspect_object(store, digest, size):
    require(HEX.fullmatch(digest) and size >= 0, "input metadata")
    path = store / digest[:2] / (digest + ".zst")
    require(path.is_file(), "missing object")
    blob = path.read_bytes()
    # ld-capture may concatenate independently compressed one-MiB chunks.
    decoder = zstd.ZstdDecompressor()
    raw = bytearray()
    frame = decoder.decompressobj()
    for offset in range(0, len(blob), 1 << 17):
        pending = blob[offset : offset + (1 << 17)]
        while pending:
            if frame.eof:
                frame = decoder.decompressobj()
            raw.extend(frame.decompress(pending))
            require(len(raw) <= size, "object frame")
            pending = frame.unused_data
    require(frame.eof, "truncated object")
    raw = bytes(raw)
    require(len(raw) == size and sha(raw) == digest, "object checksum")
    clean(raw)
    require(not dataset.HOST.scan_bytes(raw, digest), "host detail")
    producers = []
    count = 0
    reloc = False
    if raw.startswith(b"\x7fELF"):
        elf = ELFFile(io.BytesIO(raw))
        require(elf["e_machine"] == "EM_X86_64", "unsupported machine")
        reloc = elf["e_type"] == "ET_REL"
        if reloc and (section := elf.get_section_by_name(".debug_info")):
            count = section["sh_size"]
            for cu in elf.get_dwarf_info(follow_links=False).iter_CUs():
                attr = cu.get_top_DIE().attributes.get("DW_AT_producer")
                producers.append(attr.value.decode() if attr else "")
    return {
        "size": size,
        "reloc": reloc,
        "producers": producers,
        "count": count,
        "path": path,
        "compressed": sha(blob),
    }


def invocation(rec, cpv, approved, replay, store, cache, cleared):
    require(
        rec["flavor"] == "bfd"
        and rec["depfile"] is True
        and rec["exit"] == 0
        and rec["output_kind"] in ("dyn", "exec")
        and rec["output"] != "/dev/null"
        and rec["output_size"] > 0
        and HEX.fullmatch(rec["output_sha256"]),
        "incomplete GNU link",
    )
    require(
        replay
        and replay.get("case_id", approved["case_id"]) == approved["case_id"]
        and replay["linker"] == "ref-bfd"
        and replay["linker_sha256"] == LINKER
        and replay["base_tar_sha256"] == BASE
        and replay["verified"] is True
        and replay["reference_exit"] == replay["exit"] == 0
        and replay["status"] == "identical"
        and replay["output_sha256"] == rec["output_sha256"]
        and not replay.get("error")
        and not replay.get("problems")
        and replay.get("gcc_lto") != "ran",
        "missing or mismatched GNU replay",
    )
    inputs = []
    for group in ("inputs", "response_files"):
        for i in rec.get(group, []):
            require(not i.get("error") and "sha256" in i, "incomplete input")
            digest = i["sha256"]
            owner = approved["input_owners"].get(i["path"])
            require(owner in cleared, "unverified input owner")
            if digest not in cache:
                cache[digest] = inspect_object(store, digest, i["size"])
            obj = cache[digest]
            require(obj["size"] == i["size"], "object size mismatch")
            direct = owner == cpv and obj["reloc"] and group == "inputs"
            if direct:
                require(
                    obj["count"]
                    and obj["producers"]
                    and all(
                        re.findall(r"(?<!\S)-O\S*", p)[-1:] == ["-O0"]
                        for p in obj["producers"]
                    ),
                    "missing O0 DWARF",
                )
            inputs.append(
                {
                    "path": i["path"],
                    "sha256": digest,
                    "size": i["size"],
                    "real_path": i.get("real", ""),
                    "symlinks": json.dumps(i.get("symlinks", [])),
                    "owner": owner,
                    "response_file": group == "response_files",
                    "direct_object": direct,
                    "dwarf": direct,
                    "debug_info_bytes": obj["count"] if direct else 0,
                }
            )
    count = sum(i["direct_object"] for i in inputs)
    require(count, "no direct debug object")
    return {
        "attempt": "bfd",
        "origin": "debug-build",
        "machine": "x86-64",
        "flavor": "bfd",
        "argv0": rec["argv0"],
        "args": rec["args"],
        "cwd": rec["cwd"],
        "output": rec["output"],
        "output_kind": rec["output_kind"],
        "output_sha256": rec["output_sha256"],
        "output_size": rec["output_size"],
        "output_build_id": rec.get("output_build_id", ""),
        "stderr": rec.get("stderr", ""),
        "reference_seconds": rec.get("seconds"),
        "inputs": inputs,
        "ebuild_phase": rec.get("env", {}).get("EBUILD_PHASE", ""),
        "env": json.dumps(dataset.replay_env(rec), sort_keys=True),
        "needs_base": False,
        "direct_objects": count,
        "with_debug_info": count,
        "replay_status": "identical",
    }


def packs(out, cases, cache, matches):
    by_digest = defaultdict(list)
    for case in cases:
        for i in case["inputs"]:
            by_digest[i["sha256"]].append((case["cpv"], i))
    (out / "data").mkdir()
    rows, producers = [], {}
    archive = None
    number = 0
    try:
        for digest, users in sorted(by_digest.items()):
            obj = cache[digest]
            blob = obj["path"].read_bytes()
            require(sha(blob) == obj["compressed"], "store changed")
            if archive is None or archive.offset + len(blob) + 512 > PACK_SIZE:
                if archive:
                    archive.close()
                name = f"data/pack-{number:05d}.tar"
                number += 1
                archive = tarfile.open(out / name, "w", format=tarfile.USTAR_FORMAT)  # noqa: SIM115 - rotated here and closed in finally
            member = tarfile.TarInfo(digest + ".zst")
            member.size = len(blob)
            offset = archive.offset + 512
            archive.addfile(member, io.BytesIO(blob))
            n = len({cpv for cpv, _ in users})
            direct = any(i["direct_object"] for _, i in users)
            if direct:
                producers[digest] = obj["producers"]
            rows.append(
                {
                    "sha256": digest,
                    "size": obj["size"],
                    "owners": sorted({i["owner"] for _, i in users}),
                    "direct_object": direct,
                    "dwarf": direct,
                    "debug_info_bytes": obj["count"] if direct else 0,
                    "pack": name,
                    "member": member.name,
                    "offset": offset,
                    "stored_size": member.size,
                    "packages": n,
                    "shared": n > 1,
                    "release_match": digest in matches,
                }
            )
    finally:
        if archive:
            archive.close()
    return rows, producers


def unique(rows, key):
    result = {}
    for r in rows:
        require(r[key] not in result, "duplicate " + key)
        result[r[key]] = r
    return result


def build(args, out):
    review = json.loads(args.approval.read_bytes())
    provenance = metadata(args, out, review)
    replays = unique(json.loads(args.replays.read_bytes()), "capture_sha256")
    index = source_index(args.source_index)
    targets = unique(json.loads((out / "recipes.json").read_bytes()), "cpv")
    base = unique(json.loads((out / "base-recipes.json").read_bytes()), "cpv")
    require(
        targets
        and not targets.keys() & base.keys()
        and targets.keys() == review["packages"].keys(),
        "approval subset mismatch",
    )
    require(
        sorted((out / "build/packages").read_text().split()) == sorted(targets),
        "build subset mismatch",
    )
    tables = {name: [] for name in TABLES}
    cleared = set()
    for cpv, recipe in (targets | base).items():
        tables["sources"].extend(
            check_recipe(recipe, review, index, args.distfiles, cpv in targets)
        )
        cleared.add(cpv)
    cache, evidence, ledger = {}, {}, {}
    used = set()
    approved_count = 0
    for cpv, recipe in sorted(targets.items()):
        package = review["packages"][cpv]
        cp = package["cp"]
        approved_count += len(package["approved"])
        require(
            re.fullmatch(r"[\w+-]+/[\w+.-]+", cp)
            and re.fullmatch(re.escape(cp) + r"-[0-9][\w.~-]*", cpv),
            "invalid package",
        )
        ebuild = recipe["files"][cp + "/" + cpv.split("/")[1] + ".ebuild"]
        root = args.captures / cpv.replace("/", "__")
        status = int((root / "status").read_text())
        seconds = int((root / "build.ns").read_text()) / 1e9
        effective = json.loads((root / "effective.json").read_bytes())
        require(
            all(effective[k] == v for k, v in recipe["effective"].items()),
            "capture flags mismatch",
        )
        records = sorted((root / "records/links-bfd").glob("*.json"))
        require(package["approved"], "empty approval subset")
        included, excluded, owners = [], [], set()
        ledger[cpv] = {"included": included, "excluded": excluded}
        pending = set(package["approved"])
        for path in records:
            data = path.read_bytes()
            digest = sha(data)
            pending.discard(digest)
            role = "unknown"
            common = {
                "cp": cp,
                "cpv": cpv,
                "case_id": digest[:24],
                "configuration": "debug",
                "exit": None,
            }
            try:
                rec = json.loads(data)
                cid = dataset.case_id(rec)
                common.update(case_id=cid, exit=rec["exit"])
                role = dataset.link_role(rec, set())
                require(role != "configure-probe", "configure probe")
                require(status == 0, "failed build")
                approved = package["approved"].get(digest)
                require(
                    approved and approved["case_id"] == cid, "outside approved subset"
                )
                require(cid not in evidence, "duplicate case")
                require(
                    approved["role"] in ("shipped", "build-internal", "test"),
                    "unsupported role",
                )
                role = approved["role"]
                clean(json.dumps(rec, ensure_ascii=False).encode())
                row = invocation(
                    rec,
                    cpv,
                    approved,
                    replays.get(digest),
                    args.store or root / "store",
                    cache,
                    cleared,
                )
                require(
                    all(i["owner"] in base or i["owner"] == cpv for i in row["inputs"]),
                    "cross-target owner",
                )
            except (
                ValueError,
                KeyError,
                TypeError,
                AttributeError,
                ELFError,
                zstd.ZstdError,
            ) as error:
                reason = (
                    str(error)
                    if isinstance(error, Skip)
                    else "invalid capture or evidence"
                )
                item = dict(
                    **common,
                    role=role,
                    expected_failure=common["exit"] != 0 and role == "configure-probe",
                    reason=reason,
                )
                tables["exclusions"].append(item)
                excluded.append(item)
                continue
            included.append(cid)
            owners.update(i["owner"] for i in row["inputs"])
            evidence[cid] = {
                "actual": replays[digest]["output_sha256"],
                "reference": rec["output_sha256"],
                "error": "",
                "exit": 0,
                "identical": True,
                "size": rec["output_size"],
            }
            tables["invocations"].append(dict(**common, role=role, **row))
        for missing in sorted(pending):
            require(HEX.fullmatch(missing), "invalid approval digest")
            item = {
                "cp": cp,
                "cpv": cpv,
                "case_id": missing[:24],
                "configuration": "debug",
                "exit": None,
                "role": "unknown",
                "expected_failure": False,
                "reason": "approved capture missing",
            }
            tables["exclusions"].append(item)
            excluded.append(item)
        if included:
            used.update(owners)
            flags = recipe["effective"]
            first = recipe["archives"][0]
            tables["packages"].append(
                dict(
                    cp=cp,
                    cpv=cpv,
                    configuration="debug",
                    profile=provenance["profile"],
                    stage=review["stage"],
                    toolchain=review["toolchain"],
                    tree_commit=TREE,
                    **{
                        k.lower(): flags[k]
                        for k in (
                            "USE",
                            "CFLAGS",
                            "CXXFLAGS",
                            "LDFLAGS",
                            "LICENSE",
                            "RESTRICT",
                        )
                    },
                    build_ok=True,
                    bfd_exit=0,
                    seconds=seconds,
                    cases=len(included),
                    excluded=len(excluded),
                    archive=first["file"],
                    source_sha256=first["sha256"],
                    ebuild_sha256=ebuild,
                    owners=sorted(owners),
                )
            )
    for cpv in sorted(cleared):
        license = review["owners"][cpv]["license"]
        uses = (["target"] if cpv in targets else []) + (
            ["input"] if cpv in used else []
        )
        tables["licenses"].append(
            {
                "cpv": cpv,
                "license": license,
                "uses": uses,
                "license_variants": [license],
            }
        )
    tables["objects"], producers = packs(
        out, tables["invocations"], cache, set(review["release_matches"])
    )
    summary = {
        "publishable": bool(evidence)
        and len(evidence) == approved_count
        and len(tables["packages"]) == len(targets),
        "cases": len(evidence),
        "excluded": len(tables["exclusions"]),
        "packages": len(tables["packages"]),
    }
    for name, rows in tables.items():
        clean(json.dumps(rows, ensure_ascii=False).encode())
        pq.write_table(
            pa.Table.from_pylist(rows, schema=TABLES[name]),
            out / (name + ".parquet"),
            compression="zstd",
        )
    for name, value in (
        ("evidence", evidence),
        ("ledger", ledger),
        ("producers", producers),
        ("summary", summary),
    ):
        data = (
            json.dumps(value, sort_keys=True, indent=1, ensure_ascii=False) + "\n"
        ).encode()
        clean(data)
        (out / (name + ".json")).write_bytes(data)
    card = f"""# Gentoo debug linker inputs

{len(evidence)} byte-identical GNU ld replays, {len(producers)} distinct direct objects with DWARF,
{summary["excluded"]} exclusions. See summary.json for eligibility and ledger.json for exclusions.
No application tests. See LICENSES.md for terms, recipes.json and base-recipes.json for sources,
build/ for capture scripts and provenance.json for the pinned runtime and tree.

Verify with `sha256sum -c SHA256SUMS`. With Python, pyarrow and zstandard, fetch a case locally
using `python tools/fetch-case.py --base . --out demo {next(iter(evidence), "CASE_ID")}`.
With the verified Gentoo base extracted, run
`unshare -Ur python tools/replay.py --base "$PWD/base" --store "$PWD/demo/store" --scratch "$PWD/demo/tmp" --linker ref-bfd --compare-bytes --jobs 1 demo/cases`.
"""
    clean(card.encode())
    (out / "README.md").write_text(card)
    sums = "".join(
        f"{file_hash(p)}  {p.relative_to(out)}\n"
        for p in sorted(out.rglob("*"))
        if p.is_file()
    )
    clean(sums.encode())
    (out / "SHA256SUMS").write_text(sums)
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (
        "captures",
        "approval",
        "metadata",
        "replays",
        "needles",
        "distfiles",
        "out",
    ):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--store", type=Path)
    parser.add_argument("--source-index", type=Path)
    args = parser.parse_args(argv)
    if args.out.exists() or args.out.is_symlink():
        parser.error("output already exists")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        stage = Path(tmp) / "shard"
        stage.mkdir()
        try:
            summary = build(args, stage)
        except (KeyError, ValueError, TypeError, OSError) as error:
            parser.error(
                str(error)
                if isinstance(error, Skip)
                else f"invalid or missing input: {error}"
            )
        stage.rename(args.out)
    print(json.dumps(summary))
    return 0 if summary["publishable"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
