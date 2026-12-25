#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard"]
# ///
"""Assemble the publishable Gentoo linker corpus from build results.

Reads RESULTS/pkgs/*/ (link records, installed.json, done.json and
replay-ref.json from replay.py), selects cases that are complete, replayed by
the reference linker and cleared for redistribution, and writes:

    OUT/packages.parquet     one row per attempted package
    OUT/invocations.parquet  one row per published link
    OUT/objects.parquet      digest -> pack, byte offset, sizes
    OUT/exclusions.parquet   cases and packages left out, with reasons
    OUT/runtime.parquet      per smoke-checked package: what its runtime root
                             holds (base, dependency and target binpkgs as
                             objects), where its shipped outputs go, and the
                             reference linker's probe results
    OUT/data/pack-NNNNN.tar  plain tar packs of individually zstd-compressed
                             objects (member name = <sha256>.zst)
    OUT/SHA256SUMS

Objects are packed once. Objects used by many packages go to shared packs
first, then each package's own objects follow in package order, so a case
needs its package's packs plus the shared ones, and any single object can be
fetched with an HTTP range request using objects.parquet.

Runtime roots (smoke-check.py): for each package smoke-checked without
error, the base root (one tar object), the dependency binpkgs its runtime
closure needs and the target's own binpkg are stored as ordinary objects, so
tools/runtime-root.py can rebuild the root anywhere and rerun the probes.
A package is left out of runtime.parquet (with a reason in exclusions) when a
shipped link was not published, a dependency binpkg is missing or a runtime
package restricts redistribution.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import subprocess
import tarfile
import importlib.util
from collections import Counter, defaultdict
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

TEMP_NAME = re.compile(r"(?<=/)cc[A-Za-z0-9]{6}(?=\.)")
PROBE_DIRS = ("/CMakeFiles/CMakeScratch/", "/CMakeFiles/CMakeTmp/", "/meson-private/",
              "/conftest.dir/", "/.conf_check_", "/config-tests/")
PROBE_NAMES = re.compile(r"^(conftest|conftest\d*|cmTC_[0-9a-f]+|sanitycheck[a-z]*|"
                         r"a\.out|_configtest|testfile|try_.*|mesontest.*)(\.exe|\.so)?$")
# Licenses that forbid binary redistribution are already outside @FREE; these
# RESTRICT tokens withhold binaries even for free licenses.
WITHHOLD_RESTRICT = {"bindist", "mirror"}


def canonical(text: str) -> str:
    """Remove compiler temp-file names so case IDs survive a rebuild."""
    return TEMP_NAME.sub("cc######", text)


# Environment variables the linkers read (GNU ld: LD_RUN_PATH is the
# output's run path when no -rpath is given). replay.py sets them.
LINKER_ENV = ("LD_RUN_PATH", "LDEMULATION", "GNUTARGET")


def linker_env(rec: dict) -> dict[str, str]:
    env = rec.get("env") or {}
    return {k: env[k] for k in LINKER_ENV if k in env}


# GCC's LTO plugin runs lto-wrapper, which reruns the compiler driver from
# these. Published with each case (replay.py passes them on), but not part of
# the case ID, which predates them.
GCC_LTO_ENV = ("COLLECT_GCC", "COLLECT_GCC_OPTIONS", "COLLECT_LTO_WRAPPER",
               "COMPILER_PATH", "GCC_EXEC_PREFIX", "LIBRARY_PATH", "OFFLOAD_TARGET_NAMES", "OFFLOAD_TARGET_DEFAULT")


def replay_env(rec: dict) -> dict[str, str]:
    env = rec.get("env") or {}
    return {**linker_env(rec), **{k: env[k] for k in GCC_LTO_ENV if k in env}}


def add_base_ld_so_conf(rec: dict, base: Path, store: Path) -> None:
    """GNU ld reads /etc/ld.so.conf to find shared inputs' DT_NEEDED
    libraries. Records captured before ld-capture.py listed it get the base
    root's files, as replay.py gave their reference replays."""
    if rec.get("flavor") != "bfd" or any(i["path"] == "/etc/ld.so.conf" for i in rec.get("inputs", [])):
        return
    for src in [base / "etc/ld.so.conf", *sorted((base / "etc/ld.so.conf.d").glob("*.conf"))]:
        if src.is_file():
            digest, size = store_file(store, src)
            rec["inputs"].append({"path": "/" + str(src.relative_to(base)), "sha256": digest, "size": size})


def case_id(rec: dict) -> str:
    key = {
        "argv0": rec["argv0"],
        "args": [canonical(a) for a in rec["args"]],
        "cwd": rec["cwd"],
        "inputs": sorted((canonical(i["path"]), i.get("sha256", "")) for i in
                         rec.get("inputs", []) + rec.get("response_files", [])),
    }
    if linker_env(rec):
        key["env"] = linker_env(rec)
    return hashlib.sha256(json.dumps(key, sort_keys=True).encode()).hexdigest()[:24]

# ELF e_machine names for the `machine` column.
MACHINES = {3: "i386", 8: "mips", 20: "ppc", 21: "ppc64", 22: "s390", 40: "arm", 62: "x86-64",
            183: "aarch64", 224: "amdgpu", 243: "riscv", 247: "bpf", 258: "loongarch"}
_MACHINE_CACHE: dict[str, str | None] = {}


def _head(store: Path, digest: str, size: int) -> bytes:
    """The first SIZE bytes of a store object."""
    import zstandard
    with open(store / digest[:2] / f"{digest}.zst", "rb") as f:
        return zstandard.ZstdDecompressor().stream_reader(f).read(size)


def _elf_machine(head: bytes) -> str | None:
    if len(head) < 20 or head[:4] != b"\x7fELF":
        return None
    m = int.from_bytes(head[18:20], "little" if head[5] == 1 else "big")
    return MACHINES.get(m, f"em-{m}")


def object_machine(store: Path, digest: str) -> str | None:
    """The ELF machine of an object, or of an archive's first ELF member."""
    if digest in _MACHINE_CACHE:
        return _MACHINE_CACHE[digest]
    head = _head(store, digest, 64)
    machine = _elf_machine(head)
    if machine is None and head.startswith(b"!<arch>\n"):
        data = _head(store, digest, 1 << 20)
        pos = 8
        while machine is None and pos + 60 <= len(data):
            field = data[pos + 48:pos + 58].split()
            size = int(field[0]) if field else 0
            machine = _elf_machine(data[pos + 60:pos + 80])
            pos += 60 + size + (size & 1)
    _MACHINE_CACHE[digest] = machine
    return machine


def link_machine(rec: dict, inputs: list[dict], store: Path) -> str:
    """The target machine of a link: its first ELF input's, or AMDGPU for
    device-code LTO links whose inputs are all bitcode."""
    for i in inputs:
        if not i.get("response_file") and (m := object_machine(store, i["sha256"])):
            return m
    text = " ".join(rec["args"])
    if "mcpu=gfx" in text or "amdgcn" in text:
        return "amdgpu"
    return "unknown"


def link_role(rec: dict, shipped_ids: set[str]) -> str:
    out = rec.get("output", "a.out")
    full = out if out.startswith("/") else os.path.join(rec["cwd"], out)
    # Go external links can install a file first linked as a.out. The
    # installation record is stronger evidence than any temporary name.
    build_id = rec.get("output_build_id")
    if build_id and rec["exit"] == 0 and build_id in shipped_ids:
        return "shipped"
    if any(d in full for d in PROBE_DIRS) or PROBE_NAMES.match(os.path.basename(out)):
        return "configure-probe"
    if rec.get("output_kind") == "rel":
        return "relocatable"
    if "/test" in full or "/tests/" in full:
        return "test"
    return "build-internal"


def restrict_tokens(value: str) -> set[str]:
    return {t for t in value.replace("(", " ").replace(")", " ").split() if not t.endswith("?")}


def load_host_scan():
    spec = importlib.util.spec_from_file_location(
        "scan_host_details", Path(__file__).resolve().parent / "scan-host-details.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


HOST = load_host_scan()
# Digests scan-host-details.py checked, and digest → {(needle, location)}.
HOST_SCANNED: set[str] = set()
HOST_HITS: dict[str, set] = {}
_SCRUBBED: dict[str, tuple[str, int]] = {}


def host_case(rec: dict, inputs: list[dict]) -> bool:
    """Whether a case's metadata or inputs carry build-host details."""
    if any(i["sha256"] in HOST_HITS for i in inputs):
        return True
    text = json.dumps(rec).encode()
    return any(v in text for v in HOST.NEEDLES.values())


def metadata_only(hits: set) -> bool:
    """Whether every hit in a binpkg is in its metadata (the saved ebuild
    environment), which runtime roots never unpack."""
    return all(re.fullmatch(r"[0-9a-f]{12}![^!]+/metadata\.tar\.[a-z0-9]+!.*", loc) for _, loc in hits)


def scrub_gpkg(data: bytes) -> bytes:
    """A gpkg with build-host details in metadata.tar.* replaced by
    placeholders and its Manifest entry updated to match."""
    import bz2
    import io
    import zstandard

    def sub(b: bytes) -> bytes:
        for k, v in HOST.NEEDLES.items():
            b = b.replace(v, f"<{k}>".encode())
        return b

    outer = tarfile.open(fileobj=io.BytesIO(data))
    members = [(m, outer.extractfile(m).read() if m.isfile() else None) for m in outer.getmembers()]
    changed: dict[str, bytes] = {}
    for m, body in members:
        if not m.name.endswith("/metadata.tar.zst"):
            continue
        inner = tarfile.open(fileobj=io.BytesIO(zstandard.ZstdDecompressor().decompressobj().decompress(body)))
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w", format=inner.format) as w:
            for im in inner.getmembers():
                c = inner.extractfile(im).read() if im.isfile() else None
                if c is not None:
                    c = bz2.compress(sub(bz2.decompress(c))) if im.name.endswith(".bz2") else sub(c)
                    im.size = len(c)
                w.addfile(im, io.BytesIO(c) if c is not None else None)
        changed[m.name] = zstandard.ZstdCompressor(level=19).compress(buf.getvalue())
    for m, body in members:
        if m.name.endswith("/Manifest"):
            text = body.decode()
            if "BEGIN PGP" in text:
                raise SystemExit("signed gpkg Manifest: cannot rewrite metadata")
            lines = []
            for line in text.splitlines():
                f = line.split()
                name = next((n for n in changed if n.endswith("/" + f[1])), None) if len(f) > 1 else None
                if f and f[0] == "DATA" and name:
                    new = changed[name]
                    line = (f"DATA {f[1]} {len(new)} BLAKE2B {hashlib.blake2b(new).hexdigest()}"
                            f" SHA512 {hashlib.sha512(new).hexdigest()}")
                lines.append(line)
            changed[m.name] = ("\n".join(lines) + "\n").encode()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=outer.format) as w:
        for m, body in members:
            body = changed.get(m.name, body)
            if body is not None:
                m.size = len(body)
            w.addfile(m, io.BytesIO(body) if body is not None else None)
    return buf.getvalue()


def scrubbed_object(args, digest: str, size: int) -> tuple[str, int]:
    """DIGEST, or a stored copy of the binpkg with build-host details removed
    from its metadata (checked clean by the same scan)."""
    if digest not in HOST_HITS:
        return digest, size
    if digest not in _SCRUBBED:
        import zstandard
        with open(args.store / digest[:2] / f"{digest}.zst", "rb") as f:
            data = zstandard.ZstdDecompressor().stream_reader(f).read()
        new = scrub_gpkg(data)
        left = HOST.scan_bytes(new, digest[:12])
        if left:
            raise SystemExit(f"{digest}: build-host details left after scrubbing: {sorted(left)[:3]}")
        tmp = args.work / "scratch" / f"scrub-{digest}.gpkg.tar"
        tmp.parent.mkdir(parents=True, exist_ok=True)
        tmp.write_bytes(new)
        _SCRUBBED[digest] = store_file(args.store, tmp)
        tmp.unlink()
        HOST_SCANNED.add(_SCRUBBED[digest][0])
    return _SCRUBBED[digest]


def stored_scanned(args, path: Path) -> tuple[str, int]:
    """store_file for an object first stored here (a runtime root's
    binpkg), scanned for build-host details and recorded in the scan
    directory like scan-host-details.py's own results."""
    digest, size = store_file(args.store, path)
    if digest not in HOST_SCANNED:
        _, hits = HOST.scan_one(str(args.store / digest[:2] / f"{digest}.zst"))
        with open(args.host_scan / "hits.tsv", "a") as hf:
            for k, loc in sorted(hits):
                hf.write(f"{digest}\t{k}\t{loc}\n")
        with open(args.host_scan / "scanned.txt", "a") as sf:
            sf.write(digest + "\n")
        HOST_SCANNED.add(digest)
        if hits:
            HOST_HITS[digest] = set(hits)
    return digest, size


def load_smoke_check():
    spec = importlib.util.spec_from_file_location("smoke_check", Path(__file__).resolve().parent / "smoke-check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def store_file(store: Path, path: Path, level: list[str] = ["-3"]) -> tuple[str, int]:
    """Add a file to the object store (zstd, keyed by the raw SHA-256)."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    digest = h.hexdigest()
    dest = store / digest[:2] / f"{digest}.zst"
    if not dest.exists():
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = dest.with_suffix(".tmp")
        subprocess.run(["zstd", "-q", *level, "-T0", "-f", "-o", str(tmp), str(path)], check=True)
        tmp.replace(dest)
    return digest, path.stat().st_size


# Base root paths the runtime roots leave out: binpkg and distfile caches
# (bind-mounted during builds), scratch directories, logs and the corpus's own
# build scripts. The Portage tree stays: Portage tools read it when probed.
BASE_EXCLUDE = ("./var/cache/binpkgs", "./var/cache/distfiles", "./var/cache/binhost", "./var/tmp/*",
                "./tmp/*", "./var/log", "./usr/lib/corpus")


def base_object(store: Path, base: Path, scratch: Path) -> tuple[str, int]:
    """The base root as one reproducible tar (sorted, numeric owners)."""
    scratch.mkdir(parents=True, exist_ok=True)
    tar = scratch / "base-root.tar"
    subprocess.run(["tar", "-C", str(base), "--sort=name", "--numeric-owner", "--xattrs",
                    "--format=posix", "--pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime",
                    *[f"--exclude={e}" for e in BASE_EXCLUDE], "-cf", str(tar), "."], check=True)
    try:
        return store_file(store, tar, ["-15", "--long=27"])
    finally:
        tar.unlink()


SCRUB_DIRS: list[str] = []  # host directories, set from --results


def scrub_host(text: str) -> tuple[str, bool]:
    """Remove the build host's name, kernel build and corpus directory from
    probe output (`uname -a`, banners, `ps` listings) before publication.
    Output truncated mid-hostname is caught by matching any 8+ character
    prefix at the end of the text. Such a probe's output depends on the
    host, so it is marked reference_flaky."""
    u = os.uname()
    out = text
    for value, label in ((u.version, "<kernel-version>"), (u.release, "<kernel-release>"),
                         (u.nodename, "<hostname>"), *((d, "<corpus>") for d in SCRUB_DIRS)):
        if value:
            out = out.replace(value, label)
    name = u.nodename
    for n in range(len(name) - 1, 7, -1):
        if out.endswith(name[:n]):
            out = out[: -n] + "<hostname>"
            break
    return out, out != text


def public_path(path, results) -> str:
    """A record path relative to a results directory (`pkgs/...`): no host paths."""
    path = Path(path)
    for root in results:
        for base in (Path(root), Path(root).resolve()):
            for p in (path, path.resolve()):
                try:
                    return str(p.relative_to(base))
                except ValueError:
                    pass
    return path.name


def write_card(args, package_rows, case_rows, object_rows, exclusions, packages_by_cpv,
               runtime_rows) -> None:
    """Write README.md (dataset card) and LICENSES.md."""
    template = (Path(__file__).resolve().parent / "dataset-card.md").read_text()
    built = sum(r["build_ok"] for r in package_rows)
    outcomes = Counter()
    for r in package_rows:
        if r["build_ok"]:
            outcomes["built with LLD" if r["lld_exit"] == 0 else "built with GNU ld after LLD failed"] += 1
        elif r["deps_exit"]:
            outcomes["dependencies could not be installed"] += 1
        elif r["timed_out"]:
            outcomes["timed out"] += 1
        else:
            outcomes["failed with both linkers"] += 1
    roles = Counter(c["role"] for c in case_rows)
    reasons = Counter(e["reason"].split(":")[0] for e in exclusions if e["kind"] == "case")
    unfinished = sum(e["kind"] == "package" and e["reason"] == "build not finished" for e in exclusions)
    if unfinished:
        outcomes["build not finished (dependency rebuild cut short)"] = unfinished
    lines = ["| Package outcome | Packages |", "| --- | --- |"]
    lines += [f"| {k} | {v:,} |" for k, v in outcomes.most_common()]
    lines += ["", "| Role | Cases |", "| --- | --- |"]
    lines += [f"| `{k}` | {v:,} |" for k, v in roles.most_common()]
    if reasons:
        lines += ["", "| Excluded cases | Count |", "| --- | --- |"]
        lines += [f"| {k} | {v:,} |" for k, v in reasons.most_common()]
    lines += ["", "Packages that were never attempted (masked, unavailable on amd64, "
              "non-free licenses, fetch restrictions, live ebuilds, and the "
              "`virtual`, `acct-*` and `sec-keys` categories) are listed in "
              "`selection.jsonl.zst`."]
    n = len(case_rows)
    size_category = ("n<1K" if n < 1_000 else "1K<n<10K" if n < 10_000 else "10K<n<100K"
                     if n < 100_000 else "100K<n<1M" if n < 1_000_000 else "1M<n<10M")
    example = next((c for c in case_rows if c["role"] == "shipped"), case_rows[0] if case_rows else None)
    card = template.format(
        size_category=size_category, packages=len(package_rows), packages_built=built,
        cases=n, objects=len(object_rows),
        unique_gb=sum(o["size"] for o in object_rows) / 1e9,
        stored_gb=sum(o["stored_size"] for o in object_rows) / 1e9,
        tree_commit=args.tree_commit, tree_commit_short=args.tree_commit[:9],
        stage3=args.stage3, gcc_version=args.gcc_version, lld_version=args.lld_version,
        bfd_version=args.bfd_version, repo_id=args.repo_id, revision=args.revision,
        sources_repo_id=args.sources_repo_id,
        example_case=example["case_id"] if example else "CASE_ID",
        example_package=example["cp"] if example else "dev-libs/libyaml",
        runtime_example=runtime_rows[0]["cp"] if runtime_rows else "dev-libs/libyaml",
        runtime_packages=len(runtime_rows),
        coverage="\n".join(lines))
    (args.out / "README.md").write_text(card)

    # Licenses of every package that owns a published input or was built.
    used = defaultdict(set)
    for c in case_rows:
        used[c["cpv"]].add("target")
        for i in c["inputs"]:
            if i["owner"]:
                used[i["owner"]].add("input")
    if runtime_rows:
        vdb = args.work / "base/var/db/pkg"
        for c in vdb.iterdir():
            for p in c.iterdir():
                used[f"{c.name}/{p.name}"].add("runtime")
                lic = vdb / c.name / p.name / "LICENSE"
                if lic.exists():
                    packages_by_cpv.setdefault(f"{c.name}/{p.name}", {"LICENSE": lic.read_text().strip()})
        for r in runtime_rows:
            used[r["cpv"]].add("runtime")
            for d in r["dependencies"]:
                used[d["cpv"]].add("runtime")
    tokens: dict[str, set[str]] = defaultdict(set)
    for cpv in used:
        lic = packages_by_cpv.get(cpv, {}).get("LICENSE", "")
        for t in lic.replace("(", " ").replace(")", " ").split():
            if t.endswith("?") or t == "||":
                continue
            tokens[t].add(cpv)
    out = ["# Licenses", "",
           "Input files are covered by the licenses of the Gentoo packages that",
           "installed them or, for files produced during a build, of the package",
           "being built.", "",
           "For every copyleft-licensed package below (GPL, LGPL, MPL and similar),",
           "the corresponding source is published in",
           f"[{args.sources_repo_id}](https://huggingface.co/datasets/{args.sources_repo_id}):",
           "the exact source archives the ebuild fetched, and the ebuild, patches and",
           f"`Manifest` from the Gentoo tree at commit `{args.tree_commit}`.",
           "The same archives are on Gentoo mirrors under `distfiles/` while that",
           "version stays in the tree. Permissively licensed packages are covered",
           "by the license texts below.", ""]
    out += ["| License | Packages |", "| --- | --- |"]
    for t in sorted(tokens):
        pk = sorted(tokens[t])
        out.append(f"| {t} | {len(pk)}: {', '.join(pk[:6])}{' …' if len(pk) > 6 else ''} |")
    out += ["", "## License texts", ""]
    for t in sorted(tokens):
        lp = args.licenses_dir / t
        if lp.exists():
            out += [f"### {t}", "", "```text", lp.read_text(errors="replace").rstrip(), "```", ""]
    (args.out / "LICENSES.md").write_text("\n".join(out) + "\n")
    pq.write_table(pa.Table.from_pylist([
        {"cpv": cpv, "uses": sorted(used[cpv]),
         "license": packages_by_cpv.get(cpv, {}).get("LICENSE", "")} for cpv in sorted(used)]),
        args.out / "licenses.parquet", compression="zstd")


def add_runtime(args, pkg_dirs, case_rows, exclusions, obj_users, obj_size, pkg_objects) -> list[dict]:
    """Runtime roots of smoke-checked packages (see the module docstring)."""
    sc = load_smoke_check()
    binpkgs = sc.Binpkgs(args.work / "binpkgs", args.work / "scratch")
    vdb = args.work / "base/var/db/pkg"
    base_use = sc.base_packages(vdb)
    shipped_cases = {(c["cp"], c["attempt"], c["output_build_id"]): c["case_id"]
                     for c in case_rows if c["role"] == "shipped"}
    rows, base_digest = [], None
    for pdir in pkg_dirs:
        smoke_path = pdir / f"smoke-{args.smoke_label}.json"
        if not smoke_path.exists():
            continue
        smoke = json.loads(smoke_path.read_text())
        if smoke.get("status") not in ("ok", "differs"):
            continue
        done = json.loads((pdir / "done.json").read_text())
        rec = pdir / "records"
        installed = json.loads((rec / "installed.json").read_text())
        attempt = "lld" if done.get("lld_exit") == 0 else "bfd"
        packages = {p["cpv"]: p for p in installed.get("packages", [])}

        def exclude(reason: str) -> None:
            exclusions.append({"kind": "runtime", "id": done["cpv"], "cp": done["cp"], "reason": reason,
                               "record": public_path(smoke_path, args.results)})

        outputs, unpublished = [], []
        for elf in installed.get("target_elf", []):
            bid = elf.get("output_build_id")
            if not bid:
                continue
            key = (done["cp"], attempt, bid)
            if key in shipped_cases:
                outputs.append({"path": elf["path"], "case_id": shipped_cases[key]})
            else:
                # Stays as the binpkg shipped it (reference-linked).
                unpublished.append(elf["path"])
        if not outputs:
            exclude("runtime: no published shipped link")
            continue
        gpkgs = sorted((rec / "target-pkg").rglob("*.gpkg.tar"))
        deps, missing = sc.runtime_plan(installed, gpkgs, binpkgs, base_use)
        if missing:
            exclude(f"runtime: dependency binpkg missing: {missing[:3]}")
            continue
        restricted = [c for c in [done["cpv"], *deps]
                      if restrict_tokens(packages.get(c, {}).get("RESTRICT", "")) & WITHHOLD_RESTRICT]
        if restricted:
            exclude(f"runtime: package restricts redistribution: {restricted[:3]}")
            continue
        if base_digest is None:
            base_digest, base_size = base_object(args.store, args.work / "base", args.work / "scratch")
        own = [stored_scanned(args, g) for g in gpkgs]
        dep_objs = [(cpv, *stored_scanned(args, path)) for cpv, path in deps.items()]
        if smoke.get("deps_missing") or smoke.get("runtime_archives") != {
            "targets": [d for d, _ in own],
            "dependencies": {c: d for c, d, _ in dep_objs},
        }:
            exclude("runtime: package archive set changed or unrecorded, rerun smoke-check.py --redo")
            continue
        host = [c for c, d in [*((done["cpv"], d) for d, _ in own), *((c, d) for c, d, _ in dep_objs)]
                if d in HOST_HITS and not metadata_only(HOST_HITS[d])]
        if host:
            exclude(f"runtime: installed files embed build-host details: {host[:3]}")
            continue
        own = [scrubbed_object(args, d, n) for d, n in own]
        dep_objs = [(c, *scrubbed_object(args, d, n)) for c, d, n in dep_objs]
        for digest, size in [(base_digest, base_size), *own, *[(d, s) for _, d, s in dep_objs]]:
            obj_users[digest].add(done["cp"])
            obj_size[digest] = size
            pkg_objects[done["cp"]].add(digest)
        probes = []
        for key, p in sorted(smoke.get("probes", {}).items()):
            text, host_dependent = scrub_host(p["ref"].get("text", ""))
            path, _, rest = key.partition(" ")
            argv = [path, rest] if rest != "dlopen" else ["/usr/bin/python3", "-c", sc.LIB_PROBE, path]
            ref = p["ref"]
            probes.append({"key": key, "argv": argv, "exit": str(ref.get("exit")),
                           "stdout_sha256_16": ref.get("stdout", ""), "stderr_sha256_16": ref.get("stderr", ""),
                           "text": text, "reference_flaky": p["verdict"] == "flaky" or host_dependent})
        rows.append({
            "cp": done["cp"], "cpv": done["cpv"], "base_sha256": base_digest,
            "target_binpkgs": [d for d, _ in own],
            "dependencies": [{"cpv": c, "use": packages.get(c, {}).get("USE", ""), "sha256": d}
                             for c, d, _ in dep_objs],
            "outputs": outputs, "unpublished_outputs": unpublished, "probes": probes,
            "probe_timeout": 5.0,
        })
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--results", type=Path, action="append", required=True)
    ap.add_argument("--store", type=Path, default=Path("/root/gentoo-corpus/store"))
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--pack-bytes", type=int, default=384 << 20)
    ap.add_argument("--shared-threshold", type=int, default=8,
                    help="objects used by at least this many packages go to shared packs")
    ap.add_argument("--tree-commit", default="")
    ap.add_argument("--require-replay", action="store_true", default=True)
    ap.add_argument("--selection", type=Path, default=Path("/root/gentoo-corpus/results/selection.jsonl"))
    ap.add_argument("--repo-id", default="kheavey/gentoo-linker-corpus")
    ap.add_argument("--sources-repo-id", default="kheavey/gentoo-linker-corpus-sources")
    ap.add_argument("--revision", default="main")
    ap.add_argument("--stage3", default="stage3-amd64-openrc-20261206T170153Z")
    ap.add_argument("--gcc-version", default="16.2.1_p20260926")
    ap.add_argument("--lld-version", default="23.1.6")
    ap.add_argument("--bfd-version", default="2.47")
    ap.add_argument("--work", type=Path, default=Path("/root/gentoo-corpus"),
                    help="corpus work directory (base root, binpkgs, scratch)")
    ap.add_argument("--smoke-label", default="bald", help="smoke-check results whose reference arm is published")
    ap.add_argument("--licenses-dir", type=Path,
                    default=Path("/root/gentoo-corpus/base/var/db/repos/gentoo/licenses"))
    ap.add_argument("--host-scan", type=Path, default=Path("/root/gentoo-corpus/host-scan"),
                    help="scan-host-details.py output for the store")
    args = ap.parse_args()
    scanned, hits = HOST.load(args.host_scan, args.work)
    HOST_SCANNED.update(scanned)
    HOST_HITS.update(hits)
    SCRUB_DIRS.extend(dict.fromkeys(str(Path(r).resolve().parent) for r in args.results))
    SCRUB_DIRS.append(str(args.work.resolve()))
    (args.out / "data").mkdir(parents=True, exist_ok=True)

    package_rows, case_rows, exclusions = [], [], []
    obj_users: dict[str, set[str]] = defaultdict(set)
    obj_size: dict[str, int] = {}
    pkg_objects: dict[str, set[str]] = defaultdict(set)
    packages_by_cpv: dict[str, dict] = {}
    full_targets: dict[str, dict] = {}

    pkg_dirs = sorted(p for r in args.results for p in (r / "pkgs").iterdir() if (p / "done.json").exists())
    for pdir in pkg_dirs:
        done = json.loads((pdir / "done.json").read_text())
        rec_dir = pdir / "records"
        inst_path = rec_dir / "installed.json"
        inst = json.loads(inst_path.read_text()) if inst_path.exists() and inst_path.stat().st_size else {}
        packages = {p["cpv"]: p for p in inst.get("packages", [])}
        # A test run's reference arm (test-cases.py) links the package with
        # USE=test but never installs it: its own metadata is the full run's.
        origin = done.get("origin", "full-build")
        if origin == "full-build":
            packages_by_cpv.update(packages)
            target = packages.get(done["cpv"], {})
            full_targets[done["cpv"]] = target
        else:
            target = full_targets.get(done["cpv"], {})
        owners = inst.get("input_owners", {})
        shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
        replay = {}
        rp = pdir / "replay-ref.json"
        if rp.exists():
            for r in json.loads(rp.read_text()):
                replay[os.path.basename(r["record"])] = r
        build_ok = done.get("lld_exit") == 0 or done.get("bfd_exit") == 0
        if origin == "full-build":
            package_rows.append({
                "cp": done["cp"], "cpv": done["cpv"], "keyword": done["keyword"],
                "deps_exit": done.get("deps_exit"), "lld_exit": done.get("lld_exit"),
                "bfd_exit": done.get("bfd_exit"), "timed_out": done.get("timed_out", False),
                "build_ok": build_ok, "seconds": done.get("seconds"),
                "scratch_bytes": done.get("scratch_bytes"),
                "use": target.get("USE", ""), "iuse": target.get("IUSE", ""),
                "license": target.get("LICENSE", ""), "slot": target.get("SLOT", ""),
                "restrict": target.get("RESTRICT", ""), "cflags": target.get("CFLAGS", ""),
                "cxxflags": target.get("CXXFLAGS", ""), "ldflags": target.get("LDFLAGS", ""),
                "accept_keywords": (rec_dir / "accept_keywords").read_text() if (rec_dir / "accept_keywords").exists() else "",
                "package_use": (rec_dir / "package_use").read_text() if (rec_dir / "package_use").exists() else "",
                "dependencies": json.dumps(sorted(
                    {k: {f: v.get(f) for f in ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5")}
                     for k, v in packages.items()}.items())),
                "tree_commit": args.tree_commit,
            })
        withheld_pkg = restrict_tokens(target.get("RESTRICT", "")) & WITHHOLD_RESTRICT
        for mode in ("lld", "bfd"):
            ldir = rec_dir / f"links-{mode}"
            if not ldir.exists():
                continue
            for rpath in sorted(ldir.glob("*.json")):
                rec = json.loads(rpath.read_text())
                add_base_ld_so_conf(rec, args.work / "base", args.store)
                cid = case_id(rec)
                reason = None
                # /dev/null stays in the arguments; every replay sandbox has one.
                inputs = [i for i in rec.get("inputs", []) + rec.get("response_files", [])
                          if "/dev/null" not in (i.get("path"), i.get("real"))]
                if origin != "full-build" and not target:
                    reason = "test build: package metadata unavailable"
                elif any("sha256" not in i for i in inputs):
                    reason = "incomplete inputs"
                elif host_case(rec, inputs):
                    reason = "embeds build-host details"
                elif not rec.get("depfile") and not rec.get("inputs_from"):
                    reason = "input list unavailable"
                elif withheld_pkg:
                    reason = f"RESTRICT={' '.join(sorted(withheld_pkg))}"
                else:
                    owner_bad = []
                    for i in inputs:
                        owner = owners.get(i["path"]) or owners.get(os.path.join(rec["cwd"], i["path"]))
                        if owner and owner != done["cpv"]:
                            ow = packages.get(owner, {})
                            if restrict_tokens(ow.get("RESTRICT", "")) & WITHHOLD_RESTRICT:
                                owner_bad.append(owner)
                    if owner_bad:
                        reason = f"input owner restricts redistribution: {sorted(set(owner_bad))[:3]}"
                rr = replay.get(rpath.name)
                if reason is None and args.require_replay:
                    if rr is None:
                        reason = "not replayed"
                    elif rr["status"] not in ("identical", "same-failure"):
                        reason = f"reference replay {rr['status']}"
                if reason:
                    exclusions.append({"kind": "case", "id": cid, "cp": done["cp"], "reason": reason,
                                       "record": public_path(rpath, args.results)})
                    continue
                input_rows = []
                for i in inputs:
                    owner = owners.get(i["path"]) or owners.get(os.path.join(rec["cwd"], i["path"])) or ""
                    input_rows.append({"path": i["path"], "sha256": i["sha256"], "size": i["size"],
                                       "real_path": i.get("real", ""),
                                       "symlinks": json.dumps(i.get("symlinks", [])),
                                       "owner": owner,
                                       "response_file": i in rec.get("response_files", [])})
                    obj_users[i["sha256"]].add(done["cp"])
                    obj_size[i["sha256"]] = i["size"]
                    pkg_objects[done["cp"]].add(i["sha256"])
                case_rows.append({
                    "case_id": cid, "cp": done["cp"], "cpv": done["cpv"], "attempt": mode, "origin": origin,
                    "flavor": rec["flavor"],
                    "machine": link_machine(rec, input_rows, args.store), "argv0": rec["argv0"], "args": rec["args"],
                    "cwd": rec["cwd"], "output": rec.get("output", ""),
                    "role": link_role(rec, shipped), "exit": rec["exit"],
                    "output_kind": rec.get("output_kind"), "output_sha256": rec.get("output_sha256"),
                    "output_size": rec.get("output_size"), "output_build_id": rec.get("output_build_id"),
                    "stderr": rec.get("stderr", "")[:4096], "reference_seconds": rec.get("seconds"),
                    "inputs": input_rows, "replay_status": rr["status"] if rr else None,
                    "ebuild_phase": rec.get("env", {}).get("EBUILD_PHASE"),
                    "env": json.dumps(replay_env(rec), sort_keys=True),
                    # The reference replay ran GCC's LTO: replaying needs the
                    # base root's compiler (replay.py --base).
                    "needs_base": bool(rr and rr.get("gcc_lto") == "ran"),
                })
        if not build_ok and origin == "full-build":
            exclusions.append({"kind": "package", "id": done["cpv"], "cp": done["cp"],
                               "reason": "deps failed" if done.get("deps_exit") else
                               ("timeout" if done.get("timed_out") else "build failed"), "record": ""})

    # Selected packages with no finished build (a run stopped before them).
    finished = {json.loads((p / "done.json").read_text())["cp"] for p in pkg_dirs}
    for line in args.selection.read_text().splitlines():
        row = json.loads(line)
        if row["status"] == "selected" and row["cp"] not in finished:
            exclusions.append({"kind": "package", "id": row["cp"], "cp": row["cp"],
                               "reason": "build not finished", "record": ""})

    # Duplicate case IDs (identical link repeated) are kept once.
    seen, unique = set(), []
    for c in case_rows:
        if c["case_id"] in seen:
            continue
        seen.add(c["case_id"])
        unique.append(c)
    case_rows = unique

    runtime_rows = add_runtime(args, pkg_dirs, case_rows, exclusions, obj_users, obj_size, pkg_objects)

    # Pack assignment: shared objects first, then per package.
    order: list[str] = []
    shared = sorted(d for d, users in obj_users.items() if len(users) >= args.shared_threshold)
    order.extend(shared)
    placed = set(shared)
    for cp in sorted(pkg_objects):
        for d in sorted(pkg_objects[cp]):
            if d not in placed:
                placed.add(d)
                order.append(d)
    object_rows = []
    pack_no, pack, pack_bytes = 0, None, 0

    def open_pack(n: int):
        return tarfile.open(args.out / "data" / f"pack-{n:05d}.tar", "w", format=tarfile.USTAR_FORMAT)

    pack = open_pack(pack_no)
    unscanned = [d for d in order if d not in HOST_SCANNED]
    leaking = [d for d in order if d in HOST_HITS]
    if unscanned or leaking:
        raise SystemExit(f"refusing to publish: {len(unscanned)} objects not scanned by scan-host-details.py "
                         f"(e.g. {unscanned[:2]}), {len(leaking)} with build-host details (e.g. {leaking[:2]})")
    for d in order:
        blob = args.store / d[:2] / f"{d}.zst"
        stored = blob.stat().st_size
        if pack_bytes and pack_bytes + stored > args.pack_bytes:
            pack.close()
            pack_no += 1
            pack, pack_bytes = open_pack(pack_no), 0
        info = tarfile.TarInfo(f"{d}.zst")
        info.size, info.mtime, info.mode = stored, 0, 0o644
        with open(blob, "rb") as f:
            pack.addfile(info, f)
        # Data offset: after this member's 512-byte header.
        offset = pack.offset - ((stored + 511) // 512) * 512
        object_rows.append({"sha256": d, "size": obj_size[d], "pack": f"data/pack-{pack_no:05d}.tar",
                            "offset": offset, "stored_size": stored,
                            "packages": len(obj_users[d]), "shared": d in shared})
        pack_bytes += stored + 512
    pack.close()

    pq.write_table(pa.Table.from_pylist(package_rows), args.out / "packages.parquet", compression="zstd")
    pq.write_table(pa.Table.from_pylist(case_rows), args.out / "invocations.parquet", compression="zstd")
    pq.write_table(pa.Table.from_pylist(object_rows), args.out / "objects.parquet", compression="zstd")
    if runtime_rows:
        pq.write_table(pa.Table.from_pylist(runtime_rows), args.out / "runtime.parquet", compression="zstd")
    pq.write_table(pa.Table.from_pylist(exclusions or [{"kind": "", "id": "", "cp": "", "reason": "", "record": ""}]),
                   args.out / "exclusions.parquet", compression="zstd")

    write_card(args, package_rows, case_rows, object_rows, exclusions, packages_by_cpv, runtime_rows)
    import subprocess
    with open(args.out / "selection.jsonl.zst", "wb") as f:
        subprocess.run(["zstd", "-q", "-19", "-c", str(args.selection)], stdout=f, check=True)
    # Build-root symlinks (merged-usr layout) every replay recreates.
    base = Path("/root/gentoo-corpus/base")
    root_links = [{"link": "/" + str(e.relative_to(base)), "target": os.readlink(e)}
                  for parent in (base, base / "usr") for e in sorted(parent.iterdir()) if e.is_symlink()]
    (args.out / "root-symlinks.json").write_text(json.dumps(root_links, indent=1) + "\n")
    tools = args.out / "tools"
    tools.mkdir(exist_ok=True)
    for name in ("fetch-case.py", "replay.py", "runtime-root.py"):
        (tools / name).write_bytes((Path(__file__).resolve().parent / name).read_bytes())

    sums = []
    for p in sorted(args.out.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS" and p.suffix in (".parquet", ".tar", ".md", ".py", ".zst", ".json") and p.name != "summary.json":
            h = hashlib.sha256()
            with open(p, "rb") as f:
                while chunk := f.read(1 << 20):
                    h.update(chunk)
            sums.append(f"{h.hexdigest()}  {p.relative_to(args.out)}")
    (args.out / "SHA256SUMS").write_text("\n".join(sums) + "\n")

    summary = {
        "packages": len(package_rows),
        "packages_built": sum(r["build_ok"] for r in package_rows),
        "cases": len(case_rows),
        "roles": Counter(c["role"] for c in case_rows),
        "origins": Counter(c["origin"] for c in case_rows),
        "objects": len(object_rows),
        "unique_bytes": sum(o["size"] for o in object_rows),
        "stored_bytes": sum(o["stored_size"] for o in object_rows),
        "packs": pack_no + 1,
        "runtime_packages": len(runtime_rows),
        "exclusions": Counter(e["reason"].split(":")[0] for e in exclusions),
    }
    (args.out / "summary.json").write_text(json.dumps(summary, indent=1, default=dict) + "\n")
    print(json.dumps(summary, indent=1, default=dict))
    return 0


if __name__ == "__main__":
    sys.exit(main())
