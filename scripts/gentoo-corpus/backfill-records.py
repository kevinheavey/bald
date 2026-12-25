#!/usr/bin/env python3
"""Bring link records captured by an older ld-capture shim up to date.

    backfill-records.py RESULTS [--base BASE] [--store STORE]

Adds linker plugins named on the command line as inputs (taken from the
unchanged base root, where the build root got them) and re-derives the output
path through response files. A record whose output path changes this way lost
its output digest at capture time; it keeps "output_sha256" unset, so replay
reports it as having no reference output. Records are rewritten in place and
marked with "backfilled"; replay results for changed packages are removed.
"""

from __future__ import annotations

import argparse
import importlib.machinery
import importlib.util
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_shim():
    loader = importlib.machinery.SourceFileLoader("ld_capture", str(HERE / "ld-capture.py"))
    spec = importlib.util.spec_from_loader("ld_capture", loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", type=Path)
    ap.add_argument("--base", type=Path, default=Path("/root/gentoo-corpus/base"))
    ap.add_argument("--store", type=Path, default=Path("/root/gentoo-corpus/store"))
    args = ap.parse_args()
    shim = load_shim()
    shim.STORE = str(args.store)
    shim.HCACHE = "/tmp/backfill-hcache"
    changed_pkgs = set()
    counts = {"records": 0, "plugins": 0, "outputs": 0}
    for rec_path in sorted(args.results.glob("pkgs/*/records/links-*/*.json")):
        rec = json.loads(rec_path.read_text())
        if rec.get("backfilled") == 3:
            continue
        counts["records"] += 1
        changed = False
        # Expand response files from their stored copies.
        rsp_text = {}
        for r in rec.get("response_files", []):
            if "sha256" in r:
                blob = args.store / r["sha256"][:2] / f"{r['sha256']}.zst"
                rsp_text[r["path"]] = subprocess.run(["zstd", "-q", "-d", "-c", str(blob)],
                                                     capture_output=True, check=True).stdout.decode(
                                                         "utf-8", "surrogateescape")

        def expand(a: list[str], depth: int = 0) -> list[str]:
            out = []
            for x in a:
                if x.startswith("@") and x[1:] in rsp_text and depth < 8:
                    out.extend(expand(shim.parse_response_file(rsp_text[x[1:]]), depth + 1))
                else:
                    out.append(x)
            return out

        expanded = expand(rec["args"])
        out = shim.output_path(expanded)
        if out != rec.get("output"):
            rec["output"] = out
            rec.pop("output_sha256", None)
            rec["output_lost"] = "output path was inside a response file"
            counts["outputs"] += 1
            changed = True
        before = len(rec.get("inputs", []))
        rec["inputs"] = [i for i in rec.get("inputs", [])
                         if not (shim.ARCHIVE_NAME_REF.match(i["path"]) and "sha256" not in i)]
        if len(rec["inputs"]) != before:
            counts["archive_refs_dropped"] = counts.get("archive_refs_dropped", 0) + before - len(rec["inputs"])
            changed = True
        have = {i["path"] for i in rec.get("inputs", [])}
        # Thin archive members the old parser misnamed were never stored.
        for inp in list(rec.get("inputs", [])):
            if "sha256" not in inp or inp["size"] > 64 << 20:
                continue
            blob = args.store / inp["sha256"][:2] / f"{inp['sha256']}.zst"
            head = subprocess.run(["sh", "-c", 'zstd -q -d -c "$1" | head -c 8', "sh", str(blob)],
                                  capture_output=True).stdout
            if head != b"!<thin>\n":
                continue
            raw = subprocess.run(["zstd", "-q", "-d", "-c", str(blob)], capture_output=True).stdout
            tmpdir = Path("/tmp/backfill-thin")
            tmpdir.mkdir(exist_ok=True)
            arch = tmpdir / "a.a"
            arch.write_bytes(raw)
            apath = inp["path"] if inp["path"].startswith("/") else str(Path(rec["cwd"]) / inp["path"])
            for member in shim.thin_archive_members(str(arch)):
                if member.startswith(f"{tmpdir}/"):
                    rel = os.path.relpath(member, str(tmpdir))
                    full = os.path.normpath(os.path.join(os.path.dirname(apath), rel))
                else:
                    full = member  # absolute member path
                if full not in have and os.path.relpath(full, rec["cwd"]) not in have:
                    rec["inputs"].append({"path": full, "error": "thin archive member not captured"})
                    have.add(full)
                    counts["members_lost"] = counts.get("members_lost", 0) + 1
                    changed = True
        for plugin in shim.plugin_paths(expanded):
            if plugin in have:
                continue
            host = args.base / plugin.lstrip("/")
            if not host.is_file():
                # Not a base file (e.g. GCC's own build tree): lost for good.
                rec.setdefault("inputs", []).append(
                    {"path": plugin, "error": "plugin not captured by the shim at build time"})
                counts["plugins_lost"] = counts.get("plugins_lost", 0) + 1
                changed = True
                continue
            st = host.stat()
            digest = shim.store_object(str(host), shim.file_digest(str(host), st))
            entry = {"path": plugin, "sha256": digest, "size": st.st_size}
            chain = [
                {"link": c["link"][len(str(args.base)):] or "/", "target": c["target"]}
                for c in shim.symlink_chain(str(host))
                if c["link"].startswith(str(args.base))
            ]
            if chain:
                entry["symlinks"] = chain
            rec.setdefault("inputs", []).append(entry)
            counts["plugins"] += 1
            changed = True
        rec["backfilled"] = 3
        # Records belong to the build user in sticky 1777 directories, where
        # fs.protected_regular refuses even root an O_CREAT open; rename works.
        tmp = rec_path.with_name(f".{rec_path.name}.backfill")
        tmp.write_text(json.dumps(rec, separators=(",", ":")))
        tmp.replace(rec_path)
        if changed:
            changed_pkgs.add(rec_path.parents[2])
    for pkg in changed_pkgs:
        for name in ("replay-ref.json", "replay-ref.summary"):
            (pkg / name).unlink(missing_ok=True)
    counts["packages_changed"] = len(changed_pkgs)
    print(json.dumps(counts))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
