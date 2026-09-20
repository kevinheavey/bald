"""Matched current-PGO/Mold comparison and labelled diagnostic ablations."""

import hashlib, json, statistics, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from bench_env import controlled_environment
from bench_exec import run
from bench_stats import balanced_pair_orders, paired_ratio

BINS = {
    "bald": "/home/user/reference/bald-captured-apps/linkers/article-improvements-20260920/bald-pgo-final",
    "mold": "/home/user/reference/bald-captured-apps/linkers/latest-20260919-captured/mold/ld",
}
root = Path("/tmp/bald-gap-diagnosis")
root.mkdir(exist_ok=True)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main(cells=None, name="matched", rounds=12):
    env = controlled_environment()
    env["BALD_CACHE"] = "off"
    if cells is None:
        cells = [
            ("godot-debug", False, False, []),
            ("blender-release", False, False, []),
            ("blender-debug", False, False, []),
        ] + [
            ("clang-release", reuse, fork, [])
            for reuse in [False, True]
            for fork in [False, True]
        ]
        cells += [
            ("godot-debug", False, False, ["--strip-debug"]),
            ("godot-debug", False, False, ["--threads=16"]),
            ("blender-release", False, False, ["--threads=16"]),
        ]
    report = {
        "binaries": {
            k: {"path": v, "sha256": digest(Path(v))} for k, v in BINS.items()
        },
        "rounds": rounds,
        "cells": [],
    }
    for workload, reuse, fork, extra in cells:
        key = f"{workload}.ext4.{'reuse' if reuse else 'fresh'}.{'fork' if fork else 'no-fork'}.{extra}"
        cwd = Path("/dev/shm/bald-article-inputs/bench") / workload
        commands = {
            a: [b, "@rsp", "-o", str(root / (a + ".out"))]
            + ([] if fork else ["--no-fork"])
            + extra
            for a, b in BINS.items()
        }
        for a in BINS:
            (root / (a + ".out")).unlink(missing_ok=True)
        samples = []
        hashes = {}
        sizes = {}
        inodes = {}
        orders = ["AB"] + balanced_pair_orders(rounds, key)
        for n, order in enumerate(orders):
            for ch in order:
                arm = "bald" if ch == "A" else "mold"
                out = root / (arm + ".out")
                if not reuse:
                    out.unlink(missing_ok=True)
                ms, code, drained, err = run(
                    commands[arm], cwd=cwd, environment=env, timeout=300
                )
                assert code == 0 and drained, (key, arm, err)
                if n == 0:
                    hashes[arm] = digest(out)
                    sizes[arm] = out.stat().st_size
                    inodes[arm] = out.stat().st_ino
                    assert out.open("rb").read(4) == b"\x7fELF"
                elif reuse:
                    assert out.stat().st_ino == inodes[arm]
                samples.append({"round": n - 1, "arm": arm, "ms": ms})
                if not reuse:
                    out.unlink()
        for a in BINS:
            out = root / (a + ".out")
            if out.exists():
                assert digest(out) == hashes[a]
                out.unlink()
        v = {
            a: [s["ms"] for s in samples if s["round"] >= 0 and s["arm"] == a]
            for a in BINS
        }
        cell = {
            "key": key,
            "commands": commands,
            "samples": samples,
            "orders": orders,
            "output_bytes": sizes,
            "sha256": hashes,
            "median_ms": {a: statistics.median(x) for a, x in v.items()},
            "bald_over_mold": paired_ratio(v["mold"], v["bald"], key),
        }
        report["cells"].append(cell)
        (HERE / (name + ".json")).write_text(json.dumps(report, indent=2) + "\n")
        print(key, cell["median_ms"], cell["bald_over_mold"], flush=True)


if __name__ == "__main__":
    main()
