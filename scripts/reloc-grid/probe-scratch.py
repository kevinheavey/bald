"""Measure identical grid cases on both scratch filesystems of the same CI runner."""
import json
import os
import resource
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import grid

shard = os.environ["GRID_SHARD"]
arch = os.environ["GRID_ARCHES"]
root = Path(grid.config.WORK) / arch
catalog = grid.cells_module(arch).enumerate_cells()
if shard == "sparc-text":
    catalog = [c for c in catalog if c["place"] == "text"]
cases = [c for block in range(40)
         for c in catalog[len(catalog) * block // 40:len(catalog) * block // 40 + 10]]
assert len({c["id"] for c in cases}) == 400
laps = []
previous = None
grid.snapshot_bald()
try:
    subprocess.run(["umount", root], check=True)
    for fs in ["disk", "tmpfs", "tmpfs", "disk", "tmpfs", "disk", "disk", "tmpfs"]:
        if fs == "tmpfs":
            subprocess.run(["mount", "-t", "tmpfs", "-o", "nosuid,nodev", "tmpfs", root], check=True)
        try:
            ctx = grid.Ctx(arch)
            ctx.build_common()
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.monotonic()
            with ThreadPoolExecutor(os.cpu_count()) as pool:
                rows = list(pool.map(ctx.do_cell, cases))
            elapsed = time.monotonic() - start
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
        finally:
            if fs == "tmpfs":
                subprocess.run(["umount", root], check=True)
        checks = [[r.get(k) for k in ("id", "expected", "shape", "shape_verdict")] for r in rows]
        if previous is not None:
            assert previous == checks
        previous = checks
        lap = dict(fs=fs, seconds=elapsed, cpu=(after.ru_utime-before.ru_utime)+(after.ru_stime-before.ru_stime))
        laps.append(lap)
        print(f"{arch} {fs} {len(rows)} cases {elapsed:.2f}s", flush=True)
finally:
    grid.release_snapshot()
out = Path(grid.RESULTS)
out.mkdir(exist_ok=True)
(out / "perf.json").write_text(json.dumps(laps))
