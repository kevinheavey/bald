"""Recheck historical exclusions numerically using their frozen invocations."""

import gzip, importlib.util, json, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / "scripts"))
from elf_exports import dynamic_exports

spec = importlib.util.spec_from_file_location(
    "captured", REPO / "scripts/bench-captured-apps.py"
)
bench = importlib.util.module_from_spec(spec)
sys.modules["captured"] = bench
spec.loader.exec_module(bench)
rows = json.load(
    gzip.open(
        REPO
        / "scripts/results/latest-linkers-captured-2026-09-19/export-audit-with-mold.json.gz",
        "rt",
    )
)
root = Path("/tmp/bald-gap-diagnosis/audit")
root.mkdir(exist_ok=True)
linkers = {
    "gnu": "/usr/bin/ld",
    "bald": "/home/user/reference/bald-captured-apps/linkers/article-improvements-20260920/bald-pgo-final",
    "mold": "/home/user/reference/bald-captured-apps/linkers/latest-20260919-captured/mold/ld",
    "wild": "/home/user/reference/bald-captured-apps/linkers/latest-20260919-captured/wild/ld",
}
results = []
for row in rows:
    if row["project_id"] not in ["nmap", "valkey"]:
        continue
    item = {
        "project_id": row["project_id"],
        "lto_stratum": row["lto_stratum"],
        "arms": {},
    }
    for arm, binary in linkers.items():
        folder = root / arm
        folder.mkdir(exist_ok=True)
        if not (folder / "ld").exists():
            (folder / "ld").symlink_to(binary)
        out = root / "output"
        out.unlink(missing_ok=True)
        inv = bench.cached_invocation(
            row["arms"]["gnu"]["invocation"], driver=folder, output=out
        )
        r = subprocess.run(
            inv["command"] + ([] if arm == "gnu" else ["--no-fork"]),
            cwd=inv["cwd"],
            env=inv["environment"],
            capture_output=True,
            text=True,
            timeout=300,
        )
        item["arms"][arm] = {
            "exit_code": r.returncode,
            "stderr": r.stderr[-4000:],
            "exports": sorted(dynamic_exports(out)) if r.returncode == 0 else [],
        }
        out.unlink(missing_ok=True)
    assert item["arms"]["gnu"]["exit_code"] == 0, item["arms"]["gnu"]["stderr"]
    for arm in ["bald", "mold", "wild"]:
        item["arms"][arm]["missing_application_exports"] = (
            sorted(
                set(item["arms"]["gnu"]["exports"])
                - set(item["arms"][arm]["exports"])
                - {"_end", "_edata", "__bss_start"}
            )
            if item["arms"][arm]["exit_code"] == 0
            else None
        )
    results.append(item)
    (HERE / "exclusion-reaudit.json").write_text(json.dumps(results, indent=2) + "\n")
    print(
        item["project_id"],
        item["lto_stratum"],
        {
            a: (v["exit_code"], v.get("missing_application_exports"))
            for a, v in item["arms"].items()
        },
        flush=True,
    )
