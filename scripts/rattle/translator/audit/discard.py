"""Compare the translated page planner to Bald on sparse, read-only file mappings."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

from bridge import prepare, verify
from native_release import build as release
from verified import ROOT, WORKSPACE, tree_hash

HERE = ROOT / "audit/discard"
CRATES = ROOT.parents[2] / "crates"
PAGES = CRATES / "bald-memory-advice/src/pages.rs"
DISCARD = CRATES / "bald-input-page-discard/src/lib.rs"


def build(root):
    before = tree_hash(HERE)
    source = PAGES.read_text()
    original = DISCARD.read_text()
    planner = source[source.index("/// Page ranges owned"):source.index("/// Map the pages under")]
    if original.count("if mapped_bytes < 256 << 20 {") != 1:
        raise ValueError("review changed page threshold")
    method = original[original.index("    pub fn discard("):]
    host = root / "host.rs"
    host.write_text((HERE / "host.rs").read_text() + "\nimpl Borrowed<'_> {\n" + method)
    (root / "src").mkdir()
    producer = root / "src/planner.rs"
    producer.write_text(planner)
    header = prepare(HERE, root, release(["bald-input-page-discard"], [
        "bald_input_page_discard", "bald_memory_advice", "bald_execution", "bald_par", "rayon",
        "libc", "memmap2", "tempfile",
    ]), producer)
    (root / "src/main.rt").write_text(header + "mod planner;\nuse planner::input_discard_chunks;\n" +
                                      (HERE / "main.rt").read_text())
    exe = verify(root, "discard_client")
    if tree_hash(HERE) != before or source != PAGES.read_text() or original != DISCARD.read_text():
        raise ValueError("source changed during build")
    return exe


def exercise(root, exe):
    run = subprocess.run(["strace", "-ff", "-qq", "-e", "trace=madvise", "-o", root / "trace", exe],
                         cwd=root, text=True, capture_output=True, timeout=60)
    if run.returncode:
        raise ValueError(run.stdout + run.stderr)
    views = sorted(tuple(map(int, row.split()[1:])) for row in run.stdout.splitlines())
    owners = sorted((int(m), int(i), int(p, 16), int(n)) for m,i,p,n in
                    re.findall(r"^file (\d+) (\d+) (0x\w+) (\d+)$", run.stderr, re.M))
    if len(owners) != 12 or views != owners:
        raise ValueError("changed mappings")
    expected = Counter((int(p, 16), int(n)) for p,n in re.findall(r"^chunk (0x\w+) (\d+)$", run.stderr, re.M))
    if any(n > 32 << 20 or n % 4096 or p % 4096 for p,n in expected):
        raise ValueError("invalid chunk")
    observed = Counter()
    for trace in root.glob("trace.*"):
        calls = re.findall(r"^madvise\((0x\w+), (\d+), MADV_DONTNEED\)\s+= (.+)$", trace.read_text(), re.M)
        for start, length, result in calls:
            p, n = int(start,16), int(length)
            # Rayon stack teardown can advise unrelated memory.
            if any(p < addr + size and addr < p + n for _,_,addr,size in owners):
                if result != "0":
                    raise ValueError(f"failed madvise at {start}")
                observed[p,n] += 1
    if not expected or observed != expected:
        raise ValueError(f"expected {expected}, observed {observed}")
    print(f"{len(views)} mappings, {expected.total()} chunks match Bald and successful MADV_DONTNEED calls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="discard_") as folder:
        root = Path(folder)
        exercise(root, build(root))
