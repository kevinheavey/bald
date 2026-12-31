"""Exercise native Bald reservations and Rayon workers from a Rattle client."""
from collections import Counter
import re
from pathlib import Path
import subprocess
import tempfile

from bridge import prepare, verify, refuse_drift
from native_release import build as release
from verified import ROOT, WORKSPACE, tree_hash

CASES = ROOT / "audit/arenas"


def build(root):
    before = tree_hash(CASES)
    (root / "src").mkdir()
    header = prepare(CASES, root, release(["bald-memory-advice"], ["bald_memory_advice", "bald_par", "rayon"]))
    (root / "src/main.rt").write_text(header + (CASES / "main.rt").read_text())
    binary = verify(root, "arena_client")
    if tree_hash(CASES) != before:
        raise ValueError("fixture changed")
    return binary


def exercise(binary, root):
    trace = root / "trace"
    result = subprocess.run(["strace", "-ff", "-qq", "-e", "trace=mmap,munmap", "-o", trace, binary],
                            cwd=root, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    owners = [(int(i), int(ptr, 16)) for i, ptr in re.findall(r"^arena (\d+) (0x\w+)$", result.stderr, re.M)]
    views = [(int(i), int(ptr)) for i, ptr in re.findall(r"^view (\d+) (\d+)$", result.stdout, re.M)]
    if views != owners or [i for i, _ in views] != [i for n in [1, 2, 4] for _ in range(3) for i in range(n)]:
        raise ValueError(f"owner/view mismatch {owners} {views}")
    size = 2 << 20
    expected = Counter((addr, size) for _, addr in views)
    # Separate per-thread traces avoid split lines for concurrent syscalls.
    allocations = Counter()
    releases = Counter()
    worker_counts = []
    for file in sorted(root.glob("trace.*")):
        text = file.read_text()
        maps = re.findall(r"^mmap\(NULL, 4194304, PROT_READ\|PROT_WRITE, MAP_PRIVATE\|MAP_ANONYMOUS\|MAP_NORESERVE, -1, 0\)\s+= (0x[0-9a-f]+)$", text, re.M)
        if maps:
            worker_counts.append(len(maps))
        for ptr in maps:
            base = int(ptr, 16)
            aligned = (base + size - 1) // size * size
            prefix = aligned - base
            allocations[aligned] += 1
            if prefix:
                expected[base, prefix] += 1
            expected[aligned + size, size - prefix] += 1
        for ptr, length in re.findall(r"^munmap\((0x[0-9a-f]+), (\d+)\)\s+= 0$", text, re.M):
            releases[int(ptr, 16), int(length)] += 1
    if worker_counts != [3] * 7 or allocations != Counter(p for _, p in views):
        raise ValueError(f"worker mappings differ {worker_counts} {allocations}")
    if any(releases[key] != n for key, n in expected.items()):
        raise ValueError(f"unmatched prefix, suffix or arena release {expected} {releases}")
    print("21 worker arenas, 42 MiB checked at original addresses, matching releases")


def reject_stale_views(root):
    prelude, _ = (root / "src/main.rt").read_text().split("fn main()")
    for action, error in [
        ("fill(&mut pool, 20);", "this is mutably borrowed while it is already borrowed"),
        ("drop(pool);", "this is moved while it is borrowed"),
    ]:
        src = prelude + """fn main() {
    let mut pool = create(1);
    fill(&mut pool, 10);
    let data = page(&pool, 0);
    """ + action + """
    assert_eq!(data[0], 10);
}
"""
        at = src.splitlines().index("    " + action) + 1
        (root / "src/main.rt").write_text(src)
        result = subprocess.run(["bazel", "build", "--jobs=2", f"//{root.name}:arena_client"],
                                cwd=WORKSPACE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if (not result.returncode or f"{root.name}/src/main.rt:{at}:" not in result.stdout
                or set(re.findall("^error: (.*)$", result.stdout, re.M)) != {error}):
            raise ValueError("unexpected lifetime check\n" + result.stdout)
        print("rejected", action, "while retaining a view")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="arena_", dir=WORKSPACE) as tmp:
        root = Path(tmp)
        exercise(build(root), root)
        refuse_drift(root)
        reject_stale_views(root)
