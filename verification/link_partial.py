"""Exercise real short cache writes and successful reopens on Linux."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import resource
import signal
import struct
import subprocess
import tempfile

from link_history import History, audit, provider, require
from link_probe import build_probe

HERE = Path(__file__).resolve().parent
NAMES = {
    "bald_env", "bald_fast_relink_commit", "bald_fast_relink_plan", "bald_input_cache_format",
    "bald_input_cache_io", "bald_input_cache_state", "bald_input_cache_store", "bald_input_storage",
    "bald_output_stat", "bald_par", "bald_bumpalloc", "bald_native_process", "bald_elf_frontend",
}


def trial(directory, cold, probe, action, limit):
    h = History(directory, probe, None)
    provider(directory, "left", "strong", 7)
    args = ["left.o"]
    seed = h.invoke(args, True)
    require(seed.returncode == 0, seed.stderr)
    audit(h.out, 7)
    expected = h.out.read_bytes()
    require(expected == cold, "seed differs from standalone production linker")
    if action == "restored":
        # Install the same validated bytes on a distinct inode.
        copy = directory / "restored"
        copy.write_bytes(expected)
        copy.chmod(0o700)
        copy.replace(h.out)
    cache = directory / "cache"
    prior = cache.read_bytes()
    (directory / "before").write_bytes(prior)

    def bound():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))

    result = subprocess.run([probe, action], cwd=directory, capture_output=True, text=True, timeout=15,
                            preexec_fn=bound, env=dict(os.environ, RAYON_NUM_THREADS="1"))
    require(result.returncode == 0, f"{action} {limit}: {result.stderr}")
    ok, strict, rename, matches, *request = map(int, result.stdout.split())
    current = cache.read_bytes()
    (directory / "after").write_bytes(current)
    (directory / "request").write_bytes(bytes(request))
    stat = h.out.stat()
    metadata = struct.pack("<5Q", stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns, stat.st_ino, stat.st_dev)
    (directory / "stat").write_bytes(metadata)
    require(h.out.read_bytes() == expected, "cache bookkeeping changed executable bytes")
    fields = (32, 112)
    original = tuple(struct.unpack_from("<Q", prior, i)[0] for i in fields)
    require(all(original), "seed missing a command key")
    require((strict, rename) == tuple(struct.unpack_from("<Q", current, i)[0] for i in fields),
            "reopened keys disagree with file")
    if action == "keys" and limit == 112:
        require((strict, rename) == (0, original[1]), "expected a surviving rename-only key")
    recovery = h.invoke(args, True)
    require(recovery.returncode == 0, recovery.stderr)
    fast = re.findall(r"bald: (null|patch|replace)-link:", recovery.stderr)
    if not fast:
        require(re.search(r"bald:\s+write:", recovery.stderr), recovery.stderr)
    else:
        require(fast == ["null"], recovery.stderr)
    if not (strict or rename) or (action == "disown" and limit >= 128):
        require(not fast, "a completely withdrawn marker still hit")
    require(h.out.read_bytes() == expected, "wrong recovery bytes")
    audit(h.out, 7)
    again = h.invoke(args, True)
    require(again.returncode == 0 and "bald: null-link:" in again.stderr, again.stderr)
    require(h.out.read_bytes() == expected, "changed on second retry")
    return f"{directory} {action} {limit} {ok} {matches}", bool(fast)


def check(root, linker, probe):
    cold = History(root / "cold", linker, None)
    provider(cold.work, "left", "strong", 7)
    run = cold.invoke(["left.o"], True)
    require(run.returncode == 0, run.stderr)
    reference = cold.out.read_bytes()
    records = []
    counts = Counter()
    for action, offset, width in [("keys", 32, 8), ("keys", 112, 8), ("disown", 120, 80),
                                  ("times", 128, 16), ("restored", 120, 80)]:
        for limit in range(offset, offset + width + 1):
            directory = root / f"{action}-{limit}"
            record, fast = trial(directory, reference, probe, action, limit)
            records.append(record)
            counts[action, fast] += 1
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkPartialReplay.lean"],
                   input="\n".join(records) + "\n", text=True, check=True)
    nulls = sum(n for (_, fast), n in counts.items() if fast)
    print(f"Retried {len(records)} links ({nulls} null, {len(records)-nulls} full), all followed by null hits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        root = Path(d).resolve()
        probe = root / "probe"
        build_probe(HERE / "link_partial_probe.rs", probe, NAMES)
        check(root, args.linker.resolve(strict=True), probe)


if __name__ == "__main__":
    main()
