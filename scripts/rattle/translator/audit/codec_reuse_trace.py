"""Check cold builds, reference reads, direct hits, native calls and publication."""
from collections import Counter
import subprocess

from miniz_trace import observe
import volatile_pool
import codec_cache_cases as records
from codec_reuse_cases import ZSTD


SESSION = "cache::bald_relink_reuse::impl-Session::"
OUTPUT = "cache::output::"
CACHE = OUTPUT + "reuse::impl-Cache::cached_"
TARGETS = {
    "pack": OUTPUT + "store::pack",
    "unpack": OUTPUT + "store::unpack",
    "deflate": OUTPUT + "raw_deflate_into",
    "frame": OUTPUT + "compress_frame",
    "native": "zstd_sys::ZSTD_compress2::adapter",
    "buffer": SESSION + "record_owned",
    "publish": SESSION + "keep",
    "zlib": CACHE + "zlib",
    "zstd": CACHE + "zstd",
}


def machine(app):
    sections, symbols = (subprocess.check_output(["objdump", option, app], text=True) for option in ("-h", "-t"))
    names = {line.split()[-1] for line in symbols.splitlines() if ".rattle.text" in line}
    required = {*TARGETS.values(), "memchr::memmem::find", "twox_hash::xxhash3_128::impl-Hasher::oneshot",
                "rayon_core::registry::main_loop"}
    if (required - names or app.with_suffix(".verdict").exists() or not app.with_suffix(".unproved").is_file()):
        raise ValueError(("expected unproved cache client", required - names))
    volatile_pool.check_linked(app.read_bytes(), sections, symbols)


def expected(job, output):
    previous = {}
    for slot, data in job.rows:
        key = output.ids[slot] if isinstance(slot, int) else slot
        if key in previous:
            raise ValueError((job.name, "ambiguous previous record"))
        previous[key] = data
    counts = Counter(["zstd" if job.level == ZSTD else "zlib"])
    for i, src in enumerate(job.pieces):
        counts["publish"] += 1
        key, other = output.ids[2*i:2*i+2]
        if key in previous and job.minimum <= len(previous[key]) <= 2*len(src) + 4096:
            if output.records[2*i] != previous[key]:
                raise ValueError((job.name, "did not retain direct result"))
            continue
        if other in previous:
            counts["unpack"] += 1
            if records.decode(src, previous[other], job.minimum).code == records.OK:
                if output.records[2*i+1] != previous[other]:
                    raise ValueError((job.name, "did not retain referenced result"))
                continue
        counts["pack"] += 1
        counts["buffer"] += int(bool(output.records[2*i]))
        if job.level == ZSTD:
            counts["frame"] += 1
            counts["native"] += int(len(src) >= 128 << 10)
        else:
            counts["deflate"] += 1
    return counts


def trace(work, app, gdb, trials, response):
    queries = b"".join(job.request() for job, _ in trials)
    targets = {name: (symbol, ["$_thread"]) for name, symbol in TARGETS.items()}
    hits, answer = observe(work, app, gdb, queries, targets)
    if answer != response:
        raise ValueError("debugger changed cache output")
    groups = []
    for hit in hits:
        name, worker = hit.split()
        if name in ("zlib", "zstd"):
            groups.append([])
        groups[-1].append((name, worker))
    totals = Counter()
    busiest = 0
    for (job, output), rows in zip(trials, groups, strict=True):
        actual = Counter(name for name, _ in rows)
        wanted = expected(job, output)
        threads = {worker for name, worker in rows if name in ("frame", "deflate")}
        if actual != wanted or len(threads) > job.threads:
            raise ValueError((job.name, actual, wanted, threads))
        busiest = max(busiest, len(threads))
        totals.update(actual)
    if trials[0][0].name.startswith("parallel-") and busiest < 2:
        raise ValueError("missing concurrent encoder workers")
    print("cache trace", trials[0][0].name, dict(totals), "encoder workers", busiest, flush=True)
    return totals
