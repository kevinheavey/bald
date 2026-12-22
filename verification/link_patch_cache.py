"""Supply cached input records before linking. Compare all patch blobs after."""
from pathlib import Path
import struct
import subprocess

from link_history import require
from link_placement import blobs
from link_probe import build_probe

PROBE = Path(__file__).with_name("link_patch_inputs.rs")
CRATES = {"bald_elf_types", "bald_input_cache_fingerprint", "bald_input_fingerprint", "bald_input_types"}


def records(data, *, checked=True):
    result = {}
    for key, row, offset, blob in blobs(data, checked=checked):
        require(key not in result, f"ambiguous cache key {key}")
        result[key] = (row, offset, blob)
    return result


def prepare(work, before, names):
    """Only the new objects and old patch blobs go into the Rust probe."""
    probe = work / "patch-inputs"
    if not probe.exists():
        build_probe(PROBE, probe, CRATES)
    cache = work / "cache-prior"
    data = (before / "cache").read_bytes()
    cache.write_bytes(data)
    entries = records(data)
    changed = []
    frames = []
    for name in names:
        if (work / name).read_bytes() != (before / name).read_bytes():
            changed.append(name)
            row, offset, blob = entries[name.encode()]
            frames.append(struct.pack("<3Q", row, offset, len(blob)) + blob)
    report = subprocess.run([probe, *changed], cwd=work, check=True, timeout=60,
                            input=b"".join(frames), stdout=subprocess.PIPE).stdout
    inputs = work / "fingerprints"
    inputs.write_bytes(report)
    template = work / "cache-template"
    template.unlink(missing_ok=True)
    return ["--cache", cache, inputs, template]


def compare(options, work):
    # A replacement cache may reorder the entries. Compare by object key.
    # The template only updates patch blobs, so its checksums are still old.
    _, prior, _, template = options
    old = records(prior.read_bytes())
    predicted = records(template.read_bytes(), checked=False)
    actual = records((work / "cache").read_bytes())
    require(predicted.keys() == old.keys() == actual.keys(), "different patch cache keys")
    changed = 0
    for key, (_, _, expected) in predicted.items():
        require(actual[key][2] == expected, f"cache patch blob differs for {key}")
        changed += old[key][2] != expected
    return changed


def controls(options, work, reject):
    """One wrong row or stale word must invalidate the whole forecast."""
    _, prior, inputs, _ = options
    raw = inputs.read_bytes()
    trial = work / "test-fingerprints"
    template = work / "test-template"
    cache = work / "test-cache"
    test = ["--cache", cache, trial, template]
    cache.write_bytes(prior.read_bytes())

    def check(report, why):
        trial.write_bytes(report)
        template.unlink(missing_ok=True)
        reject(test, why)
        require(not template.exists(), f"wrote a cache template despite {why}")

    for field, why in [(0, "wrong cached object"), (5, "changed object shape"),
                       (9, "wrong cached section record"), (11, "wrong cached hash offset"),
                       (14, "wrong cached placement")]:
        bad = bytearray(raw)
        bad[8*field] ^= 1
        check(bad, why)
    check(raw[:-1], "truncated fingerprint data")
    check(raw + b"x", "extra fingerprint data")

    _, base, _, _, _, _, count = struct.unpack_from("<7Q", raw)
    pos = 56
    for _ in range(count):
        fields = struct.unpack_from("<16Q", raw, pos)
        if fields[6] and fields[13] and (fields[0] == 8 or fields[2] != fields[9]):
            bad = bytearray(raw)
            if fields[0] == 8:
                # Change whether the section may use the gap path.
                bad[pos+11*8] ^= 1
            else:
                # Claim a hit although the current bytes differ.
                struct.pack_into("<Q", bad, pos+9*8, fields[2])
            check(bad, "different cached comparisons")
            break
        pos += 128 + fields[15]*16
    else:
        raise ValueError("missing changed section")

    # Exercise the Lean cache reader directly, independently of checksums.
    bad = bytearray(prior.read_bytes())
    bad[base+112] |= 24
    cache.write_bytes(bad)
    check(raw, "conflicting cache modes")


def wrong_successor(options, work):
    """A changed byte in an untouched record is visible to the check."""
    _, prior, inputs, template = options
    raw = template.read_bytes()
    _, offset, _ = records(raw, checked=False)[b"entry.o"]
    damaged = bytearray(raw)
    damaged[offset+8] ^= 1
    path = work / "test-template"
    path.write_bytes(damaged)
    try:
        compare(["--cache", prior, inputs, path], work)
    except ValueError as error:
        if "cache patch blob differs" in str(error):
            return
        raise
    raise ValueError("accepted wrong successor cache")
