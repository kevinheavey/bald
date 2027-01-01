"""Price call boundaries using Bald's real PDB shard loop.

All variants keep the 16/8/4 lookahead schedule and the slot operations.
One uses an opaque Rust batch with only a byte-slice input at the ABI.
It is a measurement of a research alternative, never a translation rule.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from measure import measure
from native_release import compiler
from parallel_write import selected_units
import prefetch
import prefetch_batch
from verified import WORKSPACE

ROOT = prefetch.SOURCE.parents[2]
CALL = """
unsafe extern "C" {
    fn bald_hash_batch(data:*const u8, bytes:usize, repeats:usize) -> usize;
}

fn batch(data:&[u8], repeats:usize) -> usize {
    // SAFETY: lend the complete backing allocation until the return.
    unsafe { bald_hash_batch(data.as_ptr(), data.len(), repeats) }
}
"""
EXPORT = """
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_hash_batch(data:*const u8, bytes:usize, repeats:usize) -> usize {
    // SAFETY: the input slice outlives the synchronous batch. No view
    // of its data, including a hash table reference, survives this call.
    batch(unsafe { std::slice::from_raw_parts(data, bytes) }, repeats)
}
"""


def sources():
    table = (ROOT / "bald-hash-slots/src/bytes.rs").read_text()
    pdb = (ROOT / "bald-pdb-index/src/index.rs").read_text()
    shard = pdb[pdb.index("            let mut seen = Slots::with_capacity(order.len());",
                          pdb.index("pub fn first_occurrences(")):]
    shard = shard[:shard.index("\n        });")]
    worker = prefetch.SOURCE.read_text()
    read = worker[worker.index("#[inline(always)]\npub fn prefetch_read<T:"):worker.index("\nconst PARALLEL_APPEND:")]
    for part, signature in [
        (shard, "968a850ac2d6c483c3ef718ad120c2d1664eaf5e13cbe79e6d9e5cb28dc2b724"),
        (read, "e056300fd1426cd5e8488518d6c93c6a8f811991e7f44fd0e40e5211dfbe8538"),
        (table, "9fb7935a28c30f11e7e84a73fabd16a3caeaab55375b1276e073b52ed0938f5c"),
    ]:
        if sha256(part.encode()).hexdigest() != signature:
            raise ValueError("review the changed PDB shard or prefetch API")
    model = (prefetch.ASSETS / "hash.rs.in").read_text().replace("    /*PRODUCTION*/", shard)
    main = (prefetch.ASSETS / "hash_main.rs.in").read_text()
    original = "use bald_hash_slots::bytes::{Slots, prefetch_ahead};\n" + model
    hint = prefetch.sources()["call"].split("/// Hint at")[0]
    wrapper = "mod bytes {\n" + table + "\n}\nuse bytes::{Slots, prefetch_ahead};\n" + model
    each = hint + read + wrapper.replace("use bald_parallel_write::prefetch_read;", "use super::prefetch_read;")
    ahead = wrapper.replace("#[inline(always)]\npub fn prefetch_ahead", "#[inline(never)]\npub fn prefetch_ahead")
    return dict(inline=original, each=each, ahead=ahead), main


def compile_variants(root, libdir):
    expected = selected_units({"hash": "bald_hash_slots"})["hash"]
    args = compiler(["bald-hash-slots"], ["bald_parallel_write", "bald_hash_slots"], expected=expected)
    args += ["-Cpanic=abort", "--crate-name=shard_trial"]
    variants, main = sources()
    programs = {}
    for name, src in variants.items():
        binary = root / name
        subprocess.run([*args, "-", "-o", binary], input=(src + main).encode(), check=True)
        programs[name] = binary
    lib = libdir / "libwalk.a"
    # A standalone Rust archive and its foreign client cannot both
    # package an LTO copy of std. Use one non-LTO archive for both
    # callers. Inspect their linked loops before comparing timings.
    args.remove("-Clto=thin")
    subprocess.run([*args, "--crate-type=staticlib", "-", "-o", lib],
                   input=(variants["inline"] + EXPORT).encode(), check=True)
    programs["batch"] = root / "caller"
    subprocess.run(["rustc", "--edition=2024", "-O", "-Cpanic=abort", "-Ccodegen-units=1", "--crate-name=caller",
                    "-", "-o", programs["batch"], "-Lnative=" + str(libdir), "-lstatic=walk"],
                   input=(CALL + main).encode(), check=True)
    if (variants, main) != sources() or selected_units({"hash": "bald_hash_slots"})["hash"] != expected:
        raise ValueError("hash measurement inputs changed")
    return programs, CALL + main


def inspect(path, mode):
    _, batch = prefetch.instructions(path, "shard_trial::batch")
    addr, walk = prefetch.instructions(path, "shard_trial::shard")
    if not any(prefetch.branches(op, "shard_trial::shard") for op in batch):
        raise ValueError("missing shard in the batch")
    target = "shard_trial::bytes::prefetch_ahead"
    calls = [i for i, op in enumerate(walk) if prefetch.branches(op, target)]
    if mode == "ahead":
        if len(calls) != 1 or any(op.startswith("prefetch") for op in walk):
            raise ValueError("expected a single lookahead call")
        _, schedule = prefetch.instructions(path, target)
    else:
        if calls:
            raise ValueError("unexpected outlined lookahead")
        schedule = walk
    hint = "shard_trial::prefetch_t0"
    per_call = [i for i, op in enumerate(schedule) if prefetch.branches(op, hint)]
    inline = [i for i, op in enumerate(schedule) if op.startswith("prefetch")]
    if mode == "each":
        if inline or len(per_call) != 4 or prefetch.instructions(path, hint)[1] != ["prefetcht0 (%rdi)", "ret"]:
            raise ValueError("missing per-hint calls")
    elif (per_call or len(inline) != 4 or inline[2] != inline[1] + 1
          or any(not schedule[i].startswith("prefetcht0 (") for i in inline)):
        raise ValueError("wrong inline prefetch schedule")
    a, b, c, d = inline or per_call
    starts = []
    for distance, lo, hi in [(16, max(a - 12, 0), a), (8, a, b), (4, c, d)]:
        ix, = [j for j in range(lo, hi) if re.fullmatch(
            rf"mov {distance*4:#x}\(%\w+,%\w+,4\),%\w+", schedule[j])]
        starts.append(ix)
    if (not any(op.startswith("cmpl $0xffffffff,") for op in schedule[starts[-1]:d])
            or not all(any(op.startswith("imul ") for op in schedule[lo:hi])
                       for lo, hi in [(starts[1], b), (starts[2], d)])):
        raise ValueError("missing resident-owner guard or slot addressing")
    first, last = (calls[0], calls[0]) if calls else (a, d)
    if not any(int(m[1], 16) <= addr[first] for op in walk[last+1:]
               if (m := re.match(r"j\w+ ([a-f0-9]+) <shard_trial::shard\+", op))):
        raise ValueError("prefetches outside the shard loop")
    if mode in ("batch", "mixed"):
        prefetch_batch.check_reference(path, "bald_hash_batch")
        _, entry = prefetch.instructions(path, "bald_hash_batch")
        if len(entry) != 1 or not prefetch.branches(entry[0], "shard_trial::batch"):
            raise ValueError("expected one batch forwarding jump")
    print(mode, len(per_call), "per-hint calls,", len(calls), "schedule calls,", len(inline), "inlined hints",
          flush=True)
    return [re.sub(r"[a-f0-9]+ <shard_trial", "<shard_trial", op) for op in schedule[starts[0]:d+1]]


def trials(programs):
    loops = {key: inspect(image, key) for key, image in programs.items()}
    if "mixed" in programs and loops["mixed"] != loops["batch"]:
        raise ValueError("changed Rust loop in Rattle executable")
    for negative in ("each", "ahead"):
        try:
            inspect(programs[negative], "inline")
        except ValueError:
            pass
        else:
            raise ValueError("an out-of-line hint passed the inline control")
    for n in [1024, 65536]:
        output = f"owners {(n - 2) * (1 << 21)}\n".encode()
        measure(programs, output, args=[str(n)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-only", action="store_true")
    opts = parser.parse_args()
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(dir=None if opts.native_only else WORKSPACE, prefix="pdb_hint_") as trial):
        images, client = compile_variants(Path(temp), Path(trial))
        if not opts.native_only:
            images["mixed"] = prefetch_batch.rattle_client(Path(trial), client)
        trials(images)
