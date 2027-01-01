"""Strict miniz, Bald deflate_piece and checked collection of ordered Adler checksums."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from codec_verdict import compare, verify_pair
import compression
from measure import digest
import miniz_cases as cases
import miniz_library as library
import miniz_source as source
import miniz_trace
from verified import WORKSPACE, tree_hash
import zlib_release as release


def mutations(root):
    client = "combine/src/lib.rt"
    proof = (root / "combine/proofs/Lib.antt").read_text()
    marker = "let folded = complete (λ f a it n g step. grind) bytes start k.fold-sum.ensures.value in\n    grind"
    if proof.count(marker) != 1:
        raise ValueError("review the ordered trailer proof")
    end = proof[:proof.index(marker)].count("\n") + 2
    copies = "miniz_oxide/src/inflate/matched.rt"
    # Require the equality for the repeated byte (or the final copied
    # byte) to be the failed obligation, in the library and its tests.
    proof_lines = (root / "miniz_oxide/proofs/Lib.antt").read_text().splitlines()

    def failing(fragment):
        line, = (i for i, text in enumerate(proof_lines, 1) if text.strip() == fragment)
        return f"/miniz_oxide/proofs/Lib.antt:{line}:"

    return [
        (client, "adler32_avx2_help(1, out)", "adler32_avx2_help(2, out)", "goal returns-clause-sum"),
        (client, "if used == 0 {", "if used == 1 {", "goal returns-clause-empty"),
        (client, "sums.push(sum);", "sums.push(sum ^ 1);", "grind only (earlier, k.push.ensures.value,"),
        (client, "sum == u32::from_be_bytes", "sum != u32::from_be_bytes", f"/combine/proofs/Lib.antt:{end}:"),
        ("miniz_oxide/src/inflate/triple.rt", "data[pos + 2] = data[c];", "data[pos + 2] = data[b];",
         "inflate-triple-triple-returns-clause-copied k ok = grind"),
        (copies, "out_slice[out_pos..end].fill(init);", "out_slice[out_pos..end].fill(0);",
         failing("λ j lt. grind (lengths, elements, equal_copies, get_elem?-eq-get_or)))")),
        (copies, "copy_within(source_pos..=source_pos + 3, out_pos)",
         "copy_within(source_pos..=source_pos + 2, out_pos)",
         failing("λ j lt. grind (lengths, elements, seq.3 j)))")),
        (copies, "out_slice[out_pos + 3] = out_slice[(source_pos + 3)",
         "out_slice[out_pos + 3] = out_slice[(source_pos + 2)",
         failing("λ j lt. grind (lengths, elements, seq.3 j, get_elem?-eq-get_or)))")),
        (copies, "1 => out_slice[out_pos] = out_slice[source_pos & out_buf_size_mask],",
         "1 => out_slice[out_pos] = out_slice[source_pos & out_buf_size_mask] ^ 1,",
         failing("λ j lt. grind (lengths, elements, seq.3 j, get_elem?-eq-get_or))")),
        (copies, "&from_slice[source_pos..source_pos + match_len]", "&from_slice[..match_len]",
         failing("λ j lt. grind (lengths, elements, equal_copies))")),
    ]


def baseline(items, data):
    compression.validate(items, data)
    return {"records": len(items)}


def exercise(programs):
    for name, fixtures, check in [("deflate", compression.cases, baseline), ("progress", cases.traces, cases.validate),
                                  ("collected", cases.joined, cases.decisions)]:
        items = list(fixtures())
        requests = b"".join(item.request() for item in items)
        compare(programs, name, requests, lambda data: check(items, data), len(items))


def run(miniz, zlib, gdb=None):
    labels, expected, code = compression.inputs(miniz)
    checksum, control = release.inputs(zlib)
    library.raw_proof(labels)
    assets = [source.CASE, source.shards.CASE, source.vector.CASE, source.assembly.CASE, source.adler_combine.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="miniz_proof_") as strict,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="miniz_raw_") as guest):
        work, root, raw = map(Path, (tmp, strict, guest))
        client = source.reference(code)
        (raw / "driver.rs").write_bytes(client)
        upstream, staged = compression.controls(work, labels, expected, client, control)
        src = source.stage(root, labels)
        tests = library.rust_tests(work, src, expected)
        folder = work / "checked"
        folder.mkdir()
        projected = library.client(folder, src, expected, client)
        programs = dict(cargo=upstream, staged=staged, projected=projected)
        programs["raw"] = release.runtime(raw, "miniz", client, [labels["miniz_oxide"], labels["rt_buf"], checksum],
                                           [checksum, labels["rt_buf"]])
        source.annotate(src)
        source.proof_client(root, code, checksum)
        stamp = tree_hash(root), tree_hash(raw)
        programs["strict"], harness = verify_pair(root, "piece", "miniz_oxide", miniz_trace.machine, mutations(root))
        hashes = {name: digest(path) for name, path in programs.items()}
        print(json.dumps(dict(binaries=hashes, client=sha256(client).hexdigest()), sort_keys=True), flush=True)
        library.upstream(tests, harness)
        exercise(programs)
        if gdb:
            miniz_trace.run(work, programs["strict"], gdb)
        if (stamp != (tree_hash(root), tree_hash(raw)) or before != [tree_hash(p) for p in assets]
                or hashes != {name: digest(path) for name, path in programs.items()}
                or source.reference(code) != client or compression.inputs(miniz) != (labels, expected, code)
                or release.inputs(zlib) != (checksum, control)):
            raise ValueError("changed miniz comparison inputs")
    print("matched Cargo, staged Rust, projected Rust, raw Rattle and checked Rattle twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("miniz", type=Path, help="release miniz_oxide probe")
    parser.add_argument("zlib", type=Path, help="release zlib_rs reach or zlib-rs 0.6.9 probe")
    parser.add_argument("--gdb", type=Path, help="also check exact copy paths and vector groups")
    args = parser.parse_args()
    run(args.miniz.resolve(strict=True), args.zlib.resolve(strict=True), args.gdb)
