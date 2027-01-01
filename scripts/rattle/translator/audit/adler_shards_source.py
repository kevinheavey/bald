"""Use the original combine function and the full result decision in sharded_zlib."""
from pathlib import Path
import re
import shutil

import adler_combine
import adler_vector_source as vector
from measure import digest
from section_source import once
from shard_release import FILES, REPO

CASE = Path(__file__).with_name("adler_shards")
KERNEL = "adler::packed::adler32_avx2_help"
PUBLIC = "zlib_rs::adler32::adler32"
COMBINE = "zlib_rs::adler32::adler32_combine"


def original():
    path = REPO / "crates/bald-input-decompress/src/lib.rs"
    if digest(path) != FILES["input-decompress"]:
        raise ValueError("review the checksum fold")
    source = path.read_text()
    definition, = [s for s in source.splitlines() if s.startswith("const SHARD:")]
    start = source.index("    let sum = sums?", source.index("fn sharded_zlib("))
    decision = source[start:source.index("\n}", start) + 2]
    if (definition != "const SHARD: usize = 256 << 10;" or decision.count(COMBINE) != 1
            or source.count("(written == out.len()).then(|| " + PUBLIC + "(1, out))") != 1):
        raise ValueError("review the independent pieces")
    return definition, decision


def functions(strict):
    definition, decision = original()
    template = (CASE / "client.rt.in").read_text()
    if strict:
        # Use the exact declaration from the separate combination proof.
        decision = once(decision, COMBINE, "adler32_combine")
    else:
        template, changed = re.subn(r"^#\[total\]\n(pub fn [^\n]+)\n    ensures .*?\n\{",
                                    r"\1 {", template, flags=re.M | re.S)
        if changed != 2 or "ensures" in template:
            raise ValueError("review the two contracted functions")
        template = once(template, KERNEL, PUBLIC)
    return once(once(template, "SHARD_DEFINITION", definition), "SHARD_DECISION", decision)


def reference():
    return ("mod combine {\n" + functions(False) + "}\n" + (CASE / "client.rs").read_text()).encode()


def stage(root, src, label):
    vector.stage_library(root, src, label)
    folder = root / "combine"
    for name in ("src", "specs", "proofs"):
        (folder / name).mkdir(parents=True)
    target = folder / "src/lib.rt"
    base = adler_combine.contracted(src)
    target.write_text(once(base, "#![dialect(Rust)]",
                           "#![dialect(Rust)]\nghost { use Rattle.core.specs as basics };")
                      + "\n" + functions(True))
    proofs = vector.merge((adler_combine.CASE / "Lib.antt").read_text(), "Segments",
                          CASE / "Join.antt", CASE / "Fold.antt", CASE / "Checked.antt")
    (folder / "proofs/Lib.antt").write_text(proofs)
    shutil.copyfile(CASE / "Invariants.antt", folder / "proofs/Invariants.antt")
    shutil.copyfile(CASE / "Specification.antt", folder / "specs/Lib.antt")
    (folder / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="combine", crate_edition="2021", const_eval=True, debug_assertions=False, '
        f'deps=["//library/std", "//{root.name}/adler"], visibility=["//visibility:public"])\n')
    app = root / "shardcheck"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "client.rs", app / "src/main.rs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="shardcheck", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps=["//library/std", "//{root.name}/combine"])\n')
    return target
