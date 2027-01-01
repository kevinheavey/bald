"""Apply proofs to the selected DEFLATE table builder with private observation."""
from pathlib import Path
import shutil
import subprocess

import inflate_payload_source as payload
import inflate_tables_source as tables
from section_source import once
from shard_release import section

CASE = Path(__file__).with_name("inflate_builder")
MODULE = CASE / "inflate_tables"


def lookup_contract():
    """Share the exact Leaf, Replicas, Terminal, Next, Root and Usable predicates."""
    text = (payload.CASE / "Spec.antt.in").read_text()
    return section(text, "abbrev pub Cell :", "abbrev pub Clean :").rstrip()


def stage(root, src):
    tables.stage(root, src)
    install(root / "inflate_tables")


def explicit(text):
    # Expose stock Rattle's concrete numeric contracts on the two
    # Ord calls. Both methods still resolve to the usize Ord impl.
    text = once(text, "Ord::min(min,", "usize::min(min,")
    text = once(text, "Ord::max(max,", "usize::max(max,")
    return text


def resolution(work, src):
    """Check this spelling against rustc in one disposable source tree."""
    root = work / "resolution"
    tables.files(root, src)
    plain = tables.code(src).split("\n", 2)[2]
    (root / "src/lib.rs").write_text(plain)
    path = root / "src/inflate/inftrees.rs"
    code = path.read_text()

    def emit():
        out = {}
        for opt, checks in (("0", "yes"), ("3", "yes"), ("3", "no")):
            subprocess.run(
                ["rustc", "--crate-name", "inflate_tables", "--crate-type", "lib", "--edition", "2021",
                 "-Copt-level=" + opt, "-Cdebug-assertions=no", "-Coverflow-checks=" + checks,
                 "-Ctarget-cpu=x86-64-v3", "--emit=mir=builder.mir,obj=builder.o", "src/lib.rs"],
                cwd=root, check=True)
            for suffix in ("mir", "o"):
                result = root / ("builder." + suffix)
                out[opt, checks, suffix] = result.read_bytes()
                result.unlink()
        return out

    baseline = emit()
    try:
        path.write_text(explicit(code))
        projected = emit()
    finally:
        path.write_text(code)
    if baseline != projected:
        raise ValueError(("changed Ord resolution", [k for k in baseline if baseline[k] != projected[k]]))
    print("identical table-builder Rust MIR and objects at O0 and O3", flush=True)


def annotate(library):
    file = library / "src/inflate/inftrees.rs"
    text = explicit(file.read_text())
    first = ") -> InflateTable {"
    code = once(text, first, ") -> InflateTable\n" + (MODULE / "Contracts.rt.in").read_text() + "{")
    file.with_suffix(".rt").write_text("#![dialect(Rust)]\n" + code)
    file.unlink()


def install(library):
    annotate(library)
    for folder in ("specs", "proofs"):
        shutil.copytree(MODULE / folder, library / folder)
    spec = library / "specs/Lib.antt"
    spec.write_text(once(spec.read_text(), "-- Decoder lookup contract", lookup_contract()))
