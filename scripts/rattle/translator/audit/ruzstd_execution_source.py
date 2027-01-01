"""Assemble the actual sequence executor with the checked window and hash."""
from pathlib import Path
import shutil

import ruzstd_history_source as history
import ruzstd_fse_source as fse
import ruzstd_strict as strict
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_execution")
MODULE = CASE / "ruzstd"
EXECUTION = "a40d629b470fc66242c73c76f8d146fb5e38ca8aa3c029c00cd26963fe604378"


def observe(src, *, indexed=False, verified=False):
    """Append accessors to private copies. Neither decoder nor tests change."""
    suffix = ".rt" if verified else ".rs"
    folder = src / "decoding"
    ring = CASE / "checked.rs" if indexed else history.CASE / "raw.rs"
    for path, extra in [
            (src / "lib.rs", "pub use crate::decoding::decode_buffer::run_sections;\n"),
            (folder / ("ringbuffer" + suffix), ring.read_text()),
            (folder / ("decode_buffer" + suffix), (CASE / "exercise.rs").read_text())]:
        with path.open("a") as out:
            out.write("\n" + extra)


def controls(work, original, generated, *, observer=observe):
    src = work / "indexed/src"
    shutil.copytree(generated / "src", src)
    for name, text in zip(("ringbuffer", "decode_buffer"), strict.project(src / "decoding"), strict=True):
        (src / ("decoding/" + name + ".rs")).write_text(text)
    observer(src, indexed=True)
    roots = {}
    for name, pkg, extra in [("rust_original", original, "Readme.md"), ("rust_staged", generated, "BUILD.bazel")]:
        root = work / name / "ruzstd"
        shutil.copytree(pkg / "src", root / "src")
        shutil.copyfile(pkg / extra, root / extra)
        observer(root / "src")
        roots[name] = root
    roots["rust_indexed"] = src.parent
    return roots


def install(library):
    """Use the same executable bodies, including dictionary-aware copies."""
    errors = library / fse.ERRORS
    if errors.exists():
        checked(errors, fse.ERROR_DIGEST)
        fse.propagation(errors)
    errors = errors.with_suffix(".rt")
    method = "    fn from(val: DecodeBufferError) -> Self {"
    claim = ("    ghost from_gives = { λ value result. "
             "result ≡ types.decoding-errors-ExecuteSequencesError.DecodebufferError value };\n    #[total]\n")
    errors.write_text(once(errors.read_text(), method, claim + method))

    path = errors.with_name("sequence_execution.rs")
    path.with_suffix(".rt").write_text(fse.annotate(checked(path, EXECUTION), MODULE))
    path.unlink()
    buffer = path.with_name("decode_buffer.rt")
    text = buffer.read_text()
    for item in (MODULE / "Buffer.rt.in").read_text().strip().split("\n\n"):
        key, contract = item.split("\n", 1)
        sig, = [line for line in text.splitlines() if line.startswith("    pub fn " + key[3:] + "(")]
        if not sig.endswith(" {"):
            raise ValueError("review buffer signature")
        text = once(text, sig, sig[:-2] + "\n" + contract + "\n    {")
    buffer.write_text(text)
    for name in ("specs/Lib.antt", "proofs/Lib.antt", "proofs/Invariants.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())
