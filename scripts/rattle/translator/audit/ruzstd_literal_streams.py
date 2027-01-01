"""Checked literal streams using the selected readers and Huffman tables."""
from pathlib import Path
import re
import ruzstd_literals_source as src
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_literal_streams")
MODULE = CASE / "ruzstd"


def install(library):
    errors = (library / src.fse.ERRORS).with_suffix(".rt")
    head = "impl From<HuffmanTableError> for DecompressLiteralsError {\n"
    method = "    fn from(val: HuffmanTableError) -> Self {"
    claim = ("    ghost from_gives = { λ value result. "
             "result ≡ types.decoding-errors-DecompressLiteralsError.HuffmanTableError value };\n    #[total]\n")
    errors.write_text(once(errors.read_text(), head + method, head + claim + method))
    path = library / src.DECODE
    original = checked(path, src.CODE)
    code = original
    for group in (MODULE / "Contracts.rt.in").read_text().strip().split("\n\n"):
        name, contract = group.split("\n", 1)
        name = name.removeprefix("// ")
        signature, = re.findall(r"^(?:pub )?fn " + re.escape(name) + r"\(\n[^)]*\).*\{$", code, re.M)
        code = once(code, signature, signature[:-2] + "\n" + contract + "\n{")
    stripped = re.sub(r"\n    total_if .*?^\{", " {", code, flags=re.M | re.S)
    if stripped != original:
        raise ValueError("review literal decoding methods")
    path.with_suffix(".rt").write_text(src.fse.TARGET + code)
    path.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt", "proofs/Invariants.antt"):
        text = (MODULE / name).read_text()
        if text:
            src.fse.reverse.append(library / name, text)
