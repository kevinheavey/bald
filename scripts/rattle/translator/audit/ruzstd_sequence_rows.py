"""Sequence lookup rules on the original optimized decoding module."""
from pathlib import Path

import ruzstd_sequences_source as source
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_sequence_rows")
MODULE = CASE / "ruzstd"


def install(library, *, activate=False):
    if activate:
        # The focused sequence program does not include Huffman.
        # Select the same already-active branch of the logging macro.
        lib = library / "src/lib.rs"
        guard = '        #[cfg(feature = "std")]\n'
        printer = '        if crate::VERBOSE {'
        lib.write_text(once(lib.read_text(), guard + printer, printer))
    path = library / source.DECODE
    original = checked(path, source.CODE)
    printer = "    for idx in 0..table.decode.len() {"
    active = once(original, '    #[cfg(feature = "std")]\n' + printer, printer)
    code = source.fse.annotate(active, MODULE)
    path.with_suffix(".rt").write_text(code)
    path.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt", "proofs/Invariants.antt"):
        text = (MODULE / name).read_text()
        if text:
            source.fse.reverse.append(library / name, text)
