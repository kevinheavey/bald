"""Selected Huffman tables, readers and FSE in the upstream module hierarchy."""
from pathlib import Path

import ruzstd_fse_source as fse
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_huffman")
MODULE = CASE / "ruzstd"
FILE = "src/huff0/huff0_decoder.rs"
DIGEST = "7f13a53fc1659bcca2e59d21531485be6c0f0642d7e4e3c3d03b0f791d35a1a0"
LIB_DIGEST = "f1020baed7b35d247cc2d003badbb3e15b482d30762d1cb22198920e663ae748"
# The translator relocates an include_str! and appends __rt_vec_mut.
RELEASE_DIGEST = "e5cfb8845d07f6d092274d2d10790fdcdcf869a3456f8a12ff5c2de69e4b7679"


def main(folder, *, release=False):
    code = checked(folder / "src/lib.rs", RELEASE_DIGEST if release else LIB_DIGEST)
    start = '#[cfg(feature = "std")]\npub(crate) const VERBOSE'
    verbose = code[code.index(start):code.index("mod bit_io;")]
    root = once((fse.CASE / "lib.rs").read_text(), "pub mod bit_io", verbose + "pub mod bit_io")
    root = once(root, "pub mod fse {", "pub mod fse {\n    pub use fse_decoder::{FSEDecoder, FSETable};")
    return root + "\npub mod huff0 {\n    mod huff0_decoder;\n    pub use huff0_decoder::*;\n}\n"


def plain(folder):
    files = fse.plain(folder)
    errors = checked(folder / fse.ERRORS, fse.ERROR_DIGEST)
    start = "#[derive(Debug)]\n#[non_exhaustive]\npub enum "
    section = errors[errors.index(start + "HuffmanTableError"):errors.index(start + "HuffmanDecoderError")]
    files[fse.ERRORS] += "use std::error::Error as StdError;\n" + section
    files[FILE] = checked(folder / FILE, DIGEST)
    return files


def name_borrow(raw, *, peer=False):
    """Give the loop measure access to the actual weight count.

    The live decoder borrows self.fse_table, so Rattle excludes self
    from the loop measure. Name the other, disjoint borrow. A constant
    FSE state can consume zero bits on every update.
    """
    start = raw.index("                self.weights.clear();")
    end = raw.index("            // If the header byte is greater", start)
    before = raw[start:end]
    if "weights_out" in raw or before.count("self.weights") != 7:
        raise ValueError("review interleaved weights")
    binding = "                let weights_out = &mut self.weights;\n"
    if peer:
        return once(raw, before, "\n" + before)
    return once(raw, before, binding + before.replace("self.weights", "weights_out"))


def install(library, *, observe=False, peer=False):
    # The release profile includes std. Macro expansion in .rt permits
    # cfg(test) only. Keep the entire selected body, including printing.
    lib = library / "src/lib.rs"
    guard = '        #[cfg(feature = "std")]\n'
    printer = '        if crate::VERBOSE {'
    lib.write_text(once(lib.read_text(), guard + printer, printer))
    errors = (library / fse.ERRORS).with_suffix(".rt")
    raw = errors.read_text()
    for name in ("FSETableError", "FSEDecoderError"):
        head = "impl From<" + name + "> for HuffmanTableError {\n"
        method = "    fn from(val: " + name + ") -> Self {"
        claim = ("    ghost from_gives = { λ value result. "
                 f"result ≡ types.decoding-errors-HuffmanTableError.{name} value }};\n    #[total]\n")
        raw = once(raw, head + method, head + claim + method)
    errors.write_text(raw)
    path = library / FILE
    raw = checked(path, DIGEST)
    code = fse.annotate(name_borrow(raw, peer=peer), MODULE, align=peer)
    code = once(code, "from native.List use get_or", "from native.List use get_or, drop")
    if observe:
        code += (CASE / "observe.rs").read_text()
    path.with_suffix(".rt").write_text(code)
    path.unlink()
    if peer:
        return
    for name in ("specs/Lib.antt", "proofs/Lib.antt", "proofs/Invariants.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())


def stage(root, folder, *, peer=False):
    fse.focus(root, main(folder, release=True), plain(folder), CASE / "client.rs", guards=3)
    install(root / "ruzstd", observe=True, peer=peer)
