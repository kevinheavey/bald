"""Install contracts on the actual selected FSE table builder and decoder."""
from pathlib import Path
import re

import inflate_check
import ruzstd_bits_source as reverse
import ruzstd_forward_source as forward
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_fse")
MODULE = CASE / "ruzstd"
FILE = "src/fse/fse_decoder.rs"
DIGEST = "fbc8a2740d3f44e629d18d6f6205ff8310ebcbf3c5ff52ef6fbca1bb9e05d217"
ERRORS = "src/decoding/errors.rs"
ERROR_DIGEST = "6677222e6cae5dd87113e444e05d6b38aec3cf72122cdae9ae89899ecf602169"
TARGET = "#![dialect(Rust)]\nghost { from native.List use get_or };\nghost { from std.Logic use ◌⊎◌ };\n"


def error_types(raw):
    start = "#[derive(Debug)]\n#[non_exhaustive]\npub enum "
    section = raw[raw.index(start + "FSETableError"):raw.index(start + "HuffmanTableError")]
    return "use crate::bit_io::GetBitsError;\nuse alloc::vec::Vec;\n" + section


def plain(folder):
    # No fuzz_exports feature is selected. Keep the actual private
    # decoder and readers in their original modules in both clients.
    return {
        FILE: checked(folder / FILE, DIGEST),
        ERRORS: error_types(checked(folder / ERRORS, ERROR_DIGEST)),
        forward.FILE: checked(folder / forward.FILE, forward.DIGEST),
        reverse.FILE: checked(folder / reverse.FILE, reverse.DIGEST),
    }


def annotate(original, template=MODULE, *, align=False):
    code = original
    sections = (template / "Contracts.rt.in").read_text().strip().split("\n\n")
    for section in sections:
        name, contract = section.split("\n", 1)
        name, _, param = name.removeprefix("// ").partition(":")
        prefix = r"(?=\))" if param == "()" else re.escape(param)
        signature, = re.findall(r"^(?:    )?(?:pub )?fn " + re.escape(name) + r"\(" + prefix
                                + r"[^)]*?\).*\{$", code, re.M)
        indent = signature[:len(signature) - len(signature.lstrip())]
        code = once(code, signature, signature[:-2] + "\n" + contract + "\n" + indent + "{")
    pattern = r"\n +(?:total_if|ensures) .*?^(?:    )?\{"
    stripped, count = re.subn(pattern, " {", code, flags=re.M | re.S)
    if count != len(sections) or stripped != original:
        raise ValueError(f"{template.parent.name} methods changed")
    if align:
        # Leave exactly the same line numbers for panic locations.
        def spaces(match):
            return "\n" * match[0].count("\n") + match[0].splitlines()[-1]

        code = re.sub(pattern, spaces, code, flags=re.M | re.S)
    return TARGET + code


def propagation(path, *, guards=(2, 21)):
    raw = path.read_text()
    # Only the std cfg is present. Keep the active Error implementations.
    if raw.count(forward.STD) not in guards:
        raise ValueError("review selected error types")
    active = raw.replace(forward.STD, "")
    head = "impl From<GetBitsError> for FSETableError {\n"
    method = "    fn from(val: GetBitsError) -> Self {"
    claim = ("    ghost from_gives = { λ value result. "
             "result ≡ types.decoding-errors-FSETableError.GetBitsError value };\n    #[total]\n")
    annotated = once(active, head + method, head + claim + method)
    path.with_suffix(".rt").write_text("#![dialect(Rust)]\n" + annotated)
    path.unlink()


def replace(library, *, guards):
    propagation(library / ERRORS, guards=guards)
    path = library / FILE
    path.with_suffix(".rt").write_text(annotate(checked(path, DIGEST)))
    path.unlink()


def stage(root, folder):
    focus(root, (CASE / "lib.rs").read_text(), plain(folder), CASE / "client.rs", guards=2)


def focus(root, main, files, client, *, guards):
    path = inflate_check.library(root, MODULE, main, edition=2018)
    path.rename(path.with_suffix(".rs"))
    library = root / MODULE.name
    for name, code in files.items():
        dest = library / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_text(code)
    cfg = 'crate_edition="2018",'
    rule = library / "BUILD.bazel"
    text = once(rule.read_text(), cfg, cfg + ' crate_features=["default","hash","std"],')
    text = once(text, '"rattle_library")', '"rattle_library", "rattle_test")')
    rule.write_text(text + 'rattle_test(name="check", crate=":ruzstd", proved=True, o3=True, fallback=False)\n')
    replace(library, guards=(guards,))
    reverse.install(library)
    forward.install(library)
    grammar(library)
    inflate_check.client(root, "check", client, (MODULE.name,))


def install(library):
    """Keep the original module, types, sibling modules and upstream tests."""
    checked(library / ERRORS, ERROR_DIGEST)
    replace(library, guards=(21,))
    reverse.append(library / "specs/Lib.antt", (MODULE / "specs/Lib.antt").read_text())
    proof = (MODULE / "proofs/Lib.antt").read_text()
    reverse.append(library / "proofs/Lib.antt", proof[proof.index("from Rattle.ruzstd.specs use"):])

    # Merge with the existing history and forward reader loop invariants.
    inv = (MODULE / "proofs/Invariants.antt").read_text()
    reverse.append(library / "proofs/Invariants.antt", inv[inv.index("from Prim.Native.Nat use"):])

    grammar(library)


def grammar(library):
    # Prefix and Field use both the normalized counts and forward_bits.
    # Append these declarations once both specification files are present.
    path = library / "specs/Lib.antt"
    path.write_text(path.read_text().rstrip() + "\n\n" + (CASE / "Grammar.antt.in").read_text())
