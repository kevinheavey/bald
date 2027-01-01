"""Checked private projection of the selected AVX2 Adler loop and its constants."""
from pathlib import Path
import re
import shutil

import codec_proof as scalar
from section_source import once
from verified import ROOT, package

CASE = Path(__file__).with_name("adler_vector")


def contracts():
    result = {}
    for item in (CASE / "Contracts.rt.in").read_text().strip().split("\n\n"):
        name, clauses = item.split("\n", 1)
        name = name.removeprefix("// ")
        if not name.isidentifier() or name in result or "ensures" not in clauses:
            raise ValueError(("invalid packed contract", name))
        result[name] = clauses
    return result


def kernel(text):
    """Take the selected function below the dynamic feature checks."""
    head, body = text.split("pub fn adler32_avx2(")
    body, _ = body.split("#[cfg(test)]")
    # Preserve the three stacked target attributes under Rust. The
    # automatic translation has already checked and blanked them for
    # Rattle's x86-64-v3 target. Only enter this path on those CPUs.
    body = body[body.index("\n}\n") + 3:]
    text = head + body
    text = once(text, "use crate::adler32::{\n    generic::{adler32_len_16, adler32_len_64},\n    BASE, NMAX,\n};",
                "use crate::{adler32_len_16, adler32_len_64, BASE, NMAX};")
    # Byte-to-vector align_to is unproved in the stock library.
    # The prefix reaches the next 32-byte boundary, or consumes all
    # remaining bytes. Each new array is loaded at its original address.
    text = once(text, """    // SAFETY: [u8; 32] safely transmutes into __m256i.
    let (before, middle, after) = unsafe { src.align_to::<__m256i>() };""",
                """    let start = src.as_ptr().addr().wrapping_neg() & 31;
    let (before, rest) = src.split_at(usize::min(start, src.len()));
    let (middle, after) = rest.as_chunks::<32>();""")
    text = once(text, "src: &[__m256i]", "src: &[[u8; 32]]")
    text = once(text, "for vbuf in src.iter().copied() {",
                "for bytes in src.iter().copied() {\n            let vbuf = __m256i_literal(bytes);")
    return once(text, "unsafe fn adler32_avx2_help", "pub unsafe fn adler32_avx2_help")


def constants(text):
    """Use ordinary byte constants in place of private vector constants.

    Stock Rattle cannot check constants with an external hidden type.
    Keep the exact 32-byte initializers, including the permutation.
    """
    start = text.index("const fn __m256i_literal")
    end = text.index("const DOT2V:")
    names = []

    def constant(match):
        names.append(match[1])
        return f"const {match[1]}: [u8; 32] = {match[2]};"

    body = re.sub(r"const (\w+): __m256i = __m256i_literal\((\[.*?\])\);", constant, text[end:], flags=re.S)
    if names != ["DOT2V", "DOT3V", "ZERO", "PERM_VEC"]:
        raise ValueError(("changed vector constants", names))
    # The automatic pass consumed ZERO in SAD and both multipliers in
    # the fused call. It exposes rustc's bytes directly in __codec_words.
    for name in names:
        body, uses = re.subn(r"\b" + name + r"\b(?!:)", f"__m256i_literal({name})", body)
        if uses != int(name in ("ZERO", "PERM_VEC")):
            raise ValueError(("unexpected constant use", name))
    return text[:start] + """#[inline(always)]
fn __m256i_literal(bytes: [u8; 32]) -> __m256i {
    u32x8::from_le_bytes(::core::simd::u8x32::from_array(bytes))
}

""" + body


def packed(text):
    template = (ROOT / "src/compression/adler.rs.in").read_text()
    if text.count(template) != 1:
        raise ValueError("review the generated packed operations")
    text = constants(kernel(text))
    text = once(text, "pub unsafe fn adler32_avx2_help", "pub fn adler32_avx2_help")
    # In a total function a narrowing cast has an arithmetic proof
    # obligation. Specify the intended bit-preserving conversion.
    text = once(text, "control as usize", "control.cast_unsigned() as usize")
    text = once(text, "control as u32", "control.cast_unsigned()")
    old = "_mm_cvtsi128_si32(sum3) as u32"
    if text.count(old) != 2:
        raise ValueError("unexpected horizontal reductions")
    text = text.replace(old, "_mm_cvtsi128_si32(sum3).cast_unsigned()")
    functions = set()
    specs = contracts()

    def annotate(match):
        name = match[2]
        if name in functions:
            raise ValueError(("ambiguous vector helper", name))
        functions.add(name)
        if name not in specs:
            raise ValueError(("missing packed contract", name))
        return "#[total]\n" + match[1] + "\n" + specs[name] + "\n{"

    text = re.sub(r"^((?:pub )?(?:unsafe )?fn (\w+)\(.*) \{$", annotate, text, flags=re.M)
    if len(functions) != 23 or functions != set(specs):
        raise ValueError(("changed packed functions", functions))
    return once(text, "use ::core::simd::{", "ghost { use Rattle.core.specs as basics };\nuse ::core::simd::{")


def merge(base, *parts):
    """Share the existing scalar specifications, proofs and invariants."""
    header, body = base.split("\n\n", 1)
    for part in parts:
        path = part if isinstance(part, Path) else CASE / (part + ".antt.in")
        imports, definitions = path.read_text().split("\n\n", 1)
        header += "\n" + imports
        body += "\n" + definitions
    return header + "\n\n" + body


def stage_library(root, src, label):
    adler = root / "adler"
    (adler / "src").mkdir(parents=True)
    original = scalar.libraries(src)["adler"]
    module = package(label, "zlib_rs") / "src/adler32/avx2.rs"
    (adler / "src/lib.rt").write_text("ghost { use Rattle.core.specs as basics };\npub mod packed;\n"
                                      + scalar.annotate(original))
    (adler / "src/packed.rt").write_text(packed(module.read_text()))
    for path, parts in [
        ("specs/Lib.antt", ["Specification"]),
        ("proofs/Lib.antt", ["Selectors", "Arithmetic", "Signed", "Products", "ByteSums", "Segments", "Stripe", "Loop", "Pairs"]),
        ("proofs/Invariants.antt", ["Invariants"]),
    ]:
        file = adler / path
        file.parent.mkdir(exist_ok=True)
        file.write_text(merge((scalar.ROOT / "adler" / path).read_text(), *parts))
    (adler / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="adler", crate_edition="2021", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"], visibility=["//visibility:public"])\n')

    return adler / "src/packed.rt"


def driver(root):
    app = root / "vectorcheck"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "client.rs", app / "src/main.rs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="vectorcheck", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps=["//library/std", "//{root.name}/adler"])\n')


def stage(root, src, label):
    packed_path = stage_library(root, src, label)
    driver(root)
    return packed_path


def rust_source(src):
    control = kernel((src / "adler32/avx2.rs").read_text())
    generic = scalar.libraries(src)["adler"]
    return generic + "\nmod packed {\n" + control + "}\n"
