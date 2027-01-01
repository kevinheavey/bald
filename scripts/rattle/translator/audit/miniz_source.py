"""Codec-local projections of three fixed dictionaries and one overlapping copy."""
from pathlib import Path
import shutil

import adler_assembly as assembly
import adler_combine
import adler_shards_source as shards
import adler_vector_source as vector
from section_source import checked, once
from shard_release import section
from verified import package

CASE = Path(__file__).with_name("miniz_strict")
BUFFER = "4c7c391f3e235317f1f39e73ca9fb695d0cf486a201070d7b13f7eae84530f78"
CORE = "f245421db183a8cd3894660db64949c3c9a951d77542d5017e5bfeef474176b3"


def test_closures(src):
    for name, code in [("deflate", ":"), ("inflate", ":?")]:
        path = src / name / "stream.rs"
        old = f'panic!("Decompress failed with {{{code}}}", err)'
        text = path.read_text()
        if text.index("#[cfg(") >= text.index(old) or text.index("#[test]") >= text.index(old):
            raise ValueError("recheck test-only panics")
        path.write_text(once(text, "|err| " + old, "|err| -> () { " + old + " }"))


def buffers(path):
    original = checked(path, BUFFER)
    code = once(original, "use alloc::boxed::Box;", "use super::dictionary::Fixed;")
    code = once(code, "pub dict: Box<[u8; LZ_DICT_FULL_SIZE]>", "pub dict: Fixed<u8, LZ_DICT_FULL_SIZE>")
    for field in ("next", "hash"):
        code = once(code, f"pub {field}: Box<[u16; LZ_DICT_SIZE]>", f"pub {field}: Fixed<u16, LZ_DICT_SIZE>")
    start = "            dict: vec![0; LZ_DICT_FULL_SIZE]"
    part = section(original, start, "        }\n    }\n}")
    code = once(code, part, """            dict: Fixed::new(vec![0; LZ_DICT_FULL_SIZE].into_boxed_slice()),
            next: Fixed::new(vec![0; LZ_DICT_SIZE].into_boxed_slice()),
            hash: Fixed::new(vec![0; LZ_DICT_SIZE].into_boxed_slice()),
""")
    return once(code, "\nuse ::rt_buf::ToArray as _;\n", "")


def copy(path):
    text = checked(path, CORE)
    head = "        let out_slice = ::rt_buf::view(out_slice)"
    part = section(text, head, "        return;\n    }\n\n    if cfg!(not(any(target_arch")
    body = """        super::triple::triple(
            out_slice,
            out_pos,
            source_pos,
            (source_pos + 1) & out_buf_size_mask,
            (source_pos + 2) & out_buf_size_mask,
        );
"""
    return once(text, part, body)


def matched(src):
    """Put the two match methods in a private sibling for .rt contracts.
    Keep the cfg expression in .rs, and select the same numeric minimum
    via the primitive method whose stock contract exposes its result.
    """
    core = src / "inflate/core.rs"
    text = core.read_text()
    part = section(text, "#[inline]\nfn transfer(", "/// Fast inner decompression loop")
    unit = part
    for name in ("transfer", "apply_match"):
        unit = once(unit, "fn " + name + "(", "pub(super) fn " + name + "(")
    cond = 'cfg!(not(any(target_arch = "x86", target_arch = "x86_64")))'
    value = "out_slice.len().saturating_sub(3)"
    old = f"cmp::min(end_pos, {value})"
    if unit.count(old) != 2:
        raise ValueError("review the copy loop lengths")
    unit = once(unit.replace(old, f"end_pos.min({value})"), cond, "super::OTHER_ARCH")
    mod = src / "inflate/mod.rs"
    mod.write_text(mod.read_text() + f"mod matched;\nconst OTHER_ARCH: bool = {cond};\n")
    core.write_text(once(text, part, "use super::matched::{apply_match, transfer};\n\n"))
    (src / "inflate/matched.rs").write_text(unit)


def annotate_matches(src):
    file = src / "inflate/matched.rs"
    unit = file.read_text()
    for name, template in [("transfer", "Transfer"), ("apply_match", "Apply")]:
        start = "pub(super) fn " + name + "("
        sig = unit[unit.index(start):].split(" {\n", 1)[0]
        claims = (CASE / (template + ".rt.in")).read_text()
        unit = once(unit, sig + " {\n", sig + "\n" + claims + "{\n")
    file.with_suffix(".rt").write_text("#![dialect(Rust)]\n" + unit)
    file.unlink()


def stage(root, labels):
    dst = root / "miniz_oxide"
    shutil.copytree(package(labels["miniz_oxide"], "miniz_oxide"), dst)
    src = dst / "src"
    test_closures(src)
    for name, project in [("deflate/buffer.rs", buffers), ("inflate/core.rs", copy)]:
        path = src / name
        path.write_text(project(path))
    d = src / "deflate/mod.rs"
    d.write_text(d.read_text() + "\nmod dictionary;\n")
    shutil.copyfile(CASE / "dictionary.rs", src / "deflate/dictionary.rs")
    mod = src / "inflate/mod.rs"
    mod.write_text(mod.read_text() + "\nmod triple;\n")
    shutil.copyfile(CASE / "triple.rs", src / "inflate/triple.rs")
    matched(src)
    build = dst / "BUILD.bazel"
    build.write_text(once(build.read_text(), ',"' + labels["rt_buf"] + '"', "") +
                     'rattle_test(name="check", crate=":miniz_oxide", o3=True, proved=True, fallback=False)\n')
    return src


def contract(file, name, signature, body):
    return once(once((file / (name + ".rt.in")).read_text(), "SIGNATURE", signature),
                "BODY", "{\n" + body.rstrip())


def annotate(src):
    annotate_matches(src)
    dst = src.parent
    for folder in ("specs", "proofs"):
        shutil.copytree(CASE / folder, dst / folder)
    file = src / "inflate/triple.rs"
    head, body = file.read_text().split(" {\n", 1)
    note, sig = head.rsplit("\n", 1)
    code = contract(CASE, "Triple", sig, body)
    file.with_suffix(".rt").write_text(
        '#![dialect(Rust)]\nghost { from native.List use get_or };\n' + note + "\n" + code)
    file.unlink()


def combined(code, strict):
    """Cut at the checked deflate_piece declaration. Inject the direct piece
    calls, original trailer decision and a serial traversal of already split
    pieces. The scheduler itself stays in the parallel runtime comparison.
    """
    raw, piece = code.decode().split("fn deflate_piece(")
    piece = "fn deflate_piece(" + piece
    extra = (CASE / "driver.rs").read_text()
    more = """            6 | 7 => {
                trace(data, arg, op == 7, false, &mut output);
                trace(data, arg, op == 7, true, &mut output);
            }
            8 => joined(data, arg, &mut output),
            _ => panic!("unknown request"),"""
    driver = once(raw, '            _ => panic!("unknown request"),', more) + extra
    collected = (CASE / "Collected.rt.in").read_text()
    functions = shards.functions(strict)
    if strict:
        raw, body = once(piece, shards.PUBLIC, shards.KERNEL).split(" {\n", 1)
        piece = contract(CASE, "Piece", raw, body)
        finish, _ = functions.split("#[total]\npub fn checked(")
        driver += "\nuse combine::{collected, deflate_piece};\n"
    else:
        signature, body = collected.removeprefix("#[partial]\n").split("\n{\n")
        collected = signature.split("\n", 1)[0] + " {\n" + body
        finish, _ = functions.split("pub fn checked(")
    return driver, finish + piece + "\n" + collected


def reference(code):
    driver, functions = combined(code, False)
    return (driver + "\n" + functions).encode()


def proof_library(root, code, checksum):
    _, src = adler_combine.source()
    vector.stage_library(root, src, checksum)
    assembly.assemble(root)
    driver, functions = combined(code, True)
    folder = root / "combine"
    for name in ("src", "specs", "proofs"):
        (folder / name).mkdir(parents=True)
    base = once(adler_combine.contracted(src), "#![dialect(Rust)]",
                "#![dialect(Rust)]\nghost { use Rattle.core.specs as basics };")
    (folder / "src/lib.rt").write_text(base + "\n" + functions)
    proofs = vector.merge((adler_combine.CASE / "Lib.antt").read_text(), "Segments",
                          shards.CASE / "Join.antt", shards.CASE / "Fold.antt", CASE / "Collected.antt")
    (folder / "proofs/Lib.antt").write_text(proofs)
    shutil.copyfile(CASE / "Piece.antt", folder / "proofs/Invariants.antt")
    shutil.copyfile(shards.CASE / "Specification.antt", folder / "specs/Lib.antt")
    (folder / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="combine", crate_edition="2024", debug_assertions=False, const_eval=True, '
        f'deps=["//library/std","//{root.name}/miniz_oxide","//{root.name}/adler"], '
        'visibility=["//visibility:public"])\n')

    return driver


def proof_client(root, code, checksum):
    driver = proof_library(root, code, checksum)
    app = root / "piece"
    (app / "src").mkdir(parents=True)
    (app / "src/main.rs").write_text(driver)
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="piece", crate_edition="2024", debug_assertions=False, const_eval=True, '
        f'o3=True, proved=True, fallback=False, deps=["//library/std","//{root.name}/combine",'
        f'"//{root.name}/miniz_oxide"])\n')
