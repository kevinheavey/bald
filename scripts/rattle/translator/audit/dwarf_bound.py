"""Extract the validator's preallocation check and compare all descriptor values."""
from pathlib import Path
import shutil
from struct import pack

from codec_verdict import compare
import dwarf_cases as cases
import dwarf_source as source
from section_source import once

CASE = Path(__file__).with_name("dwarf_strict")
SIG = "pub fn permits(stream: &[u8], limit: usize) -> bool"
MAX = (1 << 64) - 1


def guard(text):
    region = source.region(text, "        // Bound the decoder window before allocation.",
                          "        let Ok(mut frame) =")
    body = once(region, "data.len()", "limit")
    body = "".join(line[4:] for line in body.splitlines(keepends=True))
    return region, "{\n" + body + "    true\n}\n"


def clients(code):
    """Keep an intact codec and a second one with a call at the same point."""
    region, body = guard(code)
    checked = once(code, region, "        if !dwindow::permits(stream, data.len()) { return false; }\n")
    end = '        _ => panic!("unexpected operation"),'
    dispatch = "        4 => reply(&mut out, Ok(usize::from(dwindow::permits(input.bytes(), budget as usize)))),\n"
    checked = once(checked, end, dispatch + end)
    # With rustc, put the same function in a private module instead of a
    # separate crate and use the same signature, arguments and branches.
    imports = "use crate::{bald_validate_elf,"
    rust = source.module("dwindow", SIG + " " + body) + once(checked, imports, "use crate::dwindow;\n" + imports)
    contracted = ('#![dialect(Rust)]\n#[total]\n' + SIG + "\n"
                  "    ensures accepts { (result ≡ true) ↔ specs.Allowed stream.now limit }\n" + body)
    return rust, checked, contracted


def stage(root, code):
    rust, checked, contracted = clients(code)
    library = root / "dwindow"
    (library / "src").mkdir(parents=True)
    (library / "src/lib.rt").write_text(contracted)
    for folder in ("specs", "proofs"):
        shutil.copytree(CASE / folder, library / folder)
    (library / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="dwindow", crate_edition="2024", debug_assertions=False, const_eval=True, '
        'visibility=["//visibility:public"], deps=["//library/std"])\n')
    target = root / "bounded"
    (target / "src").mkdir(parents=True)
    (target / "src/main.rs").write_text(checked)
    rules = once((root / "frames/BUILD.bazel").read_text(), 'name="frames"', 'name="bounded"')
    rules = once(rules, '"//library/std"', f'"//library/std", "//{root.name}/dwindow"')
    (target / "BUILD.bazel").write_text(rules)
    return rust


def mutations():
    lines = (CASE / "proofs/Lib.antt").read_text().splitlines()

    def location(goal, depth):
        head, = (i for i, row in enumerate(lines) if row.startswith("permits-returns-" + goal + " k ="))
        first = next(i for i in range(head + 1, len(lines)) if lines[i].startswith(" " * depth + "grind (lengths,"))
        return f"/dwindow/proofs/Lib.antt:{first + 1}:"

    short = location("else-get-clause-accepts", 4)
    window = location("then-is_none_or-clause-accepts", 4)
    over = location("then-add-truncating_cast-clause-accepts", 4)
    within = location("clause-accepts", 8)
    path = "dwindow/src/lib.rt"
    return [
        (path, "window > 13", "window >= 13", window),
        (path, " * 256 >", " * 255 >", within),
        (path, "[0, 1, 2, 4]", "[0, 1, 2, 3]", (over, within)),
        (path, "256 > limit", "256 >= limit", over),
        (path, "descriptor >> 6", "descriptor >> 7", (over, within)),
        (path, "descriptor & 0x20", "descriptor & 0x40", (short, window, over, within)),
    ]


def headers():
    """Use field construction, independent of both decoder implementations.
    No decoder allocation occurs on this operation, even for a 64-bit limit.
    """
    magic = bytes.fromhex("28 b5 2f fd")
    for n in range(5):
        yield magic[:n], MAX, False
    for d in range(256):
        head = magic + bytes([d])
        if not d & 32:
            yield head, MAX, False
            for window in range(256):
                yield head + bytes([window]), 0, window <= 104
            continue
        dictionary = b"\xff\x80\x7f\x0c"[:(0, 1, 2, 4)[d % 4]]
        width = (1, 2, 4, 8)[d // 64]
        for i in range(len(dictionary) + width):
            yield head + (dictionary + b"\0" * width)[:i], MAX, False
        for data in (bytes(width), bytes(range(1, width + 1)), bytes([255]) * width):
            wire = head + dictionary + data
            amount = int.from_bytes(data, "little") + (256 if width == 2 else 0)
            for limit in sorted({0, max(0, amount - 1), amount, min(MAX, amount + 1), MAX}):
                yield wire, limit, amount <= limit
                yield wire + b"\xff" * 8, limit, amount <= limit


def exercise(programs):
    request, answer = bytearray(), bytearray()
    accepted = total = 0
    for wire, limit, allowed in headers():
        total += 1
        accepted += int(allowed)
        value = cases.status(int(allowed))
        request += cases.block(pack("<4BQ", 4, 2, 8, 0, limit) + cases.block(wire))
        answer += cases.block(value)

    def check(data):
        if data != answer:
            raise ValueError("window check differed from descriptor model")
        return dict(accepted=accepted, rejected=total - accepted)

    compare(programs, "window", bytes(request), check, total)
