"""Specialize the pinned frame header reader to a borrowed byte slice."""
from pathlib import Path
import re

import ruzstd_fse_source as fse
from section_source import checked, once
from shard_release import section

CASE = Path(__file__).with_name("ruzstd_frame_header")
MODULE = CASE / "ruzstd"
DIGEST = "d940951a2eed44211d83c7550222ac967c0229d9df78c7fad7586b6ff71e3690"


def specialized(text):
    start = "pub fn read_frame_header(mut r: impl Read)"
    body = section(text, start, "\n}\n") + "\n}\n"
    # The stock range test gives a Boolean with no relation to its ends.
    # Show both comparisons and the error variants in the slice copy.
    body = once(body, "(0x184D2A50..=0x184D2A5F).contains(&magic_num)",
                "0x184D2A50 <= magic_num && magic_num <= 0x184D2A5F")
    pattern = r"^( +)r\.read_exact\(([^)]+)\)\s*\.map_err\(err::(\w+)\)\?;"
    direct = r"\1if let Err(e) = r.read_exact(\2) {\n\1    return Err(err::\3(e));\n\1}"
    body, n = re.subn(pattern, direct, body, flags=re.M)
    if n != 6:
        raise ValueError("review frame header errors")
    return text + "\n" + once(body, start, "pub fn read_slice(r: &mut &[u8])")


def install(library):
    frame = library / "src/decoding/frame.rs"
    original = checked(frame, DIGEST)
    data = fse.annotate(specialized(original), MODULE)
    frame.with_suffix(".rt").write_text(data)
    frame.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt", "proofs/Invariants.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())


def observe(src, *, indexed=False, verified=False):
    observer = (CASE / "observe.rs").read_text()
    frame = src / "decoding" / ("frame.rt" if verified else "frame.rs")
    if indexed:
        if not verified:
            frame.write_text(specialized(checked(frame, DIGEST)))
        observer = once(observer, "read_frame_header(&mut r)", "read_slice(&mut r)")
    with frame.open("a") as out:
        out.write("\n" + observer)
    with (src / "lib.rs").open("a") as out:
        out.write("\npub use crate::decoding::frame::inspect_frame_header;\n")
