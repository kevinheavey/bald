"""Observe a complete call to len_and_friends on both sides of the fast thresholds."""
from pathlib import Path

import inflate_payload_source as payload
from section_source import once

CASE = payload.CASE
ASSETS = Path(__file__).with_name("inflate_continue")


def validate(src):
    payload.validate(src)


def any_room(code):
    # The standalone fast helper needed both minimums. Here the original
    # dispatch checks them, including the zero-remaining-output case.
    return once(code, "initial < 8 && (room == 0 || (room >= 260 && n >= 15))", "initial < 8")


def additions():
    additions = payload.additions()
    code = any_room(additions["inflate.rs"])
    start = code.index("        let rc = if job.room == 0")
    stop = code.index("        let mode =", start)
    visit = code[code.index("            match s.len_and_friends()", start):]
    visit = visit[:visit.index("\n        } else {")]
    additions["inflate.rs"] = code[:start] + "        let rc = " + visit.strip().replace("\n    ", "\n") + ";\n" + code[stop:]
    return additions


def prepare(library):
    path = library / "src/lib.rt"
    code = any_room(path.read_text())
    # The first two refinements let the slow copy use the same upper
    # and lower bounds on fully decoded lengths and distances as fast.
    code = once(code, "            0 < s.back × s.back ≤ 28 × s.extra ≤ 13", """            0 < s.back × s.back ≤ 28 × s.extra ≤ 13
            × (s.kind ≡ types.Action.Extra →
                cond dist 1 3 ≤ s.value × s.value ≤ cond dist 32768 258)""")
    anchor = "    ensures status {\n        let l : specs.Table ="
    code = once(code, anchor, """    ensures pending {
        specs.Pending result
    }
""" + anchor)
    code = once(code, "use inflate_match::{Exit, fast};", "use inflate_match::{Exit, fast, slow as copy_slow};")
    first = code.index("        let t = if job.room == 0")
    stop = code.index("        record_job(", first)
    actual = """        let seed = Status { mode: 0, rc: 0, error: 0, length: 0, offset: 0, was: 0, extra: 0, back: 0 };
        let size = job.size;
        let next = job.next;
        let have = job.have;
        assert!(size <= 32768 && size + 64 <= job.window.len());
        assert!(next <= have && have <= size && (have == size || next == have));
        let t = dispatch(&mut r, len, lw, dist, dw, &mut w, job.window, size, next, have, seed);
"""
    code = code[:first] + actual + code[stop:]
    path.write_text(code + "\n" + (ASSETS / "Continue.rt").read_text())
    for name, p in (("Spec", "specs/Lib"), ("Proof", "proofs/Lib"), ("Invariants", "proofs/Invariants")):
        path = library / (p + ".antt")
        extra = ASSETS / (name + ".antt.in")
        if extra.exists():
            path.write_text(payload.merge(path.read_text(), extra))


def stage(root, src):
    payload.stage(root, src)
    prepare(root / "inflate_bits")
