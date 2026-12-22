"""Check complete loaded sections on a trace with one intact CFI contribution."""
from functools import partial
from pathlib import Path
import subprocess

from lean_replay import lean_command
from link_guard_history import guarded
from link_history import Elf, History, Trace, caller, config, provider, require, section, selection


def exercise(h):
    # Keep one frame on the unchanged caller through replacements. Multiple
    # identical CIEs can coalesce, removing the original section boundaries.
    caller(h.work, 0, "target", frame=True)
    emit = partial(provider, frame=False)

    def change(label, left, right, value, other, route=None):
        emit(h.work, "left", left, value)
        emit(h.work, "right", right, other, 16)
        if route == "reject":
            h.reject(label, "duplicate symbol: target")
            return
        h.step(label, other if right else value, weak=right is None, routes=(route,) if route else ())

    change("initial weak", "weak", None, 3, 7, "full")
    change("repeat", "weak", None, 3, 7, "null")
    change("new body", "weak", None, 5, 7, "patch")
    change("promote", "weak", "strong", 5, 7, "replace")
    change("edit winner", "weak", "strong", 5, 9)
    change("edit loser", "weak", "strong", 31, 9)
    change("two strong definitions", "strong", "strong", 11, 9, "reject")
    change("resume", "weak", "strong", 31, 9, "null")
    change("remove strong", "weak", None, 31, 9)
    change("restore", "weak", None, 3, 7)
    selection(h, emit=emit)
    config(h, emit=emit)


def sections(root, linker, observed, compare, folded):
    ordinary = Trace(root / "sections-images")
    exercise(History(root / "sections-reference", linker, ordinary))
    baseline = root / "sections-manifest"
    baseline.write_text("\n".join(ordinary.links) + "\n")
    exercise(observed)
    links = observed.trace.links
    compare(links, baseline)
    guarded(root, links)
    promoted = Path(links[3].split()[1]).read_bytes()
    frame = section(Elf(promoted), ".eh_frame")
    off = frame["offset"]
    require(frame["size"] >= 100 and promoted[off+36:off+40] == bytes(4) and
            promoted[off+84:off+88] != bytes(4), "expected a retired slot before the active FDE")
    cmd = [*lean_command("LinkObservedReplay"), "--sections"]
    subprocess.run(cmd, input="\n".join(links) + "\n", text=True, check=True)
    # A valid, independently checked two-frame publication in the main
    # history lacks a separate physical copy of one of its input CIEs.
    bad = subprocess.run(cmd, input=folded + "\n", text=True, capture_output=True)
    require(bad.returncode > 0 and "live sections do not match" in bad.stderr,
            "mistook folded frames for distinct whole input sections")
