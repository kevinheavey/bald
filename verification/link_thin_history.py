"""Follow GNU thin and BSD archive edits with a persistent Bald cache and fresh Lean links."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_anonymous_history import anonymous
from link_bsd_history import bsd
from link_history import FULL, NULL, PATCH, History, assemble, audit
from link_reference_tools import compare_file, require, run, static_link, strict


def member(work, name, value, padding):
    assemble(work, name, f"""
.text
.globl target
.type target,@function
target:
.fill {padding},1,0x90
push ${value}
pop %rax
ret
.size target,.-target
""")


def history(h, ref):
    # Left result, right result, left padding, right first, GC, required routes.
    # Between order changes only the external members are rebuilt. In
    # particular the size in the first archive header goes stale on growth.
    cases = [
        (7, 17, 0, False, False, FULL),
        (7, 17, 0, False, False, NULL),
        (9, 17, 0, False, False, PATCH),
        (9, 19, 0, False, False, ()),
        (11, 19, 120, False, False, ()),
        (11, 19, 120, True, False, ()),
        (11, 23, 120, True, False, PATCH),
        (11, 23, 120, True, True, ()),
        (11, 29, 120, True, True, PATCH),
        (13, 29, 120, False, True, ()),
        (7, 17, 0, False, False, ()),
    ]
    library = Path("lib.a")
    order = None
    for i, (left, right, padding, reverse, gc, routes) in enumerate(cases):
        member(h.work, "left", left, padding)
        member(h.work, "right", right, 8)
        if reverse != order:
            members = ("right.o", "left.o") if reverse else ("left.o", "right.o")
            library.unlink(missing_ok=True)
            run("ar", "rcsDT", library, *members)
            archive = library.read_bytes()
            order = reverse
        require(archive == library.read_bytes(), "thin archive changed with external member")
        args = ["lib.a"] + (["--gc-sections"] if gc else [])
        inputs = ["entry.o", "caller0.o", "caller1.o", *args]
        value = right if reverse else left
        if routes == PATCH:
            # Only an immediate in the winning external member changed.
            run(ref, "--audit", h.out, *inputs, failure="observed bytes")
        elif i == 3:
            # Changing the dormant member leaves the old executable valid.
            run(ref, "--audit", h.out, *inputs)
        h.step(f"thin/{i}", value, args, gc=gc, routes=routes)
        image = h.work / f"{i}.lean"
        run(*static_link(ref), "-o", image, *inputs)
        compare_file(ref, image, "-static", *inputs)
        audit(image, value, gc=gc)
        strict(ref, h.work / f"{i}.strict", *inputs)
        audit(h.work / f"{i}.strict", value, gc=gc)
        for out in (h.out, "fresh"):
            run(ref, "--audit", out, *inputs)
    print(f"Checked {len(cases)} thin archive revisions with three executions each", dict(h.stats))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    with tempfile.TemporaryDirectory() as root:
        work = Path(root).resolve()
        linker = args.linker.resolve(strict=True)
        h = History(work / "thin", linker, None)
        with chdir(h.work):
            history(h, ref)
        anonymous(work / "anonymous", linker, ref)
        bsd(work / "bsd", linker, ref)


if __name__ == "__main__":
    main()
