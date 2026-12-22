"""Run preinitializers and transitive constructors after individual library edits."""
from contextlib import chdir
from dataclasses import replace
from pathlib import Path

from link_client_capture import Clients, Image
from link_client_startup_controls import controls
from link_dynamic import sections
from link_dynamic_capture import Options
from link_dynamic_startup import CALLBACK, ROOT, SEED, STATE, TWICE, function
from link_reference_tools import assemble, require, run

ALIAS = """
.globl overlap
.type overlap,@object
.set overlap,state+2
.size overlap,4
"""
PACKED = Options(now=True, relro=True, pack=True, style="gnu", path="$ORIGIN")


def obj(source):
    return Path(assemble("client", source)).read_bytes()


def leaf(increment=2, *, pad=0, halt=False):
    code = "ud2" if halt else f"addq ${increment},(%rcx)"
    text = f".text\n.fill {pad},1,0x90\n"
    return Image(3, "scope", (obj(STATE + ALIAS + text + CALLBACK.replace("BODY", code)),))


def bridge(*, finish=41, omit=False, pair=False):
    functions = function("answer", f"mov (%rcx),%rax; movq ${finish},(%rcx)")
    if not omit:
        functions += function("seed", SEED)
    ctors = CALLBACK.replace("BODY", TWICE)
    if pair:
        ctors = CALLBACK.replace("BODY", "addq $1,(%rcx)")
        ctors += CALLBACK.replace("early", "late").replace("BODY", "addq $3,(%rcx)")
    return Image(1, "scope", (obj(functions + ctors),), (3,))


def app(*, indirect=False, aligned=False):
    root = ROOT.replace("answer@PLT", "*answer@GOTPCREL(%rip)") if indirect else ROOT
    if aligned:
        root = root.replace("    .quad", "    .balign 8\n    .quad")
    return Image(0, "raw", (obj(root),), (1,), (3,))


def packing(step, native=True):
    for file, expected in [("warm", native), ("fresh", True)]:
        require((".relr.dyn" in sections((step / file).read_bytes())) == expected, (step, file))


def exercise(c):
    rows = []

    def step(job, *values, action="accept", route=None):
        # Every callback writes a 64-bit state, four bytes also named
        # by overlap. The last write happens after the entry's load.
        n = len(values)-1
        rows.append((0, values[-2], n, n*8, n*4, (n+1)*8, *values))
        return c.step(job, {0: (values[-2], [])}, action=action, routes=(route,) if route else ())

    first = c.step(leaf(), {})
    client = c.step(bridge(), {})
    pie = step(app(), 1, 3, 6, 41)
    step(app(), 1, 3, 6, 41, route="null")
    patch = step(leaf(5), 1, 6, 12, 41, route="patch")
    step(leaf(5), 1, 6, 12, 41, route="null")
    step(bridge(finish=44), 1, 6, 12, 44)
    finish = step(bridge(finish=45), 1, 6, 12, 45, route="patch")

    # Each proposed library passes in isolation. Only the unchanged
    # executable actually executes the bad opcode or references seed.
    step(leaf(5, halt=True), 1, 6, 12, 45, action="withhold")
    step(bridge(omit=True), 1, 6, 12, 45, action="withhold")
    step(leaf(5), 1, 6, 12, 45, route="null")
    step(bridge(finish=45), 1, 6, 12, 45, route="null")

    pair = step(bridge(pair=True), 1, 6, 7, 10, 41, route="full")
    step(app(), 1, 6, 7, 10, 41)
    indirect = step(app(indirect=True), 1, 6, 7, 10, 41)
    packed = step(replace(leaf(8, pad=33), options=PACKED), 1, 9, 10, 13, 41, route="full")
    packing(packed)
    packing(step(replace(leaf(7, pad=33), options=PACKED), 1, 8, 9, 12, 41, route="patch"))
    packing(step(replace(bridge(), options=PACKED), 1, 8, 16, 41))
    packing(step(replace(app(aligned=True), options=PACKED), 1, 8, 16, 41))

    for original, image in [(first, leaf()), (client, bridge()), (pie, app())]:
        undo = step(image, 1, 3, 6, 41)
        for path in ["warm", "fresh"]:
            require((undo / path).read_bytes() == (original / path).read_bytes(), (undo, path))
    step(replace(app(), objects=(obj(ROOT), obj(ROOT))), 1, 3, 6, 41, action="refuse")
    step(app(), 1, 3, 6, 41, route="null")
    return rows, (first, client, pie, patch, finish, pair, indirect, packed)


def history(p, tool):
    c = Clients(p)
    with chdir(p.root):
        expected, snapshots = exercise(c)
    log = c.replay(tool, "--raw")
    rows = [tuple(map(int, row.split()[1:])) for row in log.splitlines() if row.startswith("PIE ")]
    require(rows == expected, (rows, expected))
    require("unsupported or incomplete execution" in log and "unresolved import" in log, log)
    controls(c, tool, *snapshots)

    # With byte-aligned inputs Bald keeps explicit records. The Lean
    # output slots are word aligned and packed. Check the discrepancy
    # before installing either proposal, even though both links succeed.
    with chdir(p.root):
        probe = c.step(replace(app(), options=PACKED), {0: (6, [])}, action="withhold")
    packing(probe, native=False)
    run(tool, "--raw", source="\n".join(c.records)+"\n",
        failure="binding, hash, RELRO or RELR settings differ", timeout=180)
    print("Rejected a different packing of byte-aligned callback inputs.")
