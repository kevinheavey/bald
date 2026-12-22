"""Replace exported TLS used by a PIE alongside private TLS callbacks."""
from contextlib import chdir
from dataclasses import replace
import struct

from link_client_capture import Clients, Image, execute
from link_client_project import HOOKS, app, compile_object, leaf
from link_dynamic_tls_compare import evidence
from link_reference_tools import require, run


def library(number, *, moved=False, omit=False, extent=1):
    item = "absent" if omit else "item"
    pair = [f"{item}={number}", "other_item=28"]
    if moved:
        pair.reverse()
    source = HOOKS.replace("INITIAL", "1").replace("SPARE", "5").replace("INCREMENT", "1")
    source += f"__thread int {', '.join(pair)}; __thread int zeros[{extent}];"
    obj = compile_object(source, ["-ffunction-sections", "-fno-toplevel-reorder"])
    return Image(1, "library", (obj,), (3,), loader=True)


def client(field, *flags):
    obj = compile_object("""
int value(void);
extern __thread int item, zeros[];
int main(void) { return value()+item+zeros[0]; }
""", flags)
    relocations = run("readelf", "-Wr", "input.o")
    require(relocations.count("R_X86_64_"+field) == 2, ("wrong imported TLS model", relocations))
    return replace(app(2), objects=(obj,))


def check_client(c, n, field, *flags):
    snap = c.step(client(field, *flags), expected(n))
    # Bald relaxes both dynamic forms to IE. The independent reference
    # keeps the requested GD pair or descriptor.
    fresh = {"GOTTPOFF": {18}, "TLSGD": {16, 17}, "GOTPC32_TLSDESC": {36}}[field]
    for file, kinds in (("fresh", fresh), ("warm", {18})):
        rows = evidence((snap / file).read_bytes())[1]
        for symbol in (b"item", b"zeros"):
            found = {k for name, k in rows if name == symbol}
            require(found == kinds, ("wrong runtime TLS model", field, file, symbol, found))
    return snap


def offset(file, name):
    data = file.read_bytes()
    pos = evidence(data)[0][name][1]
    return struct.unpack_from("<Q", data, pos+8)[0]


def expected(n):
    return {0: (44, [6]), 2: (44+n, [6])}


def exercise(c):
    c.step(leaf(2), {})
    provider = c.step(library(8), {})
    c.step(app(0), {0: (44, [6])})
    pie = check_client(c, 8, "GOTTPOFF", "-fPIE")
    c.step(library(9), expected(9), routes=("patch",))
    c.step(library(9, omit=True), expected(9), action="withhold")
    moved = c.step(library(10, moved=True), expected(10))
    for file in ("fresh", "warm"):
        require(offset(provider / file, b"item") == offset(moved / file, b"other_item") and
                offset(provider / file, b"item") != offset(moved / file, b"item"),
                ("TLS variable did not move", file))
    c.step(library(11, moved=True), expected(11), routes=("patch",))
    c.step(library(11, moved=True, extent=12), expected(11))
    check_client(c, 11, "TLSGD")
    c.step(library(12), expected(12))
    check_client(c, 12, "GOTPC32_TLSDESC", "-mtls-dialect=gnu2")
    c.step(library(13), expected(13), routes=("patch",))
    return provider, pie, moved


def controls(c, tool, provider, pie, moved):
    trial = c.root / "redirected"
    trial.mkdir()
    (trial / "lib3.so").write_bytes((c.root / "0" / "warm").read_bytes())
    library = trial / "lib1.so"
    exe = trial / "app"
    src = (pie / "warm").read_bytes()
    exe.write_bytes(src)
    exe.chmod(0o700)

    def bad(snap, data, why):
        warm = snap / "warm"
        original = warm.read_bytes()
        require(original != data, "TLS mutation had no effect")
        try:
            warm.write_bytes(data)
            records = c.records[:int(snap.name)+1]
            run(tool, source="\n".join(records)+"\n", failure=why, timeout=120)
        finally:
            warm.write_bytes(original)

    # The two objects have the same size and type. Redirect the definition
    # in each layout to its neighbor, then redirect only one PIE request.
    for snap in (provider, moved):
        file = snap / "warm"
        data = bytearray(file.read_bytes())
        pos = evidence(bytes(data))[0][b"item"][1]
        struct.pack_into("<Q", data, pos+8, offset(file, b"other_item"))
        library.write_bytes(data)
        execute(exe, 72, [6])
        bad(snap, data, "different public TLS definitions")
    library.write_bytes((provider / "warm").read_bytes())
    syms, rows = evidence(src)
    changed = bytearray(src)
    struct.pack_into("<I", changed, rows[b"item", 18][0]+12, syms[b"zeros"][0])
    exe.write_bytes(changed)
    execute(exe, 44, [6])
    bad(pie, changed, "changed imported TLS caller or slot")
    print("Rejected two wrong TLS offsets and a redirected TPOFF64 request.")


def history(p, tool):
    c = Clients(p)
    with chdir(p.root):
        snapshots = exercise(c)
    c.replay(tool)
    controls(c, tool, *snapshots)
