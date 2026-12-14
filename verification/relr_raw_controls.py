"""Challenge a raw history with stale snapshots and changed source associations.

Static section metadata only locates bytes for these mutations. No symbol or
relocation information is sent to the verifier.
"""

import shutil

from relr_images import Elf, assemble, require

REJECT = "certificate rejected"
SPACING = "changed definition spacing"


def positions(elf):
    table, = [s for s in elf.sections if s["type"] == 2]
    return {s["name"]: (table["offset"] + i * table["entsize"], s)
            for i, s in enumerate(elf.symbols(table))}


def destination(image, symbol):
    _, sym = positions(image)[symbol]
    section = image.sections[sym["shndx"]]
    index = sym["value"] - section["addr"]
    require(0 <= index < section["size"], f"missing destination for {symbol}")
    return section["offset"] + index


def flip(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return changed


def controls(images, width, lane, emit):
    # The published output for revision 1 has both tables, even and odd
    # references and a lane of constants. Revision 2 moves the definitions.
    source, published, plain, gnu, packed = images[1]
    _, stale, wrong_plain, wrong_gnu, _ = images[2]
    out = source.parent / "edits"
    out.mkdir()
    emit("reject", source, stale, SPACING)
    emit("reject-gnu", source, wrong_gnu, SPACING)
    emit("reject-fresh", source, published, wrong_plain, SPACING)
    emit("reject-refusal", stale)
    emit("accept-gnu", source, gnu)
    emit("accept", source, plain)
    emit("accept", source, published)

    image = Elf(packed.read_bytes())
    raw = image.data
    syms = positions(image)
    north, east = syms["north"][0], syms["east"][0]

    def sample(label, data, reason=REJECT):
        require(data != raw, f"{label} did not change the image")
        path = out / f"{label}.elf"
        path.write_bytes(data)
        if reason:
            emit("reject", source, path, reason)
        else:
            emit("accept", source, path)
        return path

    # Preserve the whole set of symbol values while exchanging their
    # associations. Swapping complete rows preserves meaning.
    def swap(start, size):
        changed = bytearray(raw)
        a, b = north + start, east + start
        changed[a:a+size] = raw[b:b+size]
        changed[b:b+size] = raw[a:a+size]
        return changed

    sample("wrong-bases", swap(width, width))
    sample("symbol-order", swap(0, 24 if width == 8 else 16), None)
    sample("duplicate", raw[:east] + raw[north:north+4] + raw[east+4:], "ambiguous or missing north")
    sample("definition", flip(raw, syms["pivot"][0] + width), SPACING)
    sample("array-offset", flip(raw, east + width))
    sample("packed-addend", flip(raw, destination(image, "north")))
    sample("odd-destination", flip(raw, destination(image, "west")), None if width == 8 else REJECT)

    # Neither side can dictate the result independently. Changing a
    # constant in both files must succeed even though their bytes differ
    # from any original link. Every single-sided change must fail.
    literal = sample("constant", flip(raw, destination(image, "east")))
    modified = out / "inputs"
    shutil.copytree(source, modified)
    obj = modified / "east.o"
    data = Elf(obj.read_bytes())
    obj.write_bytes(flip(data.data, destination(data, "east")))
    emit("reject", modified, packed, REJECT)
    emit("reject-fresh", modified, literal, plain, REJECT)
    emit("accept", modified, literal)
    emit("stale", source, modified, packed)

    # Reassemble the original user with a new relocation symbol. Changing
    # the static addend by the opposite displacement preserves the word
    # across every layout. A one-byte error must invalidate the old image.
    owner = positions(Elf((source / "north.o").read_bytes()))
    distance = owner["pivot"][1]["value"] - owner["target"][1]["value"]
    require(distance > 0, "alias control requires distinct targets")
    code, _ = lane("west", 3, 0, width, [])
    require("target+0" in code, "missing target control")
    for off, mode in [(0, "reuse"), (1, "stale")]:
        dest = out / f"rebound-{off}"
        shutil.copytree(source, dest)
        assemble(dest, "west", code.replace("target+0", f"pivot-{distance + off}", 1), width)
        require((dest / "west.o").read_bytes() != (source / "west.o").read_bytes(), "unchanged reference")
        emit(mode, source, dest, packed)

    # Also mutate the reference alone in a fully valid initial group.
    emit("reject-fresh", source, published, literal, REJECT)
    # A refusal after the final source reversal must retain the entire
    # last file, including bytes irrelevant to loader equivalence.
    final = images[-1][1].read_bytes()
    at = 9  # EI_PAD
    altered = out / "final-padding.elf"
    altered.write_bytes(flip(final, at))
    emit("accept", images[-1][0], altered)
    emit("reject-refusal", altered)
