"""What the object that C2 generated for a /LTCG link holds near a symbol: `c2_object.py FILE NAME`."""
import re
import struct
import sys
from pathlib import Path


def sections(data):
    """Each section as a row: its size, COMDAT rule, what it is associated with, its symbols and first relocations."""
    big = data[:4] == b"\0\0\xff\xff"
    count, table, total = struct.unpack_from("<III", data, 44) if big else (struct.unpack_from("<H", data, 2) + struct.unpack_from("<II", data, 8))
    head, width = (56, 20) if big else (20, 18)
    strings = table+total*width

    def long(at):
        return data[at:data.index(b"\0", at)].decode("latin-1")
    symbols, held, rules, at = {}, {}, {}, 0
    while at < total:
        row = data[table+at*width:table+(at+1)*width]
        name = long(strings+struct.unpack_from("<I", row, 4)[0]) if row[:4] == b"\0\0\0\0" else row[:8].rstrip(b"\0").decode("latin-1")
        section, _, storage, more = struct.unpack_from("<iHBB" if big else "<hHBB", row, 12)
        symbols[at] = (name, section, storage)
        if storage == 3 and more and section > 0:
            extra = data[table+(at+1)*width:table+(at+2)*width]
            rules[section] = (extra[14], struct.unpack_from("<H", extra, 12)[0] | struct.unpack_from("<H", extra, 16)[0] << 16 if big else
                              struct.unpack_from("<H", extra, 12)[0])
        else:
            held.setdefault(section, []).append(f"{name} ({storage})")
        at += 1+more
    for number in range(1, count+1):
        name, _, _, size, raw, first, _, relocations, _, flags = struct.unpack_from("<8sIIIIIIHHI", data, head+(number-1)*40)
        name = name.rstrip(b"\0").decode("latin-1")
        if name.startswith("/") and name[1:].isdigit():
            name = long(strings+int(name[1:]))
        words = [str(number), name, f"{size} bytes"]
        if number in rules and flags & 0x1000:
            rule, other = rules[number]
            words.append(f"COMDAT {rule}" + (f" with {other}" if rule == 5 else ""))
        words += held.get(number, [])[:4]
        if name.startswith(".debug$S"):
            words.append("holds " + " ".join(hex(kind) for kind in records(data[raw:raw+size])))
            words += [f"-> {symbols[index][0]} (section {symbols[index][1]})" for n in range(min(relocations, 3))
                      for index in [struct.unpack_from("<I", data, first+n*10+4)[0]]]
        yield ", ".join(words)


def records(data, limit=6):
    """The kinds of the subsections, and of the first records of the symbols."""
    at = 4
    while at+8 <= len(data) and limit > 0:
        kind, size = struct.unpack_from("<II", data, at)
        yield kind
        record, end = at+8, at+8+size
        while kind == 0xF1 and record+4 <= end and limit > 0:
            yield struct.unpack_from("<H", data, record+2)[0]
            record += 2+struct.unpack_from("<H", data, record)[0]
            limit -= 1
        at, limit = end+3 & ~3, limit-1


def odd(row):
    """Whether a debug section is not with the section that its first relocation names."""
    about, first = re.search(r"COMDAT 5 with (\d+),", row), re.search(r"\(section (\d+)\)", row)
    return row.split(", ")[1] == ".debug$S" and "holds 0xf1 0x1101" not in row and first is not None and (about is None or about[1] != first[1])


def around(path, name, near=1, limit=80):
    rows = list(sections(Path(path).read_bytes()))
    word = re.compile(rf"(^|[ >]){re.escape(name)}([ ,]|$)")
    hits = [i for i, row in enumerate(rows) if word.search(row)]
    # First the debug sections, for whose sake this is asked.
    hits.sort(key=lambda i: (not odd(rows[i]), ".debug$S" not in rows[i], i))
    shown = list(dict.fromkeys(j for i in hits for j in range(max(0, i-near), min(len(rows), i+near+1))))
    strange = [row for row in rows if odd(row)]
    return [f"{len(rows)} sections, {len(hits)} with {name}", *(rows[j][:400] for j in shown[:12]),
            f"{len(strange)} debug sections are about another section than theirs", *(row[:400] for row in strange[:limit])]


if __name__ == "__main__":
    print(*around(*sys.argv[1:3]), sep="\n")
