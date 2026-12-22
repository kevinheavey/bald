"""Compare the meaning of COFF relocations with what linkers write.

Each case is one field in a generated object: a relocation type, a symbol
and the field's initial contents. LLD and Bald link the object. Their image
gives the addresses, from which PeLinkRelocReplay computes each field again.
MinGW's GNU ld checks the types that only GNU as emits. Every type number up to 0x20 is tried on every machine.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import tempfile

REPLAY = Path(os.environ["LEAN_PATH"]) / "PeLinkRelocReplay"
MACHINES = {"x64": 0x8664, "i386": 0x14C, "arm64": 0xAA64}
CODE, DATA, BSS = 0x60500020, 0xC0500040, 0xC0500080
STEP = 16
# How many sites follow each other, so that P takes many values in a page.
LEAD = 0x1238
# Between the sites and `.far`. A branch on ARM64 cannot cross it.
GAP = 0x8000000
NEAR = (0, 1, 2, 8, 0x123, 0xFF0, 0x1008)
ABSOLUTE = (0, 8, 0x1234, 0xFFFF, 0x10000, 0x10002000, 0x7FFF0000, 0xFFFFFFF8)

# Instructions that each ARM64 type is meant for, with several addends.
ADR = [0x10000003 | (a & 3) << 29 | (a >> 2 & 0x7FFFF) << 5 for a in (0, 1, 8, 0x123, 0x1008, -8, -0x100000)]
ADD = [0x91000063 | a << 10 for a in (0, 1, 8, 0x123, 0xFFF)]
ACCESS = [w | a << 10 for w in (0x39400041, 0x79400041, 0xB9400041, 0xF9400041, 0x3DC00041, 0xBD400041) for a in (0, 1, 0xFFF)]
BRANCH = [0x14000000, 0x94000000, 0x94000004, 0x97FFFFFF]
ARM = {
    3: BRANCH, 4: [w | 1 << 31 for w in ADR], 5: ADR, 6: ADD, 7: ACCESS, 9: ADD, 10: ADD, 11: ACCESS,
    15: [0x54000001, 0xB4000043, 0x54FFFFE1], 16: [0x36080003, 0x3617FFE3],
}
PLAIN = [0, 1, 4, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF8]


def coff(machine, sections, symbols):
    """Sections are (name, flags, data or size, relocations). Symbols are
    (name, section counted from one or -1, value)."""
    out = bytearray(20 + 40 * len(sections))
    strings = bytearray(4)
    for i, (name, flags, data, relocs) in enumerate(sections):
        size, start = (data, 0) if isinstance(data, int) else (len(data), len(out))
        out += b"" if isinstance(data, int) else data
        table = len(out) if relocs else 0
        count = len(relocs)
        if count >= 0xFFFF:
            raise ValueError("too many cases for one section")
        for r in relocs:
            out += struct.pack("<IIH", *r)
        struct.pack_into("<8sIIIIIIHHI", out, 20 + 40 * i, name.encode(), 0, 0, size, start, table, 0, count, 0, flags)
    struct.pack_into("<HHIIIHH", out, 0, MACHINES[machine], len(sections), 0, len(out), len(symbols), 0, 0)
    for name, section, value in symbols:
        out += struct.pack("<IIIhHBB", 0, len(strings), value, section, 0, 2, 0)
        strings += name.encode() + b"\0"
    struct.pack_into("<I", strings, 0, len(strings))
    return bytes(out + strings)


class Image:
    def __init__(self, path):
        self.data = path.read_bytes()
        pe = struct.unpack_from("<I", self.data, 0x3C)[0]
        count, optional = struct.unpack_from("<H12xH", self.data, pe + 6)
        wide = struct.unpack_from("<H", self.data, pe + 24)[0] == 0x20B
        self.base = struct.unpack_from("<Q" if wide else "<I", self.data, pe + 24 + (24 if wide else 28))[0]
        self.reloc = struct.unpack_from("<II", self.data, pe + 24 + (112 if wide else 96) + 40)
        self.sections = []
        for i in range(count):
            name, size, rva, stored, offset = struct.unpack_from("<8sIIII", self.data, pe + 24 + optional + 40 * i)
            self.sections.append((name.rstrip(b"\0").decode(), rva, size, offset, stored))

    def find(self, name):
        """Number, address and size of a section."""
        for number, (n, rva, size, _, _) in enumerate(self.sections, 1):
            if n == name:
                return number, rva, size
        raise AssertionError(f"no section {name}")

    def read(self, rva, size):
        for _, start, _, offset, stored in self.sections:
            if start <= rva and rva + size <= start + stored:
                return self.data[offset + rva - start:offset + rva - start + size]
        raise AssertionError(f"no contents at {rva:#x}")

    def moves(self):
        """What the loader changes, as (address, kind)."""
        at, size = self.reloc
        found, end = [], at + size
        while at < end:
            page, block = struct.unpack("<II", self.read(at, 8))
            for entry in struct.unpack(f"<{(block - 8) // 2}H", self.read(at + 8, block - 8)):
                if entry >> 12:
                    found.append((page + (entry & 0xFFF), entry >> 12))
            at += block
        assert len(set(found)) == len(found), "repeated base relocation"
        return set(found)


# The symbols that cases use, as (name, section, value).
SYMBOLS = ([(f"near{v}", 2, v) for v in NEAR] + [("own", 1, 0x40), ("far", 4, 0x18)]
           + [(f"abs{v}", -1, v) for v in ABSOLUTE])
# GNU ld and Bald look for the DLL's entry point under these names.
ENTRY = [("DllMainCRTStartup", 1, 0), ("_DllMainCRTStartup@12", 1, 0)]
HOME = {1: ".site", 2: ".near", 4: ".far"}


def build(machine, cases):
    site = bytearray(LEAD + STEP * len(cases))
    relocs = []
    for i, (kind, symbol, word) in enumerate(cases):
        at = LEAD + STEP * i
        site[at:at + 8] = word.to_bytes(8, "little")
        relocs.append((at, symbol, kind))
    # Keep the size, and so the layout, the same for any choice of cases.
    site += bytes(0x40000 - len(site))
    return coff(machine, [(".site", CODE, site, relocs), (".near", DATA, bytes(0x1100), []),
                          (".gap", BSS, GAP, []), (".far", DATA, bytes(0x40), [])], SYMBOLS + ENTRY)


class Linker:
    def __init__(self, name, command, gnu, work):
        self.name, self.command, self.gnu, self.work = name, command, gnu, work

    def link(self, machine, base, cases, tag):
        """The image, or the error message."""
        stem = self.work / f"{self.name}-{self.gnu}-{machine}-{base:x}-{tag}"
        obj, out = stem.with_suffix(".obj"), stem.with_suffix(".dll")
        obj.write_bytes(build(machine, cases))
        if self.gnu:
            args = ["-m", {"x64": "i386pep", "i386": "i386pe"}[machine], "-shared", "--image-base", hex(base),
                    "--dynamicbase", "--enable-reloc-section", "--exclude-all-symbols", "-o", out, obj]
        else:
            args = [f"/machine:{machine}", "/dll", "/noentry", "/opt:noref,noicf", "/safeseh:no",
                    "/errorlimit:0", f"/base:{base:#x}", f"/out:{out}", obj]
        run = subprocess.run([*self.command, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        obj.unlink()
        if run.returncode:
            if run.returncode < 0:
                raise AssertionError(f"{self.name} crashed: {run.stdout}")
            return "\n".join(dict.fromkeys(run.stdout.replace(str(self.work), "").splitlines()))
        image = Image(out)
        out.unlink()
        return image


def expect(dialect, machine, image, cases):
    """The reference's answers for the addresses in an image."""
    _, start, _ = image.find(".site")
    lines = []
    for i, (kind, symbol, word) in enumerate(cases):
        _, section, value = SYMBOLS[symbol]
        if section < 0:
            place = (value - image.base, 1, *((-image.base, 0) if dialect == "gnu" else ("-", len(image.sections) + 1)))
        else:
            number, rva, _ = image.find(HOME[section])
            place = (rva + value, 0, rva, number)
        lines.append(" ".join(map(str, (dialect, machine, kind, image.base, start + LEAD + STEP * i, *place, 0, word))))
    run = subprocess.run([REPLAY], input="\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE, check=True)
    answers = run.stdout.splitlines()
    assert len(answers) == len(cases)
    return [a.split(" ", 1) for a in answers]


def every_case(dialect, machine):
    """Each type with each symbol and each field contents that suits it."""
    cases = []
    for kind in range(0x21):
        words = ARM.get(kind, PLAIN) if machine == "arm64" else PLAIN
        if (dialect, machine) != ("microsoft", "arm64") and 0x0F <= kind <= 0x13:
            words = [0, 1, 0x7F, 0xF0]
        for symbol in range(len(SYMBOLS)):
            # Sign extend for the types with a field of eight bytes.
            wide = (machine, kind) in {("x64", 1), ("x64", 0x0E), ("arm64", 0x0E)}
            for word in words:
                cases.append((kind, symbol, word | 0xFFFFFFFF << 32 if wide and word >> 31 else word))
    return cases


def describe(case):
    kind, symbol, word = case
    return f"type {kind:#x} to {SYMBOLS[symbol][0]} from {word:#x}"


def lld_differs(machine, case, answer):
    """Where LLD does something else. It checks the reach of branches only
    and cuts other values to the field, also the RVA of a symbol outside the
    image. It puts the addend of a branch back with OR, which LLVM's
    assembler avoids by refusing such addends.
    It never replaces ADR or ADRP by MOVZ, and refuses the type for no
    relocation as well as GNU's 64-bit relative type."""
    kind, _, word = case
    if answer[0] == "error":
        return any(s in answer[1] for s in ("does not fit", "out of range", "misaligned branch", "outside the image"))
    if machine == "arm64" and kind in (3, 15, 16):
        return bool(word & (0x3FFFFFF if kind == 3 else 0xFFFFE0 if kind == 15 else 0x7FFE0))
    if machine == "arm64" and kind in (4, 5) and answer[0] == "ok":
        return int(answer[1].split()[1]) >> 23 == 0x1A5
    return kind == 0 or (machine, kind) == ("x64", 0x0E)


def ld_differs(machine, case, answer):
    """GNU ld is here for the types that it treats in its own way. It
    refuses the byte address and the type for no relocation in a DLL, and
    writes the number of a section without its addend."""
    kind, _, word = case
    if kind == 0x0A and word & 0xFFFF:
        return True
    if gnu_bald_differs(machine, case, answer):
        return True
    if kind == 0x14 and word in (0x7FFFFFFF, 0x80000000):
        return True  # An overflow of S - P stays an error if A corrects it.
    return kind not in (0x0A, 0x0B, 0x0E, 0x10, 0x11, 0x12, 0x13, 0x14) and (machine != "i386" or kind not in (6, 7))


def gnu_bald_differs(machine, case, answer):
    """GNU ld refuses an i386 displacement whose addend overflows it. The
    processor would wrap. Bald does what each linker does."""
    return machine == "i386" and case[0] == 0x14 and case[2] in (0x7FFFFFFF, 0x80000000)


def bald_differs(machine, case, answer):
    """A branch goes through a thunk that Bald adds if it is out of reach,
    which a symbol at an odd address can be too."""
    return answer[0] == "error" and "branch" in answer[1]


def wrong_moves(linker, machine, case):
    """Whether a linker is known to leave out or add a base relocation, so
    that the field is wrong once the loader moves the image. LLD leaves
    out ADDR32 on ARM64. GNU ld adds them for absolute symbols and for
    fields relative to a section."""
    if linker.name == "lld":
        return (machine, case[0]) == ("arm64", 1)
    return linker.name == "ld" and (SYMBOLS[case[1]][1] < 0 or case[0] in (0x0A, 0x0B))


def compare(linker, dialect, machine, base, differs):
    """Check one linker, and return how many fields and refusals agreed.
    `differs` tells which cases it is known to treat in another way."""
    cases = every_case(dialect, machine)
    blank = linker.link(machine, base, [], "layout")
    assert isinstance(blank, Image), f"{linker.name}: {blank}"
    answers = expect(dialect, machine, blank, cases)
    where = f"{linker.name} {dialect} {machine} at {base:#x}"
    good = [c for c, a in zip(cases, answers) if a[0] in ("ok", "none") and not differs(machine, c, a)
            and not a[-1].endswith("fixed")]
    image = linker.link(machine, base, good, "good")
    assert isinstance(image, Image), f"{where}: {image[:2000]}"
    _, start, _ = image.find(".site")
    contents, moves, wrong = image.read(start, 0x40000), set(), []
    for i, (case, answer) in enumerate(zip(good, expect(dialect, machine, image, good))):
        at = LEAD + STEP * i
        want = case[2].to_bytes(8, "little") + bytes(8)
        if answer[0] == "ok":
            width, value, move = answer[1].split()
            want = int(value).to_bytes(int(width), "little") + want[int(width):]
            if move != "-":
                moves.add((start + at, int(move)))
        else:
            assert answer[0] == "none", f"{where}: {describe(case)}: {answer}"
        if contents[at:at + STEP] != want:
            wrong.append(f"{describe(case)}: {contents[at:at + 8].hex()}, expected {want[:8].hex()} ({answer})")
    assert not wrong, "\n".join([f"{where}: {len(wrong)} fields differ", *wrong[:40]])
    found = image.moves()
    known = {start + LEAD + STEP * i for i, case in enumerate(good) if wrong_moves(linker, machine, case)}
    found, moves = ({m for m in side if m[0] not in known} for side in (found, moves))
    assert found == moves, "\n".join([f"{where}: base relocations differ", *(
        f"{describe(good[(rva - start - LEAD) // STEP])}: {'extra' if (rva, move) in found else 'missing'} {move}"
        for rva, move in sorted(found ^ moves)[:40])])

    # One link for each reason to refuse a type, as an error stops the link.
    refused = {}
    for case, answer in zip(cases, answers):
        if answer[0] in ("refused", "error") and not differs(machine, case, answer):
            absolute = SYMBOLS[case[1]][1] < 0
            reason = answer[1].split("value")[0]
            refused.setdefault((case[0], absolute, reason), case)
    accepted = [f"{describe(case)}: {key[2]}" for key, case in refused.items()
                if isinstance(linker.link(machine, base, [case], "bad"), Image)]
    assert not accepted, "\n".join([f"{where}: {len(accepted)} refusals differ", *accepted[:40]])
    return len(good), len(refused)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lld = Linker("lld", [Path(os.environ["LLD_DIR"], "lld-link")], False, work)
        bald = Path(os.environ["BALD_DIR"], "lld-link")
        mine = Linker("bald", [bald], False, work)
        jobs = []
        for machine, bases in {"x64": (0x180000000, 0x10000000), "i386": (0x10000000,),
                               "arm64": (0x180000000, 0x10000000)}.items():
            for base in bases:
                jobs += [(lld, "microsoft", machine, base, lld_differs), (mine, "microsoft", machine, base, bald_differs)]
        gnu = {"x64": "x86_64-w64-mingw32-ld", "i386": "i686-w64-mingw32-ld"}
        for machine, base in (("x64", 0x180000000), ("x64", 0x10000000), ("i386", 0x10000000)):
            jobs.append((Linker("bald", [bald, "-flavor", "ld.bfd"], True, work), "gnu", machine, base, gnu_bald_differs))
            jobs.append((Linker("ld", [gnu[machine]], True, work), "gnu", machine, base, ld_differs))
        failed = []
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            runs = [(job, pool.submit(compare, *job)) for job in jobs]
        for (linker, dialect, machine, base, _), run in runs:
            if isinstance(run.exception(), AssertionError):
                failed.append(str(run.exception()))
                continue
            fields, refusals = run.result()
            print(f"{linker.name} {dialect} {machine} at {base:#x}: {fields} fields and {refusals} refusals agree")
        if failed:
            raise SystemExit("\n".join(failed))


if __name__ == "__main__":
    main()
