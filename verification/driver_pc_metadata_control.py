"""Run the GNU control with a built Bald binary and PcHosts LEAN_PATH.

Usage: python3 verification/driver_pc_metadata_control.py path/to/bald
The observations here are on the final ELF, after empty removal.
"""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from proof_mir import check


FILES = r'''
import DriverPositiveExampleCommand
open LinkReference.Equivalence
def main : IO Unit := do
  IO.FS.writeBinFile "a.o" DriverPositiveExample.PC.first
  IO.FS.writeBinFile "b.o" LinkShared.second
  IO.FS.writeFile "args" (String.intercalate "\n" DriverRouteEvidence.Witness.args)
'''


def allocated(elf):
    table, = struct.unpack_from("<Q", elf, 40)
    width, count, names = struct.unpack_from("<HHH", elf, 58)
    sections = [struct.unpack_from("<IIQQQQ", elf, table + i * width) for i in range(count)]
    strings = sections[names][4]
    result = []
    for name, kind, flags, _, offset, size in sections:
        if flags & 2:
            label = elf[strings + name:].split(b"\0", 1)[0]
            result.append((label, kind, flags, size))
            if label == b".data":
                check(elf[offset:offset + size] == bytes([5, 6]), "data placement")
            if label == b".note.gnu.build-id":
                check(elf[offset:offset + 16] == struct.pack("<III4s", 4, 20, 3, b"GNU\0"), "SHA1 note")
    return result


def run(binary, folder):
    (folder / "Files.lean").write_text(FILES)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "Files.lean"], cwd=folder, check=True)
    args = (folder / "args").read_text().splitlines()
    pair = [(b".text", 1, 6, 9), (b".data", 1, 3, 2)]
    for extra, expected in [([], pair), (["--build-id=sha1"], [(b".note.gnu.build-id", 7, 2, 36)] + pair)]:
        subprocess.run(["ld.bfd", *args, *extra], executable=binary, cwd=folder, check=True)
        actual = allocated((folder / "out").read_bytes())
        check(actual == expected, (actual, expected))
        print("GNU", args + extra, actual)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        run(Path(sys.argv[1]).resolve(), Path(work))
