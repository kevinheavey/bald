#!/usr/bin/env python3
"""Write a Lean module that shows a small PE file to the kernel.

  LEAN_PATH=MODULES python3 show_pe_file.py FILE NAME < COMMENT > PeLinkShownNAME.lean

MODULES has PeLinkConfirm and PeLinkImageRuntime compiled. The module has the bytes of FILE, what Windows reads in it, and `formed`, which proves that. Proofs about
finished files use it for examples: see "Examples for PE files" in clanker-docs/aeneas.md. COMMENT says what the file is and how to make it.
Not for files with thread-local data, a load configuration or resources.

check-lean-formats.py runs every pe_link_*.py as a test, so the name differs."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

WIDTH = 158


def pieces(data):
    """The bytes as text and runs, so that the kernel finds each quickly."""
    out, text, at = [], [], 0

    def flush():
        out.extend(f".text [{','.join(map(str, text[i:i+40]))}]" for i in range(0, len(text), 40))
        text.clear()
    while at < len(data):
        end = at
        while end < len(data) and data[end] == data[at]:
            end += 1
        if end-at >= 24:
            flush()
            out.append(f".run {end-at} {data[at]}")
        else:
            text += data[at:end]
        at = end
    flush()
    return "[" + ",\n  ".join(out) + "]"


def view(data):
    """What the Lean linker's reader finds."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder, "Probe.lean")
        path.write_text("import PeLinkConfirm\nimport PeLinkImageRuntime\nopen PeLink\nset_option maxRecDepth 100000\n"
                        f"def pieces : List PeLink.Meaning.Confirm.Piece := {pieces(data)}\ndef file := PeLink.Meaning.Confirm.fileOf pieces\n"
                        '#eval (examine file).toOption.map (·.1.1)\n#eval IO.println (match examine file with | .error e => e | .ok _ => "fine")\n')
        out = subprocess.run(["lean", path], stdout=subprocess.PIPE, text=True).stdout
    if not out.rstrip().endswith("fine"):
        sys.exit(out)
    text = re.sub(r"\s+", " ", out[out.index("{"):out.rindex("}")]).replace("#[ {", "#[{").replace("PeLink.", "")
    text = re.sub(r"\b(ImportName|ExportTarget|Machine)\.", "", text)
    return re.sub(r"(?<=[ (,\[])(named|ordinal|address|forward|x64|i386|arm64)(?= (?!:=)|,)", r".\1", text)


class File:
    def __init__(self, data):
        self.data = data
        pe = self.at(60, 4)
        self.optional = pe+24
        self.width = 8 if self.at(pe+24, 2) == 0x20b else 4
        rows = self.optional+self.at(pe+20, 2)
        self.sections = [(self.at(p+12, 4), self.at(p+8, 4), self.at(p+20, 4)) for p in range(rows, rows+40*self.at(pe+6, 2), 40)]

    def at(self, place, size):
        return int.from_bytes(self.data[place:place+size], "little")

    def place(self, address):
        return next(place+address-start for start, size, place in self.sections if start <= address < start+size)

    def read(self, address, size):
        return self.at(self.place(address), size)

    def text(self, address):
        place = self.place(address)
        return self.data[place:self.data.index(0, place)].decode()

    def directory(self, number):
        place = self.optional+80+4*self.width+8*number
        return self.at(place, 4), self.at(place+4, 4)

    def spots(self, number, stride, lookup, title, slots):
        """Where the rows of an import directory lead to."""
        out, row = [], self.directory(number)[0]
        while row and self.read(row+title, 4):
            table, entries = self.read(row+lookup, 4), []
            while entry := self.read(table+self.width*len(entries), self.width):
                entries.append(str(entry))
            out.append(f"(⟨{table},[{','.join(entries)}],{self.read(row+title, 4)}⟩,{self.read(row+slots, 4)})")
            row += stride
        return "[" + ",".join(out) + "]"

    def titles(self):
        """Where the export directory leads to."""
        start, size = self.directory(0)
        if not start:
            return "none"
        base, count, named, addresses, names, places = (self.read(start+k, 4) for k in (16, 20, 24, 28, 32, 36))
        targets = []
        for address in (self.read(addresses+4*i, 4) for i in range(count)):
            target = f'some (.forward "{self.text(address)}")' if start <= address < start+size else f"some (.address {address})"
            targets.append(f"({target if address else 'none'},{address})")
        rows = [f'(("{self.text(at)}",{self.read(places+2*i, 2)}),{at})' for i in range(named) for at in [self.read(names+4*i, 4)]]
        return f"some ⟨{base},{self.read(start+12, 4)},{addresses},\n    [{','.join(targets)}],\n    {names},{places},[{','.join(rows)}]⟩"


def fold(words, first, indent):
    lines, line = [], first
    for word in words:
        if len(line+word.rstrip()) > WIDTH:
            lines.append(line.rstrip())
            line = indent
        line += word
    return "\n".join([*lines, line])


def module(data, name, comment):
    file, text = File(data), view(data)
    start, handles, title = (text.index(word) for word in ("imports := ", "handles := ", "exportName := "))
    rows = re.split(r"(?<=\}), (?=\{ library)", text[start+len("imports := #["):handles].rstrip(", ")[:-1])
    places = [word for word in text[handles+len("handles := #["):title].rstrip(", ")[:-1].split(", ") if word]
    now = [row for row in rows if "delayed := false" in row]
    later = [f"({row},{place})" for row, place in zip([row for row in rows if "delayed := true" in row], places, strict=True)]
    # Lean wants the fields of a structure no further to the left than the first one.
    words = re.split(r"(?<=, )(?=\w+ := |\{ )", text[1:start].strip()+" imports := (now ++ later.map (·.1)).toArray, handles := (later.map (·.2)).toArray, "+text[title:].strip())
    whole, depth = [""], 0
    for word in words:
        whole[-1] += word
        depth += word.count("{")-word.count("}")
        if depth == 0:
            whole.append("")
    entry = re.search(r"entry := some (\d+)", text)
    called = re.search(r'exportName := some ("[^"]*")', text)
    if not entry:
        sys.exit("a file without an entry point")
    exports = ("view.directory 0 = (0,0) ∧ view.exports.toList = []" if not called else
               f"Confirm.Exporting (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) (view.directory 0) {called[1]} view.exports.toList (titles.get rfl)")
    decide = "(by decide +kernel)"
    return f"""import PeLinkConfirm

/-! {comment.strip()} [show_pe_file.py](show_pe_file.py) wrote this module. -/
namespace PeLink.Meaning.Shown{name}
open CoreLink
set_option maxRecDepth 100000

def pieces : List Confirm.Piece := {pieces(data)}
def file : ByteArray := Confirm.fileOf pieces

def now : List Import := [{(","+chr(10)+"  ").join(now)}]
def later : List (Import × Nat) := [{(","+chr(10)+"  ").join(later)}]
def view : View := {{
{fold(whole, "  ", "  ")} }}

/-- Where the tables of the file lead to. -/
def soon : List (Confirm.Spot × Nat) := {file.spots(1, 20, 0, 12, 16)}
def late : List (Confirm.Spot × Nat) := {file.spots(13, 32, 16, 4, 12)}
def titles : Option Confirm.Titles := {file.titles()}

/-- The import directory, row by row. -/
theorem rows : Confirm.Table (Confirm.Soon (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) view.machine.width (view.directory 12)) (view.mapped file)
    (Confirm.byteAt view (Confirm.look pieces)) 20 (view.directory 1) now soon := by decide +kernel

/-- **Windows reads the file as `view` says.** -/
theorem sound : Sound file view :=
  Confirm.sound {file.at(60, 4)} now later soon late titles {' '.join([decide]*6)}
    {' '.join([decide]*3)} (show (view.mapped file).Allows (·.execute) {entry[1]} 1 by decide +kernel) {decide} rows {decide}
    {decide} (show {exports} by
      decide +kernel) {' '.join([decide]*6)}

theorem formed : Formed (Confirm.read file view) (Confirm.runtime view) file := Confirm.formed sound {' '.join([decide]*4)}

#print axioms formed
end PeLink.Meaning.Shown{name}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file", type=Path)
    parser.add_argument("name")
    args = parser.parse_args()
    print(module(args.file.read_bytes(), args.name, sys.stdin.read()), end="")


if __name__ == "__main__":
    main()
