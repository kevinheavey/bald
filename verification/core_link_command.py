"""Compare response files with linkers, which name each input they cannot open."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

from link_reference_tools import require, run

REPLAY = Path(os.environ["LEAN_PATH"], "CoreLinkReplay")
LLD = Path(os.environ["LLD_DIR"])
# How each linker reports an input. LLD leaves out empty names.
LINKERS = {
    "gnu": [([shutil.which("ld.bfd")], r"ld\.bfd: cannot find (.*): No such file or directory$", True),
            ([LLD / "ld.lld", "--error-limit=0"], r"ld\.lld: error: cannot open (.*): No such file or directory$", False)],
    "windows": [([LLD / "lld-link", "/errorlimit:0"],
                 r"lld-link: error: could not open '(.*)': No such file or directory$", False)],
}


def ours(style, *args, **options):
    rows = run(REPLAY, style, *args, **options)
    return None if rows is None else ["".join(chr(int(c)) for c in row.split()) for row in rows.splitlines()]


def theirs(command, pattern, *args):
    ran = subprocess.run([*command, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = ran.stdout.decode()
    names = re.findall(pattern, text, re.MULTILINE)
    require(len(names) == text.count("No such file"), (command, text))
    return names


def compare(item):
    number, style, data = item
    path = f"@{style}{number}"
    Path(path[1:]).write_bytes(data)
    mine = ours(style, path)
    for command, pattern, empty in LINKERS[style]:
        got = theirs(command, pattern, path)
        require(got == [a for a in mine if a or empty], (style, data, mine, got))
    return len(mine)


def texts():
    fixed = ['aa "b b" "" c\\ d "e""f" g\\\\h "i\\"j" \'k \\\\ l\' m"n"o', '"open', "'open", 'a\\\\"b c\\\\\\"d', '""a"" """b"""',
             "\ta\r\nb\n\nc  ", "é \"ü ß\""]
    chooser = random.Random(1)
    # An escaped line break would put one name on two lines, so the last
    # word of each file stops a final backslash from reaching it.
    loose = ["".join(chooser.choices('ab"\'\\ \t', [4, 2, 4, 1, 5, 2, 1], k=chooser.randrange(1, 40))) + "z" for _ in range(300)]
    return fixed + loose


def files():
    """Nested files, names that do not open, encodings and cycles."""
    Path("inner").write_text("x 'y z' @absent")
    Path("outer").write_text("a @inner b")
    Path("cycle").write_text("@cycle")
    want = ["first", "a", "x", "y z", "@absent", "b", "last"]
    require(ours("gnu", "first", "@outer", "last") == want, "nested files")
    for command, pattern, _ in LINKERS["gnu"]:
        require(theirs(command, pattern, "first", "@outer", "last") == want, command)
    # LLD keeps these two inside a word.
    Path("spaces").write_text("a\fb\vc")
    command, pattern, _ = LINKERS["gnu"][0]
    require(ours("gnu", "@spaces") == theirs(command, pattern, "@spaces") == ["a", "b", "c"], "form feed")
    ours("gnu", "@cycle", failure="nested too deeply")
    Path("latin").write_bytes(b"\xe9")
    ours("gnu", "@latin", failure="latin is not UTF-8 text")
    text = 'a "b c" \u00e9 \U0001f600'
    [(command, pattern, _)] = LINKERS["windows"]
    for encoding, mark in (("utf-16-le", b"\xff\xfe"), ("utf-16-be", b"\xfe\xff"), ("utf-8", b"\xef\xbb\xbf"), ("utf-8", b"")):
        Path("encoded").write_bytes(mark + text.encode(encoding))
        want = ["a", "b c", "\u00e9", "\U0001f600"]
        require(ours("windows", "@encoded") == want, encoding)
        require(theirs(command, pattern, "@encoded") == want, (encoding, command))


def main():
    missing = [str(c[0]) for rows in LINKERS.values() for c, _, _ in rows if not c[0] or not Path(c[0]).is_file()]
    if missing:
        sys.exit(f"missing linkers: {missing}")
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        jobs = [(i, style, text.encode()) for style in LINKERS for i, text in enumerate(texts())]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            words = sum(pool.map(compare, jobs))
        files()
    print(f"split {len(jobs)} response files into {words} arguments as three linkers do")


if __name__ == "__main__":
    main()
