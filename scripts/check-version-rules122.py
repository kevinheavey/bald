"""Exercise ELF version selection with Bald, GNU ld and the pinned LLD on x86-64.

Run with python3 scripts/check-version-rules122.py target/ci-test/bald
after compiling the dependencies of SelectionStageMain on LEAN_PATH.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from reference_lld import reference_lld

VERIFICATION = Path(__file__).resolve().parents[1] / "verification"
sys.path.insert(0, str(VERIFICATION))
import selection_stage  # noqa: E402


# Distinct, overlapping patterns: GNU ld rejects the same pattern in opposite
# scopes across nodes. GNU prefers the global match, LLD the later node.
RULES = """V { global: n; pl*; pick; hidden; local: plot; };
W { local: p*; d; };
"""

SOURCE = r"""
.text
.macro def name
.globl \name
.type \name,@function
\name: ret
.endm
def old
{protection}
.symver old,{name},remove
def current
.symver current,d@@V,remove
def plain
def pick
def plot
def hidden
.hidden hidden
def unmatched
.section .note.GNU-stack,"",@progbits
"""


def exports(report):
    """Keep multiplicity and visibility, ignoring layout and version markers."""
    symbols = []
    for line in report.splitlines():
        fields = line.split()
        if not fields or not fields[0].removesuffix(":").isdigit() or fields[0] == "0:":
            continue
        _, _, _, kind, binding, visibility, section, name = fields
        if section == "ABS" and name in ("V", "W", "V@@V", "W@@W"):
            continue
        if kind != "FUNC" or binding != "GLOBAL" or not section.isdigit():
            raise ValueError(f"unexpected dynamic symbol: {line}")
        symbols.append((name, visibility))
    return sorted(symbols)


def check_selection(work, flavor, args, rows, mutate):
    """Read Bald's real trace, map and symbols through Chosen.Fits."""
    command = ["lean", "--run", VERIFICATION / "SelectionStageMain.lean",
               "report", "--", "--driver", "bald", "--flavor", flavor, *args]

    # GNU's static table spells default definitions with @@V. The report
    # reader asks for the base name and can infer these homes from Lean.
    # No other home (in particular n@V) may be supplied by that fallback.
    aliases = {row[1].removesuffix("@@V") for row in rows
               if row[0] == "symbol" and row[1] in ("n@@V", "d@@V")}

    def judge(data, failure=None):
        (work / "report").write_text("".join("\t".join(map(str, row)) + "\n" for row in data))
        result = subprocess.run(command, cwd=work, text=True, capture_output=True)
        status, message = (1, f"differs {failure}:") if failure else (0, "fits:")
        if result.returncode != status or not result.stdout.startswith(message):
            raise AssertionError(f"{flavor} expected {message} got {result.stdout} {result.stderr} in {data}")

        if not failure:
            match = re.search(r"(\d+) not shown, .*; (.*)", result.stdout)
            if not match or int(match[1]) != len(aliases) or set(match[2].split()) != aliases:
                raise AssertionError(f"{flavor} unexpected unread homes: {result.stdout}")

    judge(rows)
    if not mutate:
        return

    def replace(old, changed, failure="exports"):
        if rows.count(old) != 1:
            raise AssertionError(f"expected one {old} in {rows}")
        judge([changed if row == old else row for row in rows], failure)

    replace(("export", "n", "V", 1), ("export", "n", "V", 0))
    replace(("export", "n", "V", 1), ("export", "n", "W", 1))
    protected, = (row for row in rows if row[:2] == ("symbol", "n@V") and row[5] == 3)
    replace(protected, (*protected[:5], 0, protected[6]), "visibility")
    # Opposite decisions for the same overlapping patterns.
    plain = ("export", "plain", "V", 0)
    if flavor == "ld.bfd":
        judge([row for row in rows if row != plain], "exports")
    else:
        judge([*rows, plain], "exports")


def check(work, bald, name, visibility):
    protection = ".protected old" if visibility == "PROTECTED" else ""
    source = SOURCE.format(name=name, protection=protection)
    subprocess.run(["as", "--64", "-o", "input.o"], cwd=work, input=source, text=True, check=True)
    args = ["-shared", "--version-script=rules.map", "input.o"]
    for flavor, reference in (("ld.bfd", "ld.bfd"), ("ld.lld", reference_lld("ld.lld"))):
        wanted = [(name, visibility), ("pick@@V", "DEFAULT"), ("unmatched", "DEFAULT")]
        if flavor == "ld.bfd":
            # Only LLD lets W's exact local take the default definition d@@V.
            wanted.extend([("plain@@V", "DEFAULT"), ("d@@V", "DEFAULT")])
        image = work / "reference.so"
        image.unlink(missing_ok=True)
        subprocess.run([reference, *args, "-o", image], cwd=work, check=True)
        rows = selection_stage.report(bald, work, args, ("--flavor", flavor))
        if rows is None:
            raise AssertionError(f"Bald refused {flavor} {name} {visibility}")
        for output in (image, work / "bald"):
            report = subprocess.check_output(["readelf", "-W", "--dyn-syms", output], text=True,
                                             env={**os.environ, "LC_ALL": "C"})
            if exports(report) != sorted(wanted):
                raise AssertionError(f"{output} {flavor} expected {wanted} in {report}")
        check_selection(work, flavor, args, rows, name == "n@V" and visibility == "PROTECTED")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "rules.map").write_text(RULES)
        for name, visibility in (("n@V", "PROTECTED"), ("n@@V", "PROTECTED"), ("n@V", "DEFAULT")):
            check(work, args.bald.absolute(), name, visibility)
    print("Version selection passed for 6 Bald links and 6 reference links. Rejected 8 report mutations.")


if __name__ == "__main__":
    main()
