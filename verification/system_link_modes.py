"""Exercise the whole system claim and stage checks on identical ELF inputs in each driver mode."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from link_reference_tools import require
import selection_stage
import slot_stage
import system_link_meaning


def archive(root):
    """Use the exact files of the formal archive example."""
    source = Path(__file__).with_name("LinkArchiveFiles.lean").read_text()
    for key, path in (("caller", "c.o"), ("library", "lib.a")):
        number = int(re.search(rf"abbrev {key}Number : Nat := (0x[0-9a-f]+)", source)[1], 16)
        size = int(re.search(rf"def {key} : ByteArray := Literal.file (\d+)", source)[1])
        (root/path).write_bytes(number.to_bytes(size, "little"))


def run(root, *args, status=0):
    p = subprocess.run(args, cwd=root, capture_output=True, text=True)
    require(p.returncode == status, (args, p.returncode, p.stdout, p.stderr))
    return p.stdout


def check(root, tools, shows, driver, selector, effective, command):
    raw = ["--driver", driver, *selector, *command]
    label = " ".join(raw)
    survey = run(root, tools/"LinkReferenceCoveredMain", *raw)
    require(survey.startswith("covered\tsystem stages"), (label, survey))
    run(root, tools/"LinkReferenceLinker", *raw, "-o", "reference")
    require(run(root, tools/"SystemLinkMeaningMain", "reference", "--", *raw).startswith("means "), label)
    rows = selection_stage.report(root/driver, root, command, selector)
    require(rows is not None, label)
    (root/"report").write_text("".join("\t".join(map(str, row))+"\n" for row in rows))
    (root/"bald.parts").write_text(slot_stage.parts((root/"map").read_text()))
    for stage, path, answer in (("SelectionStageMain", "report", "fits:"), ("SlotStageMain", "bald", "enough "),
                                ("ContentsStageMain", "bald", "explains "), ("UnwindStageMain", "bald", "lists "),
                                ("SystemLinkMeaningMain", "bald", "means ")):
        result = run(root, tools/stage, path, "--", *raw)
        require(result.startswith(answer), (label, stage, result))
        if stage == "SlotStageMain":
            (root/"bald.parts").unlink()
    names = "_start,f"
    for flags in ([], ["--undefined-version"], ["--no-undefined-version"]):
        (root/"options").write_text(run(root, shows, names, "--driver", effective, *command, *flags))
        result = run(root, tools/"ArgumentStageMain", "options", names, *raw, *flags)
        require(result.strip() == "agrees", (label, flags, result))
    if "-static" in command:
        data = bytearray((root/"bald").read_bytes())
        call = data.index(bytes.fromhex("e809000000b83c00000031ff0f05"))
        data[call+1] ^= 1
        (root/"bad").write_bytes(data)
        (root/"bad.parts").write_text(system_link_meaning.parts((root/"map").read_text()))
        result = run(root, tools/"SystemLinkMeaningMain", "bad", "--", *raw, status=1)
        require(result.startswith("differs "), result)
    else:
        for path in ("bald", "reference"):
            require("unused.so" not in run(root, "readelf", "-d", path), (label, path))
    print(label, "covered, stages agree")


def overtaken(root, tools):
    """Stream 119. Compare the two archive policies independently, including one archive in a group."""
    for name, source in {
        "start": ".globl _start\n_start: call w; call c; ret",
        "w": ".globl w\n.weak f\nw: ret\nf: ret",
        "s": ".globl strong,f\n.p2align 3\nstrong:\nf: ret",
        "c": ".globl c\nc: ret\n.comm f,8,8",
    }.items():
        subprocess.run(["as", "--64", "-o", "audit-"+name+".o"], cwd=root, input=source+"\n", text=True, check=True)

    def loaded(*cmd):
        run(root, *cmd, "-o", "out")
        return any(line.endswith(" strong") for line in run(root, "nm", "out").splitlines())

    for order in ("swc", "wsc"):
        lib = order+".a"
        run(root, "ar", "rcs", lib, *("audit-"+n+".o" for n in order))
        for files in ([lib], ["--start-group", lib, "--end-group"]):
            command = ["-static", "audit-start.o", *files]
            # GNU ld does not rescan for COMMON replacing a weak definition. Bald can.
            for driver, expected in (("ld.bfd", (False, order == "swc", True)), ("ld.lld", (False, False, False))):
                raw = ["--driver", driver, *command]
                selected = (loaded(driver, *command), loaded(root/driver, *command),
                            loaded(tools/"LinkReferenceLinker", *raw))
                require(selected == expected, (raw, selected, expected))
                result = run(root, tools/"LinkReferenceCoveredMain", *raw)
                require(result.startswith("outside\t") and "weak, tentative and strong definitions of one name" in result,
                        (raw, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", type=Path)
    parser.add_argument("bald", type=Path)
    parser.add_argument("shows", type=Path)
    args = parser.parse_args()
    tools = args.tools.resolve()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        archive(root)
        for name in ("bald-elf", "ld.lld", "ld.bfd"):
            (root/name).symlink_to(args.bald.resolve())
        overtaken(root, tools)
        command = ["-static", "c.o", "lib.a"]
        subprocess.run(["gcc", "-x", "c", "-fPIC", "-fasynchronous-unwind-tables", "-c", "-o", "call.o", "-"],
                       cwd=root, check=True, text=True,
                       input="extern long f(void); long (*p)(void)=f; long call(void){return f()+p();}\n")
        subprocess.run(["gcc", "-x", "c", "-shared", "-nostdlib", "-fPIC", "-o", "unused.so", "-"],
                       cwd=root, check=True, text=True, input="int unused;\n")
        for driver, selector, effective in (
            ("bald-elf", [], "bald-elf"), ("ld.lld", [], "ld.lld"), ("ld.bfd", [], "ld.bfd"),
            ("bald-elf", ["--flavor", "ld.lld"], "ld.lld"), ("bald-elf", ["--flavor", "ld.bfd"], "ld.bfd"),
            ("ld.bfd", ["-flavor", "GNU"], "ld.lld"), ("ld.lld", ["--flavor", "ld.bfd"], "ld.bfd"),
        ):
            check(root, tools, args.shows.resolve(), driver, selector, effective, ["-shared", "--eh-frame-hdr", "--as-needed", "unused.so", "call.o"])
            check(root, tools, args.shows.resolve(), driver, selector, effective, command)
        survey = tools/"LinkReferenceCoveredMain"
        for driver in ("bald", "ld.lld", "ld.bfd"):
            raw = ["--driver", driver]
            gnu = driver == "ld.bfd"
            result = run(root, survey, *raw, "-static", "lib.a", "c.o", status=2 if gnu else 0)
            if gnu:
                require("undefined reference" in result, result)
            nested = run(root, survey, *raw, "--start-group", "--start-group", *command, "--end-group", "--end-group",
                         status=0 if gnu else 2)
            require(nested.startswith("covered") if gnu else "nested --start-group" in nested, nested)
            require(result.startswith("covered") == (driver != "ld.bfd"), (driver, result))
        (root/"quoted").write_text("'c\\.o' lib.a")
        require(run(root, survey, "--driver", "bald", "--flavor", "ld.lld", "-static", "@quoted").startswith("covered"), "quoted")
        require("c\\.o" in run(root, survey, "--driver", "bald", "-static", "@quoted", status=2), "literal")
        (root/"selector").write_text("--flavor ld.lld")
        for words in (["--flavor=ld.lld"], ["@selector"], ["-static", "-flavor", "ld.bfd"]):
            require("flavor" in run(root, survey, "--driver", "bald", *words, *command, status=2), words)


if __name__ == "__main__":
    main()
