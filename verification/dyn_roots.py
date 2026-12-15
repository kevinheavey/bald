"""Compare pre-GC linkonce losses, special roots and GC to raw inputs and final ELF."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_gc_comdat import HERE, capture, observer


def build(root):
    # The debug walk also uses Live for two private scratch sets. Distinguish
    # its bookkeeping from real discoveries without changing the mark code.
    def record(crate, source):
        if crate == "bald-gc-state":
            debug = root / crate / "debug.rs"
            text = debug.read_text()
            if text.count("live.mark(target);") != 1 or source.count("pub fn mark(&self,") != 1:
                raise ValueError("debug walk observation site changed")
            for scratch in ("pending", "reached"):
                text = text.replace(scratch + ".mark(", scratch + ".mark_scratch(")
            debug.write_text(text.replace("live.mark(target);", """
                        let id = (u64::from(target.file().get()) << 32) | u64::from(target.section().get());
                        eprintln!("GC 1 0 {id}");
                        live.mark(target);"""))
            start = source.index("pub fn mark(&self,")
            end = source.index("\n    }", start) + 6
            raw = source[start:end].replace("fn mark(", "fn mark_scratch(")
            return capture(crate, source) + "\nimpl Live {\n" + raw + "\n}\n"
        return capture(crate, source)

    saved = observer.OBSERVED
    try:
        observer.OBSERVED = {"bald-gc-mark", "bald-gc-state"}
        return observer.build(root, record)
    finally:
        observer.OBSERVED = saved


def body(section, sym, data, flags="aw", directive=".globl", visibility=""):
    return f"""
.section {section},{flags if flags.startswith('"') else f'"{flags}"'}
{directive} {sym}
{visibility}
{sym}: .quad {data}
"""


def legacy(mode):
    main = body(".data.boot", "_start", "item")
    for label in ["t.__x86.get_pc_thunk.bx", "t.__i686.get_pc_thunk.bx", "t.item", "other"]:
        thunk = label.startswith("t.__")
        coalesce = mode == "ld.bfd" or thunk
        sec = ".gnu.linkonce." + label
        a = body(sec, "item", 101)
        b = body(sec, "item" if coalesce else "copy", 202, "awR")
        if label == "t.item":
            b += body(".gnu.linkonce.r.item", "tables", 303, "awR")
        for pair in [(a, b), (b, a)]:
            yield [main, *pair], "", []
    if mode != "ld.bfd":
        return
    for diff in ("", "visibility", "bind", "extra", "type", "count"):
        a = body(".gnu.linkonce.d.item", "item", 101, "awR", ".weak")
        b = body(".data.group", "item", 202, '"awGR",@progbits,item,comdat',
                 ".globl" if diff == "bind" else ".weak",
                 ".hidden item" if diff == "visibility" else "")
        if diff == "extra":
            b += ".globl special\nspecial: .quad 404\n"
        if diff == "type":
            b += ".type item,@object\n"
        if diff == "count":
            b += "local: .quad 404\n"
        for pair in [(a, b), (b, a), (b, a, a)]:
            yield [main, *pair], "", []


SCRIPT = """
SECTIONS {{
  . = 0x401000;
  {assign}
  .data : {{
    KEEP(*(.data.keep))
    KEEP(*(.data.pre*))
    *(.data.*)
    {expr}
  }}
}}
"""


def special(mode):
    names = ("owner", "provided", "unused", "keep", "prefix1", "prefix2", "other", "forced",
             "cli", "exported", "private", "protected", "unused_data", "dso_user", "dso_def")
    sections = "".join(body(".data." + n, n, i+1) for i, n in enumerate(names))
    sections += ".hidden private\n.protected protected\n.type unused_data,@object\n"
    for rhs in ("owner","owner + 2", "ABSOLUTE(owner)", "owner - owner"):
        assign = f"""
          alias = {rhs};
          unused_alias = unused + 4;
          PROVIDE(opt = provided);
          PROVIDE(unasked = other);
        """
        for use in ("7", "alias", "alias, opt"):
            main = body(".data.boot", "_start", use)
            yield [main, sections], SCRIPT.format(assign=assign, expr=""), ["-u", "forced"]
    for expr in ("QUAD(owner)", "BYTE(owner - owner)", "FILL(0xff)"):
        yield [body(".data.boot", "_start", "7"), sections], SCRIPT.format(
            assign="", expr=expr), []
    for flags in (["-u", "forced"], ["--defsym", "cli_alias=cli"], ["--init=forced", "--fini=cli"],
                  ["--export-dynamic-symbol=exported", "--export-dynamic-symbol=private",
                   "--export-dynamic-symbol=protected"], ["--dynamic-list-data"],
                  ["--dynamic-list=external"], ["lib.so"], ["lib.so", "--dynamic-list=external"],
                  ["lib.so", "--export-dynamic-symbol=exported"]):
        if mode == "ld.lld" and flags == ["--dynamic-list-data"]:
            continue
        yield [body(".data.boot", "_start", "7"), sections], "", flags


def metadata(mode):
    for rhs in ["7", "alive"]:
        boot = body(".data.root", "_start", rhs)
        versions = body(".data.api", "api_public", 1) + body(".data.alive", "alive", 2)
        versions += body(".data.local", "internal_only", 3)
        yield [boot, versions], "", ["-shared", "--version-script=version"]
    if mode != "ld.bfd":
        return
    for rhs in ["7", "debug_b"]:
        first = body(".data.root", "_start", 7) + body(".debug_a", "debug_a", rhs, "")
        second = body(".data.dead", "dead", 1) + body(".debug_b", "debug_b", "debug_c", "")
        second += body(".meta", "gone", 1, "")
        third = body(".debug_c", "debug_c", 7, "") + body(".debug_d", "debug_d", 7, "")
        yield [first, second, third], "", []
    for keep in ("", "KEEP(*(.meta))", "KEEP(*(.meta*))"):
        source = body(".data.root", "_start", 7)
        source += body(".meta", "meta", "hop", "") + body(".meta.other", "other", "dead", "")
        target = body(".more", "hop", "alive", "")
        target += body(".data.alive", "alive", 42) + body(".data.dead", "dead", 51)
        script = ("SECTIONS { . = 0x401000; .data : { *(.data.*) } .meta : { " + keep +
                  " *(.meta*) *(.more) } }")
        yield [source, target], script, []


def assemble(work, name, data):
    subprocess.run(["as", "--64", "-o", name], cwd=work, input=data, text=True, check=True)


def cases(root, linker, observed):
    tests = []
    for mode in ("ld.bfd", "ld.lld"):
        for objects, script, extra in [*metadata(mode), *legacy(mode), *special(mode)]:
            work = root / str(len(tests))
            work.mkdir(exist_ok=True)
            inputs = []
            for i, data in enumerate(objects):
                name = f"{i}.o"
                assemble(work, name, data)
                inputs.append(name)
            flags = ["--flavor", mode, "--gc-sections", "-e", "_start", "-o", "elf"]
            (work / "script").write_text(script)
            (work / "external").write_text("{ exp*; private; protected; };\n")
            (work / "version").write_text("ABI { global: api_*; _start; local: *; };\n")
            if script:
                flags += ["-T", "script"]
            if "lib.so" in extra:
                assemble(work, "lib.o", body(".data", "dso_def", "dso_user"))
                subprocess.run(["ld", "-shared", "-o", "lib.so", "lib.o"], cwd=work, check=True)
            flags.extend(inputs + extra)
            subprocess.run([linker, *flags], cwd=work, check=True)
            before = (work / "elf").read_bytes()
            (work / "elf").unlink()
            obs = subprocess.run([observed, *flags], cwd=work, text=True, stderr=subprocess.PIPE)
            if obs.returncode or (work / "elf").read_bytes() != before:
                raise ValueError(f"observation changed output in {work}")
            rows = obs.stderr.splitlines()
            if rows.count("COMDAT BEGIN") != 1:
                raise ValueError("missing pre-GC mask")
            prior = [r.split()[1] for r in rows if r.startswith("COMDAT ") and r != "COMDAT BEGIN"]
            (work / "prior").write_text(" ".join(prior))
            (work / "log").write_text("\n".join(r for r in rows if r.startswith("GC ")))
            (work / "options").write_text(" ".join(flags))
            tests.append(work)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynRootsReplay.lean",
                    *tests], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        cases(root, cli.parse_args().linker.resolve(strict=True), build(root))
