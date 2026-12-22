"""Compare Bald script parsing and evaluation with Lean for both linker personalities."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command
from link_probe import build_probe

HERE = Path(__file__).resolve().parent


def probe(work):
    exe = work / "probe"
    build_probe(HERE / "dyn_script_probe.rs", exe,
                {"bald_script_parse", "bald_script_expr", "bald_script_env"})
    ops = "+ - * / % << >> & | ^ && || == != < > <= >=".split()
    exprs = [f"foo {a} 137 {b} 7" for a in ops for b in ops]
    exprs.extend(f"{x} {op} {y}" for op in ops for x in ["foo","bar",".","ABSOLUTE(foo)"]
                 for y in ["0","5","foo","bar","ABSOLUTE(bar)"])
    exprs.extend(["(foo + 5) * 7", "foo + (5 * 7)", "MAX(foo, bar)", "MIN(bar, 3)", "foo ? 17 : 15",
                  "LOG2CEIL(ADDR(.data))", "1K + SIZEOF_HEADERS", "ALIGN(512)", "ALIGN(foo, 32)",
                  "(0 ? 8 : 12) * SIZEOF(.data)", "DEFINED(foo) ? 7 : missing", "5 + /* note */ 6",
                  "ADDR(.text) + SIZEOF(.text)", "ALIGNOF(.text)", "LOADADDR(.data)", "0xabc+7","2M",
                  "~foo", "-bar", "!foo", "0 ? 1 : 2 ? 3 : 4", "0xffffffffffffffff + 1"])
    with (work / "expressions").open("w") as out:
        subprocess.run([exe], input="\n".join(exprs)+"\n", stdout=out, text=True, check=True)


def fixtures(linker, work):
    lines = []
    for i in range(4):
        code = f"""
.text
.globl _start
_start:
.fill {8 + i},1,0x17
.section .custom,"a"
.balign 4
.fill {1 + i},1,0x33
.section .more,"a"
.balign 2
.quad 0x12
.section .payload.a,"a"
.byte {i + 1}
.section .payload.b,"a"
.balign 2
.short {7 + i}
.data
.balign 4
.long 0x4321
.bss
.space {1 + i}
"""
        if i % 2:
            a = code.index('.section .payload.a')
            b = code.index('.section .payload.b')
            c = code.index('.data', b)
            code = code[:a] + code[b:c] + code[a:b] + code[c:]
        for group in range(3):
            gc = group == 2
            obj = f"in{i}-{group}.o"
            source = code + ('.section .dead,"a"\n.long 0xdead\n' if gc else '')
            source += '.section .removed,"a"\n.long 0x123456\n'
            subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True, cwd=work)
            for bump in [0, 1]:
                choices = [
                    ".payload*", "SORT_BY_ALIGNMENT(.payload*)",
                    "SORT_BY_NAME(.payload*)", ".payload.b .payload.a",
                    "REVERSE(.payload*)", "SORT_BY_ALIGNMENT(SORT_BY_NAME(.payload*))",
                    "SORT_BY_NAME(SORT_BY_ALIGNMENT(.payload*))", "SORT(.payload*)",
                ]
                extra = ["", "*(.custom) ", "KEEP(*(.custom .more)) "][group]
                holds = f"{extra}KEEP(*({choices[2 * i + bump]}))"
                # Keep the original input alignments for sorting. Override
                # placement only and check the exact bytes in the new gaps.
                sub = " SUBALIGN(8)" if bump else ""
                fill = " =0x00123456" if bump else ""
                change = "FILL(0x00ab0012)" if bump else ""
                script = f"{i}-{group}-{bump}.ld"
                base = 0x400000 + i * 0x10000
                banked = gc and bump
                memory = f"""MEMORY {{
  ROM (rx) : ORIGIN = {base:#x}, LENGTH = 12K
  RAM (rw) : ORIGIN = {base + 0x4000:#x}, LENGTH = 16K
}}
""" if banked else ""
                if banked and i % 3 == 1:
                    memory = memory.replace(f"{base + 0x4000:#x}", "ORIGIN(ROM) + LENGTH(ROM) + 4K")
                    memory = memory.replace("16K", "MIN(16K, 1 << 15)")
                rom, ram = (" >ROM", " >RAM") if banked else ("", "")
                if banked and i % 2:
                    ram += " AT>ROM"
                address = "ORIGIN(ROM)" if banked else hex(base)
                data_at = "ORIGIN(RAM)" if banked else "."
                value = "LENGTH(RAM)" if banked else "0x1030407090"
                if banked and i % 2:
                    value = "LOADADDR(.data)"
                if banked and i % 3 == 2:
                    memory += 'REGION_ALIAS("FLASH", ROM); REGION_ALIAS("WORK", RAM);\n'
                    ram = ram.replace(">RAM", ">WORK").replace("AT>ROM", "AT>FLASH")
                    data_at = "ORIGIN(WORK)"
                    value = value.replace("LENGTH(RAM)", "LENGTH(WORK)")
                (work / script).write_text(f"""/* Generated test input */
{memory}SECTIONS {{
  .text {address} + {bump} * 4096 : {{
    start = .; KEEP({"in*.o" if bump else "*"}(.text)) end = .;
    ASSERT(end > start, "missing text");
    delta = end - start; scaled = 2; scaled += 3;
    shifted = . + 6 * 8;
    stored = ABSOLUTE(.); endabs = ABSOLUTE(end);
    more = end + 11; eq = 5 > 3;
  }}{rom}
  .empty : {{ *(.never) }}
  /DISCARD/ : {{ *(.removed) }}
  outside = ADDR(.text) + 1;
  length = SIZEOF(.text);
  .rodata ALIGN(64) : ALIGN(1 << 6){sub} {{
    {holds}
    BYTE(0xcd) SHORT(ALIGNOF(.rodata) + 0x236b)
    rpos = ABSOLUTE(.);
  }}{rom}{fill}
  .data ALIGN({data_at} + (SIZEOF(.text) > 9 ? 7 : 2), 64) : {{
    KEEP(*(.data)) {change}
    . += {3+i};
    LONG(0x98abcd) QUAD({value})
    cross = ADDR(.text) + 8;
    crossdelta = . - start;
    again = ADDR(.data) + 1; absval = ABSOLUTE(9);
  }}{ram}
  .bss ALIGN(8) : {{ KEEP(*(.bss)) }}{ram}
}}
""")
                failed = (work / script).read_text().replace("end > start", "end < start")
                (work / "failed.ld").write_text(failed)
                for mode in ["ld.bfd", "ld.lld"]:
                    name = f"out{len(lines)}"
                    command = [linker, "--flavor", mode, "-static", "-z", "norelro"]
                    if mode == "ld.bfd":
                        command.append("--no-warn-rwx-segments")
                    if gc:
                        command.append("--gc-sections")
                    bad = subprocess.run([*command, "-T", "failed.ld", "-o", "failed", obj],
                                         cwd=work, stderr=subprocess.PIPE, text=True)
                    if bad.returncode == 0 or "missing text" not in bad.stderr:
                        raise ValueError(f"expected failed ASSERT for {mode}: {bad.stderr}")
                    subprocess.run([*command, "-T", script, "-o", name, obj], cwd=work, check=True)
                    lines.append(f"{name} {mode} {obj} {script} {int(gc)}")
    print(f"Script ASSERT: {len(lines)} expected native failures")
    (work / "manifest").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        probe(root)
        fixtures(args.linker.resolve(), root)
        subprocess.run([*lean_command("DynScriptReplay"), root], check=True)
