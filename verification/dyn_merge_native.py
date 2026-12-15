"""Link and replay x86-64 section contributions against original object files."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE, build_probe


RULES = [
    (".exec", ".text.startup.*", "keep"),
    (".exec", ".text*", "byName"),
    (".pool", ".rodata*", "byAlignName"),
    (".mut", ".data.rel.ro*", "byAlign"),
    (".mut", ".data*", "byNameAlign"),
    (".tls", ".tdata*", "keep"),
    (".tlszero", ".tbss*", "keep"),
    (".zero", ".bss*", "keep"),
    ("/DISCARD/", ".lose*", "keep"),
]


def script(root):
    groups = {}
    for out, stem, order in RULES:
        pattern = {
            "keep": stem,
            "byName": f"SORT_BY_NAME({stem})",
            "byAlign": f"SORT_BY_ALIGNMENT({stem})",
            "byNameAlign": f"SORT_BY_NAME(SORT_BY_ALIGNMENT({stem}))",
            "byAlignName": f"SORT_BY_ALIGNMENT(SORT_BY_NAME({stem}))",
        }[order]
        groups.setdefault(out, []).append(f"*({pattern})")
    script = ["SECTIONS { . = 0x401000;"]
    script += [(". = ALIGN(4096); " if name == ".mut" else "")+name+" : { "+" ".join(clauses)+" }" for name,clauses in groups.items()]
    (root/"order.ld").write_text("\n".join([*script, "}"]))
    (root/"rules").write_text("\n".join(" ".join(t) for t in RULES))


def make_object(root, index, extra):
    rows = [
        (".text.ordinary", "ax"), (".text.hot.x", "ax"), (".text.startup.y", "ax"),
        (".text.exit.x", "ax"), (".text.unlikely.z", "ax"),
        (".data.z", "aw"), (".data.a", "aw"), (".data.rel.ro.zz", "aw"),
        (".rodata.yy", "a"), (".rodata.xx", "a"),
        (".bss.x", "aw"), (".tdata.x", "awT"), (".tbss.x", "awT"),
    ]
    if extra:
        rows += [(".lose.instance", "a")]
    else:
        rows += [(".gnu.linkonce.d.key"+str(index), "aw")]
    text = []
    for j, (name, flags) in enumerate(rows):
        empty = name.startswith((".bss", ".tbss"))
        align = 1 << ((index+j) % 5)
        size = (index*7 + j*13) % 23 + 1
        kind = "nobits" if empty else "progbits"
        text.append(f'.section {name},"{flags}",@{kind}')
        text.append(f".balign {align}")
        if j == 0 and index == 0:
            text.extend([".globl _start", "_start:"])
        text.append(f".fill {size},1,{0 if empty else 1+j+index*14}")
    subprocess.run(["as", "--64", "-o", str(index)+".o"], check=True, cwd=root,
                   input="\n".join(text)+"\n", text=True)


def pool_inputs(root, linker):
    for index, (strings, numbers) in enumerate([
        (["bar", "foobar", "str", "bar", "zbar", ""], [22, 42, 22]),
        (["pool", "bar", "str", "ol", "lo", "l"], [100, 22, 101, 0]),
        (["hello", "zbar", "unique", "ool", "r", "que"], [101, 22, 42, 7]),
    ]):
        lines = ['.section .ms,"aMS",@progbits,1']
        for i, value in enumerate(strings):
            label = f"s{index}_{i}"
            lines.extend([f".globl {label}", f'{label}: .asciz "{value}"'])
        lines.append('.section .mn,"aM",@progbits,4')
        for i, value in enumerate(numbers):
            label = f"n{index}_{i}"
            lines.extend([f".globl {label}", f'{label}: .long {value}'])
        subprocess.run(["as", "--64", "-o", f"pool{index}.o"], cwd=root,
                       input="\n".join(lines)+"\n", text=True, check=True)
    (root/"pool.ld").write_text("SECTIONS { . = 0x401000; .pool : { *(.ms) } .const : { *(.mn) } }\n")
    for mode in ["ld.bfd", "ld.lld"]:
        for level in [1, 2]:
            for count in [1, 2, 3]:
                subprocess.run([linker, "--flavor", mode, "-shared", f"-O{level}", "-T", "pool.ld",
                                "-o", f"{mode}-{level}-{count}.so",
                                *(f"pool{i}.o" for i in range(count))], check=True, cwd=root)


def run(linker, root):
    build_probe(HERE/"dyn_merge_probe.rs", root/"probe", {
        "bald_layout_script_order", "bald_layout_default_names", "bald_incremental_slots",
        "bald_layout_script_input_order", "bald_script_sort_kind", "bald_elf_types",
        "bald_elf_code_fill",
    })
    with (root/"probe.txt").open("wb") as out:
        subprocess.run([root/"probe"], stdout=out, check=True)
    pool_inputs(root, linker)
    for custom in [False, True]:
        case = root/("script" if custom else "builtin")
        case.mkdir()
        if custom:
            script(case)
        for i in range(6):
            make_object(case, i, custom)
        for mode in ["ld.bfd", "ld.lld"]:
            for shared in ["-static", "-shared"]:
                for count in [1, 2, 3, 6]:
                    name = f"{mode}{shared}-{count}"
                    args = [linker, "--flavor", mode, shared, "-z", "norelro", "-o", name]
                    if custom:
                        args += ["-T", "order.ld"]
                    subprocess.run([*args, *(f"{i}.o" for i in reversed(range(count)))],
                                   check=True, cwd=case)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE/"DynMergeReplay.lean", root],
                   check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as temp:
        run(parser.parse_args().linker.resolve(), Path(temp))
