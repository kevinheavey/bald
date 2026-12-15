"""Cross-check DSO demand, forced roots, precedence and --require-defined."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import artifacts, HERE


def probe(tmp, image):
    names = {"bald_args_elf", "bald_args_diagnostics", "bald_dso_selection_policy", "bald_dynamic",
             "bald_layout_dyn_loader", "bald_layout_dyn_common", "bald_dso_definitions",
             "bald_input_storage", "bald_input_name", "bald_input_types", "bald_par",
             "bald_layout_dyn_demand", "bald_resolve_types", "bald_script_name"}
    result = subprocess.check_output(["cargo", "build", "--lib", "--locked", "-p",
                                      "bald-dso-selection-policy", "-p", "bald-layout-dyn-loader",
                                      "-p", "bald-layout-dyn-common", "--message-format=json-render-diagnostics"],
                                     cwd=HERE.parent, text=True)
    events = [x for x in map(json.loads, result.splitlines()) if x["reason"] == "compiler-artifact"]
    libs, deps = artifacts(names, events=events)
    args = [f"-Ldependency={d}" for d in sorted(deps)]
    for name, path in sorted(libs.items()):
        args.extend(["--extern", name+"="+path])
    selection = (HERE.parent / "crates/bald-layout-dyn-select/src/selection.rs").read_text()
    start = selection.index("fn apply_regular_before")
    events = selection[start:selection.index("fn apply_definitions_before", start)]
    start = selection.index("let answers = |d: &Demand")
    answers = selection[start:selection.index("};", start)+2]
    code = (HERE/"dyn_dso_probe.rs").read_text()
    code = code.replace("../crates/", str(HERE.parent/"crates")+"/")
    (tmp/"probe.rs").write_text(code.replace("// APPLY_EVENTS", events).replace("// ANSWERS", answers))
    subprocess.run(["rustc", "--edition=2024", *args, tmp/"probe.rs",
                    "-o", tmp/"probe"], check=True)
    (tmp/"results").write_bytes(subprocess.check_output([tmp/"probe", tmp/image]))


def assemble(tmp, name, asm):
    subprocess.run(["as", "--64", "-o", name+".o"], cwd=tmp, text=True, check=True,
                   input=asm+'\n.section .note.GNU-stack,"",@progbits\n')


def providers(tmp, linker):
    assemble(tmp, "source", """
.data
.globl x
.type x,@object
x: .quad 1
.size x,8
.weak weak
.type weak,@object
weak: .quad 2
.size weak,8
.bss
.globl zero,bss
.type zero,@object
.type bss,@object
zero:
.size zero,0
bss: .skip 8
.size bss,8
.text
.globl function,ifunc
.type function,@function
function: ret
.type ifunc,@gnu_indirect_function
ifunc: ret
.section .tdata,"awT",@progbits
.globl tls
.type tls,@tls_object
tls: .long 0
.size tls,4
""")
    subprocess.run([linker, "-shared", "-soname", "source.so", "source.o", "-o", "source.so"],
                   cwd=tmp, check=True)
    probe(tmp, "source.so")


def links(tmp, linker):
    objects = [".globl a\na: .quad 3",
               ".globl x\n.type x,@object\n.balign 8\nx: .quad 6\n.size x,8",
               ".weak x\nx: .quad 9", ".comm x,8,8", ".globl x\n.quad x"]
    for i, source in enumerate(objects):
        assemble(tmp, "client"+str(i), ".data\n"+source+"\n")
    subprocess.run([linker, "-shared", "--hash-style=both", "-soname", "x.so", "client1.o",
                    "-o", "x.so"], cwd=tmp, check=True)
    subprocess.run(["ar", "rcs", "lib.a", "x.so"], cwd=tmp, check=True)
    for lld, mode in enumerate(["ld.bfd", "ld.lld"]):
        for archive, lib in enumerate(["x.so", "lib.a"][:2-lld]):
            for forced, flags in enumerate([[], ["-u", "x"], ["--require-defined=x"]][:3-lld]):
                for i in range(len(objects)):
                    for after in [0, 1]:
                        obj = [f"client{i}.o"] if i else []
                        seq = [lib, *obj] if after else [*obj, lib]
                        output = f"out-{lld}-{archive}-{forced}-{i}-{after}.so"
                        subprocess.run([linker, "--flavor", mode, "-shared", "--hash-style=both",
                                        "-soname", "root.so", "--as-needed", *flags, "client0.o", *seq,
                                        "-o", output], cwd=tmp, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        providers(tmp, linker)
        links(tmp, linker)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE/"DynDsoReplay.lean", tmp],
                       check=True)
