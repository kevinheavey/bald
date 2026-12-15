"""Compare Lean with Rust's DSO selection and complete Bald versioned links."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe, HERE

PROVIDER = """
.text
.globl g
.type g,@gnu_indirect_function
g: lea impl(%rip),%rax
   ret
.size g,.-g
impl: ret
.data
.type ref,@object
.quad ref
.globl a,b
.type a,@object
.type b,@object
a: .zero {old}
.size a,.-a
b: .zero {cur}
.size b,.-b
.symver a,f@OLD
.symver b,f@@CUR
"""
CLIENT = """
.data
.globl p
p: .quad f
.symver earlier,f@OLD
.quad earlier
"""


def run(linker, tmp):
    def obj(name, asm):
        subprocess.run(["as", "--64", "-o", name + ".o"], check=True, cwd=tmp,
                       text=True, input=asm)

    def link(name, soname, *args):
        subprocess.run([linker, *args, "-shared", "--hash-style=both", "-soname", soname,
                        "-o", name], cwd=tmp, check=True)

    (tmp / "versions").write_text("OLD {}; CUR {} OLD;\n")
    providers = []
    for i, name in enumerate("ABAC"):
        obj(str(i), PROVIDER.format(old=4+i, cur=12+i))
        providers.append(f"{i}.so")
        link(providers[-1], name+".so", str(i)+".o", "--version-script=versions")
    obj("client", CLIENT)
    for mode in ["ld.bfd", "ld.lld"]:
        for order in ["01", "10", "02", "20"]:
            for needed in ["--as-needed", "--no-as-needed"]:
                link(mode+order+needed, "client.so", "--flavor", mode, "client.o", needed,
                     *(providers[int(i)] for i in order))
    loader = (HERE.parent / "crates/bald-layout-dyn-loader/src/lib.rs").read_text()
    body = loader[loader.index("fn retained_direct("):]
    body = body[:body.index("\n}")+2]
    source = (HERE / "dyn_select_probe.rs").read_text()
    (tmp / "probe.rs").write_text(source.replace("// RETAINED_DIRECT", body))
    build_probe(tmp / "probe.rs", tmp / "probe", {
        "bald_dynamic", "bald_input_types", "bald_resolve_types", "bald_par", "bald_input_storage",
        "rustc_hash", "bald_layout_dyn_common", "bald_dso_selection_policy",
    })
    with (tmp / "results").open("w") as output:
        subprocess.run([tmp / "probe", *providers], cwd=tmp, check=True, stdout=output)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynSelectReplay.lean", tmp],
                   check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as work:
        run(parser.parse_args().linker.resolve(), Path(work))
