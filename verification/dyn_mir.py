"""Execute retained_direct against compiler output, including failed bounds checks."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe, HERE


def run(linker, tmp):
    crate = "bald-layout-dyn-loader"
    src = (HERE.parent / "crates" / crate / "src/lib.rs").read_text()
    function = src[src.index("fn retained_direct("):]
    function = function[:function.index("\n}")+2]
    probe = (HERE / "dyn_mir_probe.rs").read_text().replace("// RETAINED_DIRECT", function)
    (tmp / "probe.rs").write_text(probe)
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", crate, "--",
                    "--emit=mir="+str(tmp / "loader.mir")], check=True)
    build_probe(tmp / "probe.rs", tmp / "probe", {
        "bald_dynamic", "bald_input_types", "bald_input_storage", "bald_par", "rustc_hash",
    })
    subprocess.run(["as", "--64", "-o", "d.o"], text=True, input=".data\n.globl v\nv: .quad 1\n",
                   cwd=tmp, check=True)
    subprocess.run([linker, "-shared", "-soname", "d.so", "-o", "d.so", "d.o"], cwd=tmp, check=True)
    with (tmp / "runs").open("w") as out:
        subprocess.run([tmp / "probe", "d.so"], cwd=tmp, stdout=out, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynMirReplay.lean",
                    tmp / "loader.mir", tmp / "runs"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as work:
        run(parser.parse_args().linker.resolve(), Path(work))
