"""Compare the Rust site predicates and linked images with the Lean model."""

import argparse
import subprocess
import tempfile
from pathlib import Path

from lean_replay import lean_command
from link_probe import HERE, build_probe
from proof_mir import ROOT


def replay(tmp, linker):
    from dyn_abi import fixtures

    probe = tmp / "abi"
    build_probe(HERE / "dyn_abi_probe.rs", probe, {"bald_elf_types", "bald_elf_arch_dynamic"})
    records = subprocess.check_output([probe], text=True).splitlines()
    fixtures(linker, tmp, records)
    source = (ROOT / "crates/bald-output-dyn-relocs/src/lib.rs").read_text()
    functions = []
    for name in ["unaligned_type", "symbolic_type", "symbolic_site_type"]:
        body = source[source.index("fn " + name + "(") :]
        functions.append(body[: body.index("\n}") + 2])
    src = (HERE / "dyn_backend_probe.rs").read_text()
    (tmp / "probe.rs").write_text(src.replace("// PRIVATE_WRITERS", "\n".join(functions)))
    build_probe(
        tmp / "probe.rs",
        tmp / "probe",
        {
            "bald_elf_types",
            "bald_elf_arch_dynamic",
            "bald_layout_merge_types",
            "bald_reloc",
            "bald_reloc_scan",
            "bald_got_types",
            "bald_elf_ppc64",
        },
    )
    (tmp / "results").write_bytes(subprocess.check_output([tmp / "probe"]))
    subprocess.run([*lean_command("DynBackendReplay"), tmp], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        replay(tmp, linker)
