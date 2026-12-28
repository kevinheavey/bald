"""Run the IFUNC slot probe on two independent x86-64 input files."""
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent
PACKAGES = [
    "bald-layout-ifunc-aliases", "bald-layout-import-flags", "bald-input-parse",
    "bald-test-support-par", "bald-test-support-resolution",
]
LIBS = {name.replace("-", "_") for name in PACKAGES} | {
    "bald_input_storage", "bald_input_types", "bald_resolve_types", "bald_iplt_table",
    "bald_elf_types", "bald_got_key", "bald_reloc_scan",
}

OBJECTS = [
    """
    .text
    .local priv
    .globl base, native, later, separate
    .type priv, @gnu_indirect_function
    .type base, @gnu_indirect_function
    .type native, @gnu_indirect_function
    .type later, @gnu_indirect_function
    .type separate, @gnu_indirect_function
    priv:
    base:
    native: ret
    later: ret
    .section .text.other,"ax"
    separate: ret
    """,
    """
    .text
    .globl remote
    .type remote, @gnu_indirect_function
    remote: ret
    """,
]


def run(directory):
    paths = []
    for index, source in enumerate(OBJECTS):
        obj = directory / f"{index}.o"
        subprocess.run(["as", "--64", "-o", obj], text=True, input=source, check=True)
        paths.append(obj)
    packages = [arg for name in PACKAGES for arg in ("-p", name)]
    for profile in ([], ["--profile", "ci-test"]):
        messages = subprocess.check_output(
            ["cargo", "build", "--locked", "--lib", *profile, *packages,
             "--message-format=json-render-diagnostics"], cwd=HERE.parent, text=True,
        )
        events = [e for e in map(json.loads, messages.splitlines()) if e["reason"] == "compiler-artifact"]
        probe = directory / "probe"
        build_probe(HERE / "ifunc_aliases_probe.rs", probe, LIBS, events=events)
        subprocess.run([probe, *paths], check=True, timeout=30)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="ifunc-aliases-") as tmp:
        run(Path(tmp))
