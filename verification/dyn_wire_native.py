"""Exercise the production ELF record writer and byte-order pass."""
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command
from link_probe import build_probe


def replay(tmp):
    probe = tmp / "wire"
    build_probe(Path(__file__).with_name("dyn_wire_probe.rs"), probe,
                {"bald_elf_abi", "bald_elf_types", "bald_output_plt",
                 "bald_elf_byteorder", "bald_par", "bald_parallel_write"})
    trace = tmp / "trace"
    with trace.open("wb") as output:
        subprocess.run([probe], check=True, stdout=output)
    subprocess.run([*lean_command("DynWireReplay"), trace], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory))
