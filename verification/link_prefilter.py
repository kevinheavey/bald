"""Query Shelf::holding on snapshots produced by the same Rust executable."""
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent


def build(exe):
    build_probe(HERE / "link_prefilter_probe.rs", exe, {
        "bald_native_process", "bald_elf_frontend", "bald_par", "bald_bumpalloc",
        "bald_elf_replace_inputs", "bald_elf_replace_state", "bald_fast_relink_plan",
        "bald_input_load", "bald_input_storage", "bald_input_cache_format", "bald_input_name",
        "bald_elf_replace_old", "bald_elf_replace_copies", "rustc_hash",
    })


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        exe = root / "ld.lld"
        build(exe)
        manifest = root / "links"
        subprocess.run(["python3", HERE / "link_history.py", "--linker", exe, "--manifest", manifest], check=True)
        with manifest.open() as stream:
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkPrefilterReplay.lean", exe],
                           stdin=stream, check=True)


if __name__ == "__main__":
    main()
