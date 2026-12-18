"""Compare AArch64 authenticated records in Rust and linked images with Lean."""

import argparse
import subprocess
import tempfile
from pathlib import Path

from dyn_abi import object_file
from link_probe import HERE, build_probe


def linked(tmp, linker):
    for be in [0, 1]:
        for lld in [0, 1]:
            for active in [0, 1]:
                for sign in range(4):
                    prefix = str(tmp / f"{be}{lld}{active}{sign}")
                    data = object_file(183, 8, be, 0, False, 580)
                    order = "big" if be else "little"
                    data[64:72] = (0xA123456789ABCDEF).to_bytes(8, order)
                    data[72:80] = (0x81234567FEDCBA98).to_bytes(8, order)
                    if sign >= 2:
                        # AUTH_GOT_LD_PREL19 uses LE instructions in both ELF byte orders.
                        data = object_file(183, 8, be, 0, False, 588)
                        for loc in [64, 72]:
                            data[loc : loc + 4] = (0x58000000).to_bytes(4, "little")
                        data[104:112] = data[128:136] = bytes(8)
                        if sign == 3:
                            data[164] = 2  # local STT_FUNC
                            data[188] = 18  # global STT_FUNC
                    elif sign:
                        data[104:112] = (1 << 33).to_bytes(8, order)
                    Path(prefix + ".o").write_bytes(data)
                    args = ["-z", "pack-relative-relocs"] if active else []
                    subprocess.run(
                        [
                            linker,
                            "--flavor",
                            "ld.lld" if lld else "ld.bfd",
                            "-shared",
                            "-soname",
                            "slots.so",
                            "--hash-style=sysv",
                            *args,
                            "-o",
                            prefix + ".so",
                            prefix + ".o",
                        ],
                        check=True,
                    )
    build_probe(
        HERE / "dyn_backend_auth_probe.rs",
        tmp / "probe",
        {
            "bald_aarch64_auth_relr",
            "bald_aarch64_pauth_got",
            "bald_pauth_data",
            "bald_elf_abi",
            "bald_input_types",
            "bald_layout_types",
        },
    )
    (tmp / "probe.dat").write_bytes(subprocess.check_output([tmp / "probe"]))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", HERE / "DynBackendAuthReplay.lean", tmp], check=True
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        linked(tmp, linker)
