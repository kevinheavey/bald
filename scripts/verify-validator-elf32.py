#!/usr/bin/env python3
"""Check direct i386 and ARMv7 zlib links using Clang 18, LLD and QEMU."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess

from elf_facts import Elf
from validator_adler import LENGTHS, checksums, prepare


START = Path(__file__).resolve().parents[1] / "crates/bald-validate-elf32/tests/fixtures/adler.S"
TARGETS = {
    "i386": ("elf_i386", "--target=i386-linux-gnu", "-fcf-protection=none"),
    "arm": ("armelf_linux_eabi", "--target=armv7-linux-gnueabi", "-marm"),
}


def run(*cmd):
    env = {k: v for k, v in os.environ.items() if not k.startswith("BALD_")}
    return subprocess.run(cmd, check=True, env=env, capture_output=True, timeout=60).stdout


def check(validator, image, inputs, reason=None, status=0, *, quiet=False):
    cmd = [*validator, image, *inputs]
    report = subprocess.run(cmd, text=True, capture_output=True, timeout=30)
    if report.returncode != status or (reason and reason not in report.stderr):
        raise ValueError(f"{cmd} expected {status} {reason}, got {report}")
    fields = 17 if "--arm" in validator else 30
    if not reason and not report.stdout.startswith(f"verified ELF32: 5 contributions, {fields} fields,"):
        raise ValueError(f"{cmd} missing expected coverage, got {report}")
    line = f"{image} {report.stdout.strip() or report.stderr.strip()}"
    if not quiet:
        print(line, flush=True)
    return line


def arm_controls(validator, image, inputs):
    def records(path):
        file = Elf(path.read_bytes())
        sections = {s["name"]: s for s in file.sections}
        symbols = {s["name"]: s["value"] for s in file.symbols(sections[".symtab"])}
        return sections, symbols

    # A previous LLD-mode output retained the second input entry as the
    # final CANTUNWIND record. Execution alone does not detect this.
    sections, symbols = records(image)
    index = sections[".ARM.exidx"]
    bad = bytearray(image.read_bytes())
    at = index["offset"] + 8
    word = (symbols["adler32_z"] - (index["addr"] + 8)) & 0x7fff_ffff
    bad[at:at + 4] = word.to_bytes(4, "little")
    short_index = image.with_suffix(".short-index")
    short_index.write_bytes(bad)

    text = sections[".text"]
    bad = bytearray(image.read_bytes())
    at = text["offset"] + symbols["adler32"] - text["addr"]
    bad[at + 3] ^= 1  # B to BL would overwrite the return address.
    wrong_tail = image.with_suffix(".wrong-tail")
    wrong_tail.write_bytes(bad)

    distance = symbols["adler32_combine"] - (symbols["adler32"] + 8)
    word = 0xea00_0000 | ((distance // 4) & 0x00ff_ffff)
    bad[at:at + 4] = word.to_bytes(4, "little")
    wrong_target = image.with_suffix(".wrong-target")
    wrong_target.write_bytes(bad)

    obj = inputs[-1]
    sections, _ = records(obj)
    at = sections[".ARM.exidx"]["offset"]
    bad = bytearray(obj.read_bytes())
    bad[at + 8:at + 16] = bad[at:at + 8]
    repeat_index = image.with_suffix(".repeat-index.o")
    repeat_index.write_bytes(bad)

    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [
            pool.submit(check, validator, short_index, inputs, "wrong ARM index bounds", 1, quiet=True),
            pool.submit(check, validator, wrong_tail, inputs, "wrong ARM tail call", 1, quiet=True),
            pool.submit(check, validator, wrong_target, inputs, "wrong ARM tail call", 1, quiet=True),
            pool.submit(check, validator, image, [*inputs[:-1], repeat_index], "PREL31", 2, quiet=True),
        ]
        return [future.result() for future in futures]


def exercise(args, arch, directory, *, emit=None):
    emulation, *flags = TARGETS[arch]
    runner = shutil.which(f"qemu-{arch}-static") or f"qemu-{arch}"
    validator = [args.validator] + (["--arm"] if arch == "arm" else [])
    directory.mkdir()
    (directory / "ld.lld").symlink_to(args.linker)
    cc = ["clang", *flags, "-DZ_SOLO", "-O2", "-ffreestanding", "-fno-unwind-tables",
          "-fno-asynchronous-unwind-tables", "-fno-pic", "-fno-stack-protector", "-c"]
    start = directory / "start.o"
    adler = directory / "adler32.o"
    with ThreadPoolExecutor(max_workers=4) as pool:
        f_start = pool.submit(run, *cc, f"-DRESULT_BYTES={4 * len(LENGTHS)}", START, "-o", start)
        f_adler = pool.submit(run, *cc, "adler32.c", "-o", adler)
        f_start.result()
        f_adler.result()
        for step, (seed, callee) in enumerate([(1, "adler32"), (17, "adler32"), (17, "adler32_z")]):
            calls = "".join(f"    results[{i}] = {callee}({seed}, payload, {n});\n" for i, n in enumerate(LENGTHS))
            source = directory / f"digest-{step}.c"
            source.write_text('#include "zlib.h"\nextern const Byte payload[];\n'
                              f'unsigned results[{len(LENGTHS)}];\nvoid digest(void) {{\n' + calls + '}\n')
            inputs = [start, source.with_suffix(".o"), adler]
            run(*cc, "-I.", source, "-o", inputs[1])
            expected = b"".join(n.to_bytes(4, "little") for n in checksums(seed))

            def check_linker(name, linker):
                lines = []
                image = directory / f"{name}-{step}"
                run(*linker, "--build-id=none", "-m", emulation, "-static", "-e", "_start", "-o", image, *inputs)
                with ThreadPoolExecutor(max_workers=4) as subpool:
                    f_check = subpool.submit(check, validator, image, inputs, quiet=True)
                    f_qemu = subpool.submit(run, runner, image)
                    f_arm = subpool.submit(arm_controls, validator, image, inputs) if step == 0 and arch == "arm" else None
                    f_old_qemu = None
                    f_old_check = None
                    if step:
                        old = directory / f"{name}-{step - 1}"
                        # The two interfaces return identical results. Require
                        # rejection even when the stale image still passes QEMU.
                        if step == 2:
                            f_old_qemu = subpool.submit(run, runner, old)
                        reason = "wrong ARM call target" if arch == "arm" else "REL field"
                        f_old_check = subpool.submit(check, validator, old, inputs,
                                                     "ordinary ELF32 bytes" if step == 1 else reason, 1, quiet=True)
                    lines.append(f_check.result())
                    if f_qemu.result() != expected:
                        raise ValueError(f"wrong checksums from {image}")
                    if f_arm is not None:
                        lines.extend(f_arm.result())
                    if f_old_qemu is not None and f_old_qemu.result() != expected:
                        raise ValueError(f"unexpected checksum change in {old}")
                    if f_old_check is not None:
                        lines.append(f_old_check.result())
                return lines

            linkers = [("bald", [directory / "ld.lld", "--no-fork", "--no-incremental"]), ("lld", ["ld.lld"])]
            futures = [pool.submit(check_linker, name, linker) for name, linker in linkers]
            for future in futures:
                for line in future.result():
                    if emit is None:
                        print(line, flush=True)
                    else:
                        emit.append(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("zlib", "linker", "validator", "destination"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    prepare(args.zlib, args.destination)
    os.chdir(args.destination)
    arches = tuple(TARGETS)
    logs = {arch: [] for arch in arches}
    with ThreadPoolExecutor(max_workers=len(arches)) as pool:
        futures = {arch: pool.submit(exercise, args, arch, Path(arch), emit=logs[arch]) for arch in arches}
        error = None
        for arch in arches:
            try:
                futures[arch].result()
            except Exception as exc:
                if error is None:
                    error = exc
            for line in logs[arch]:
                print(line, flush=True)
        if error is not None:
            raise error


if __name__ == "__main__":
    main()
