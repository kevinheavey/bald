"""Check which library an ELF program actually calls after positional search options."""
import os
from itertools import product
import subprocess

from static_elf_verification import assemble, require


def fixtures(work):
    (work / "entry.o").write_bytes(assemble(work, ".globl _start\n_start: call pick@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall\n"))
    for index in range(1, 6):
        obj = work / f"member{index}.o"
        obj.write_bytes(assemble(work, f".globl pick\n.type pick,@function\npick: mov ${index},%eax\nret\n"))
        subprocess.run(["ar", "rcs", f"archive{index}", obj], cwd=work, check=True)
        if index in (1, 3):
            subprocess.run(["ld.bfd", "-shared", "-soname", f"dso{index}", "-o", f"dso{index}", obj],
                           cwd=work, check=True)
    for directory in ("a", "b"):
        (work / directory).mkdir()


def check_link(work, command, flags, output, expected):
    path = work / output
    path.unlink(missing_ok=True)
    run = subprocess.run([*command, *flags], cwd=work, capture_output=True, timeout=10)
    if expected is None:
        require(run.returncode == 1 and any(prefix in run.stderr for prefix in
                (b"cannot find -lpick", b"unable to find library -l:")) and not path.exists(), (command, flags, run.stderr))
    else:
        require(run.returncode == 0, (command, flags, run.stderr))
        status = subprocess.run([path], env={"LD_LIBRARY_PATH": str(work)}, timeout=5).returncode
        require(status == expected, (command, flags, expected, status))


def gnu_library_survey(root, drivers):
    work = root / "gnu-library-search"
    work.mkdir()
    fixtures(work)
    count = 0
    for mask in range(16):
        for i, (directory, extension) in enumerate(product(("a", "b"), ("so", "a"))):
            target = work / directory / f"libpick.{extension}"
            target.unlink(missing_ok=True)
            if mask & (1 << i):
                target.hardlink_to(work / (("dso" if extension == "so" else "archive") + str(i + 1)))
        for reverse, static in product((False, True), repeat=2):
            order = (1, 0) if reverse else (0, 1)
            flags = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "entry.o",
                     "-L", "ab"[order[0]], "--library-path=" + "ab"[order[1]]]
            mode, later = ("-Bstatic", "-Bdynamic") if static else ("-Bdynamic", "-Bstatic")
            # The opposite mode appears twice: claimed by -o before the input, then active after it.
            expected = next((2 * i + k + 1 for i in order for k in range(int(static), 2)
                             if mask & (1 << (2 * i + k))), None)
            for driver in drivers:
                check_link(work, driver, [*flags, mode, "-o", later, "-lpick", later], later, expected)
                count += 1
    return count


def rooted_script_library_survey(root, drivers):
    work = root / "rooted-library-search"
    work.mkdir()
    fixtures(work)
    count = 0
    for filename in (b"decoy.a", b"decoy-\xff.a"):
        outside = work / os.fsdecode(filename)
        outside.hardlink_to(work / "archive5")
        (work / "input.ld").write_bytes(b'INPUT("-l:' + os.fsencode(outside) + b'")\n')
        for mask in range(4):
            for i, directory in enumerate(("a", "b")):
                candidate = work / directory / outside.relative_to(outside.anchor)
                candidate.parent.mkdir(parents=True, exist_ok=True)
                candidate.unlink(missing_ok=True)
                if mask & (1 << i):
                    candidate.hardlink_to(work / f"archive{i + 1}")
            for order in ((0, 1), (1, 0)):
                expected = next((i + 1 for i in order if mask & (1 << i)), None)
                flags = ["-o", "image", "entry.o", "-L" + "ab"[order[0]], "-L" + "ab"[order[1]], "input.ld"]
                for driver in drivers:
                    check_link(work, driver, flags, "image", expected)
                    count += 1
    return count
