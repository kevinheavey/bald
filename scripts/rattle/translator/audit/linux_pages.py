"""Probe the built-in page operations separately from std::os::linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from linux_std import LIBRARIES, digest
from verified import WORKSPACE

SOURCE = Path(__file__).with_suffix(".rt")
DRIVER = 'fn main() { println!("pages {}", page_ops::exercise()); }\n'
EXPECTED = {None: 2, "mmap": 0, "mremap": 1, "madvise": 2}


def trace(text, fault):
    """Follow addresses within one process, including the owner after a refused resize."""
    lines = iter(text.splitlines())

    def call(name, args, inject=False):
        row = next(lines, "")
        before, sep, value = row.partition(" = ")
        if not sep or before.rstrip() != f"{name}({args})":
            raise ValueError(f"expected {name}({args}), got {row}")
        if inject:
            error = "EINVAL (Invalid argument)" if name == "madvise" else "ENOMEM (Cannot allocate memory)"
            if value != f"-1 {error} (INJECTED)":
                raise ValueError(f"missing injected error for {name}")
        elif name in ("mmap", "mremap"):
            if not re.fullmatch(r"0x[0-9a-f]+", value) or not int(value, 16) or int(value, 16) % 4096:
                raise ValueError(f"invalid mapped address {value}")
        elif value != "0":
            raise ValueError(f"unexpected result for {name}")
        return value

    def mapping(length, inject=False):
        return call("mmap", f"NULL, {length}, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0", inject)

    old = mapping(4096, fault == "mmap")
    if fault != "mmap":
        call("madvise", f"{old}, 4096, MADV_NOHUGEPAGE", fault == "madvise")
        new = call("mremap", f"{old}, 4096, 8192, MREMAP_MAYMOVE", fault == "mremap")
        call("munmap", f"{old}, 4096" if fault == "mremap" else f"{new}, 8192")
        for length in (524288, 2097152):
            ptr = mapping(length)
            if length == 2097152:
                call("madvise", f"{ptr}, {length}, MADV_HUGEPAGE")
            call("madvise", f"{ptr}, {length}, MADV_DONTNEED")
            call("munmap", f"{ptr}, {length}")
    if list(lines) != ["+++ exited with 0 +++"]:
        raise ValueError("unexpected page operations or exit")


def compare():
    compiler = WORKSPACE / "build/rattle"
    source = SOURCE.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        native = folder / "pages.rt"
        client = folder / "client.rs"
        native.write_bytes(source)
        client.write_text(DRIVER)
        exe = folder / "pages"
        options = [compiler, "build", "--unproved", "--crate-name", "client", "--threads", "1", "--output", exe,
                   "--library-crates", ",".join(LIBRARIES), "--edition", "client/2024",
                   "--no-debug-assertions", "client",
                   *(f"{n}={WORKSPACE}/bazel-bin/library/{n}/{n}.rti" for n in LIBRARIES)]
        # Isolate the namespace check from the more involved native program.
        check = folder / "direct.rs"
        check.write_text("use core::operations::map_pages;\nfn main(){let _=unsafe{map_pages(4096)};}\n")
        result = subprocess.run([*options, f"client={check},core,std"], capture_output=True, text=True)
        errors = [line for line in result.stderr.splitlines() if line.startswith("error:")]
        if (result.returncode != 1 or errors != ["error: nothing named `operations` is in scope"]
                or exe.exists()):
            raise ValueError(f"review the Rust dialect's direct import: {result.stderr[:480]}")
        subprocess.run([*options, f"page_ops={native},core,std", f"client={client},core,std,page_ops"], check=True)
        outcomes = {}
        for fault, wanted in EXPECTED.items():
            extra = []
            if fault:
                code = "EINVAL" if fault == "madvise" else "ENOMEM"
                extra = ["-e", f"inject={fault}:error={code}:when=1"]
            log = folder / "calls"
            run = subprocess.run(["strace", "-e", "trace=mmap,munmap,mremap,madvise", *extra, "-o", log, exe],
                                 check=True, capture_output=True, text=True, timeout=30,
                                 env=dict(os.environ, LC_ALL="C"))
            if run.stderr or run.stdout != f"pages {wanted}\n":
                raise ValueError(f"unexpected result on {fault}: {run.stdout} {run.stderr}")
            trace(log.read_text(), fault)
            outcomes[fault or "success"] = wanted
    return dict(compiler=digest(compiler), source=sha256(source).hexdigest(), direct_rust_import=False,
                native_module=True, status_by_failed_call=outcomes, proved=False)


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
