"""Common execution, ABI and dependency checks for clients of the release worker pool."""
from pathlib import Path
import re
import subprocess

import application
import automatic_iterators
import rustix
from measure import digest
from slot import disassemble
from verified import package
import volatile_pool as pool

GRAPH = {
    **automatic_iterators.GRAPH,
    "bald-execution": ["bald-par", "bald-thread-reservoir", "rayon", "tempfile"],
    "bald-thread-reservoir": ["bald-par", "nix"],
    "nix": ["bitflags", "cfg_if", "libc"],
    "bitflags": [], "cfg_if": [], "libc": [],
    "tempfile": ["fastrand", "getrandom", "once_cell", "rustix"],
    "fastrand": [], "getrandom": ["cfg_if", "libc"], "once_cell": [],
    "rustix": ["bitflags", "linux_raw_sys"], "linux_raw_sys": [],
}
HELPERS = {
    "crossbeam_deque": ["volatile"], "either": ["dispatch"], "tempfile": ["dispatch"],
    "once_cell": ["dispatch"],
}
GET = 'unsafe extern "C" { pub fn fcntl(v0: i32, v1: i32) -> i32; }'


def checked(run, graph, helpers, *, root=None):
    manifest, read, entries, units, abi, relays = application.replayed_bindings(run, graph, "libc", root=root)
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    if abi["runtime_sha256"] != digest(runtime):
        raise ValueError("changed C runtime")
    child = rustix.process(read, entries["rustix"])
    # Old captures used a separate process library. With the shared
    # implementation, every consumer must select the same command label.
    kind = "command" if child.endswith("/rt_command") else "process"
    selected = {**helpers, "rustix": sorted(["linux", kind])}
    labels, tools = application.published_dependencies(entries, graph, selected)
    if tools[kind] != child:
        raise ValueError("different child process implementation")
    _, helper, archive = pool.check_dependencies(read, entries, manifest["tools"]["rustc"])
    if tools["volatile"] != helper:
        raise ValueError("changed queue helper")
    automatic_iterators.rules(entries["rayon"], package(labels["rayon"], "rayon"))
    return manifest["status"], read, entries, units, abi, relays, labels, tools, archive


def get_flags(declarations):
    """Two fixed words and no optional argument for F_GETFD and F_GETFL."""
    if declarations["fcntl"] != dict(
            item=GET, modules=["unix"], symbol=dict(ifunc=False, weak=True, version="GLIBC_2.2.5"),
            variadic=dict(fixed=2, promoted=[], rust_item='unsafe extern "C" { pub fn fcntl(v0: i32, v1: i32, ...) -> i32; }')):
        raise ValueError("changed fcntl calling convention")


def idle_client(binary, imports):
    """Check C calls made by a client that doesn't schedule any work on the pool."""
    pool.check_unused_bindings(binary.read_bytes(), *(subprocess.check_output(["objdump", flag, binary], text=True)
                                                      for flag in ("-h", "-t")))
    symbols = subprocess.check_output(["nm", "-D", "--undefined-only", binary], text=True).splitlines()
    for name, version in imports.items():
        symbol = f"{name}@{version}"
        if sum(row.split() == ["U", symbol] for row in symbols) != 1:
            raise ValueError(f"expected one linked {symbol}")
    adapters(binary, imports)


def adapters(binary, imports):
    # The Rust caller uses the original variadic declaration, while Rattle spells out the
    # fixed arguments. SysV requires AL to bound the number of vector arguments (0..8).
    if set(imports) not in ({"fcntl"}, {"fcntl", "fstat"}):
        raise ValueError("unexpected descriptor imports")
    for name in imports:
        code = " ".join(disassemble(binary, f"libc::unix::{name}::adapter").split())
        before, after = code.split(f"<{name}>")
        if (not re.search(r"call [0-9a-f]+ $", before) or "movsxd rdi,edi" not in before
                or ("movsxd rsi,esi" in before) != (name == "fcntl") or "movsxd rax,eax" not in after):
            raise ValueError(f"changed {name} import adapter")
    stub = " ".join(disassemble(binary, "fcntl").split())
    if not re.search(r"mov eax,0x8 [0-9a-f]+: jmp r11$", stub):
        raise ValueError("review the variadic fcntl vector register bound")
