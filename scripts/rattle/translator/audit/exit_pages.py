"""Check the C loader ABI and Bald's release of nonwritable executable pages."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from processes import subreaper
from verified import ROOT

HEADERS = ROOT / "fixtures/reach/exit_headers.c"


def signatures(abi):
    callback = ('::core::option::Option<unsafe extern "C" fn(*mut crate::dl_phdr_info,usize,'
                '*mut ::core::ffi::c_void) -> i32>')
    layout = "\n\n".join(
        f"const _: () = assert!(::core::mem::{op}::<{callback}>() == ::core::mem::{op}::<usize>());"
        for op in ("size_of", "align_of"))
    required = {
        "dl_iterate_phdr": ('unsafe extern "C" { pub fn dl_iterate_phdr(v0: ' + callback
                            + ', v1: *mut ::core::ffi::c_void) -> i32; }\n' + layout + "\n"),
        "madvise": 'unsafe extern "C" { pub fn madvise(v0: *mut ::core::ffi::c_void, v1: usize, v2: i32) -> i32; }',
        "PT_LOAD": "pub const PT_LOAD: u32 = 1;", "PF_W": "pub const PF_W: u32 = 2;",
        "MADV_DONTNEED": "pub const MADV_DONTNEED: i32 = 4;",
        "STDOUT_FILENO": "pub const STDOUT_FILENO: i32 = 1;", "STDERR_FILENO": "pub const STDERR_FILENO: i32 = 2;",
    }
    uses = abi["consumers"]["bald-subprocess"]["uses"]
    if (not (required.keys() | {"dl_phdr_info", "Elf64_Phdr"}) <= set(uses)
            or any(abi["declarations"][key]["item"] != item for key, item in required.items())):
        raise ValueError("changed release imports")
    for name, size, fields in [
        ("dl_phdr_info", 64, {"dlpi_addr": 0, "dlpi_name": 8, "dlpi_phdr": 16, "dlpi_phnum": 24}),
        ("Elf64_Phdr", 56, {"p_type": 0, "p_flags": 4, "p_vaddr": 16, "p_memsz": 40}),
    ]:
        item = abi["declarations"][name]["item"]
        checks = [f"size_of::<{name}>() == {size}", f"align_of::<{name}>() == 8"]
        checks.extend(f"offset_of!({name}, {field}) == {offset}" for field, offset in fields.items())
        if (f"#[repr(C)]\npub struct {name} {{" not in item
                or any(item.count(f"const _: () = assert!(::core::mem::{check});") != 1 for check in checks)):
            raise ValueError(f"changed {name} layout")
    subprocess.run(["cc", "-std=c11", "-Werror", "-fsyntax-only", HEADERS], check=True)


def segments(headers):
    # Compare full pages only. Bald does not release a segment's partial pages.
    loads = []
    high = 0
    for line in headers.splitlines():
        if not line.lstrip().startswith("LOAD "):
            continue
        fields = line.split()
        start, size = int(fields[2], 16), int(fields[5], 16)
        high = max(high, start + size)
        flags = "".join(fields[6:-1])
        if not re.fullmatch("R?W?E?", flags):
            raise ValueError("unrecognized segment flags")
        if "W" not in flags:
            lo = (start + 4095) & ~4095
            hi = (start + size) & ~4095
            if hi > lo:
                loads.append((lo, hi - lo))
    if len(loads) < 2 or "Elf file type is DYN " not in headers:
        raise ValueError("expected a PIE with multiple nonwritable load segments")
    return loads, high


def verify(headers, trace):
    loads, high = segments(headers)
    calls = []
    forks = 0
    for line in trace.splitlines():
        if re.fullmatch(r"(?:clone3?|fork)\(.*\)\s+= [1-9]\d*", line):
            forks += 1
        if forks and line.startswith("madvise(") and "MADV_DONTNEED" in line:
            call = re.fullmatch(r"madvise\((0x[0-9a-f]+), (\d+), MADV_DONTNEED\)\s+= 0", line)
            if not call:
                raise ValueError(f"failed page release {line}")
            calls.append((int(call[1], 16), int(call[2])))
    if forks != 1 or len(calls) < len(loads):
        raise ValueError("missing parent or executable page releases")
    # glibc visits the main executable first. Infer its relocation from
    # the first call and check every size and relative address in that image.
    base = calls[0][0] - loads[0][0]
    observed = [(addr - base, size) for addr, size in calls if addr < base + high and addr + size > base]
    if base <= 0 or base % 4096 or observed != loads:
        raise ValueError("observed page releases differ from executable segments")
    return loads


def observe(binary):
    env = dict(os.environ, LC_ALL="C")
    tables = subprocess.check_output(["readelf", "--dyn-syms", "-W", binary], text=True, env=env)
    for func in ("madvise", "dl_iterate_phdr"):
        if f" UND {func}@GLIBC_2.2.5 " not in tables:
            raise ValueError(f"missing dynamic symbol {func}")
    headers = subprocess.check_output(["readelf", "-lW", binary], text=True, env=env)
    with tempfile.TemporaryDirectory() as cwd, subreaper():
        log = Path(cwd) / "calls"
        run = subprocess.run(["strace", "-qq", "-o", log, "-e", "trace=clone,clone3,fork,vfork,madvise",
                              binary.resolve(strict=True), "drop"], cwd=cwd, env=env, timeout=20, capture_output=True)
        if run.returncode != 19 or run.stdout or run.stderr:
            raise ValueError("unexpected trace control result")
        return verify(headers, log.read_text())
