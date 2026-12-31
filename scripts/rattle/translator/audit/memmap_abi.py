"""Compare the generated memory-mapping interface with C on GNU/Linux."""
import re
import subprocess

from slot import disassemble

MUT = "*mut ::core::ffi::c_void"
CONST = "*const ::core::ffi::c_void"
TYPES = {MUT: "void *", CONST: "const void *", "usize": "size_t", "i32": "int", "i64": "long", "*mut i32": "int *"}
CALLS = {
    "mmap64": (MUT, [MUT, "usize", "i32", "i32", "i32", "i64"]),
    "mremap": (MUT, [MUT, "usize", "usize", "i32"]),
    "madvise": ("i32", [MUT, "usize", "i32"]),
    "mprotect": ("i32", [MUT, "usize", "i32"]),
    "msync": ("i32", [MUT, "usize", "i32"]),
    "mlock": ("i32", [CONST, "usize"]),
    "munlock": ("i32", [CONST, "usize"]),
    "munmap": ("i32", [MUT, "usize"]),
    "sysconf": ("i64", ["i32"]),
}


def headers(entries, stub):
    aliases = {
        "c_int": "pub use ::core::ffi::c_int;", "c_void": "pub use ::core::ffi::c_void;",
        "off64_t": "pub type off64_t = i64;", "size_t": "pub type size_t = usize;",
        "MAP_FAILED": f"pub const MAP_FAILED: {MUT} = (!0usize) as {MUT};",
    }
    check_headers(entries, stub, aliases, CALLS, 48)


def check_headers(entries, stub, aliases, calls, count):
    if (len(entries) != count or not set(calls).union(aliases).issubset(entries)
            or any(entries[k]["item"] != v for k, v in aliases.items())
            or entries["MAP_FAILED"]["address"] != (1 << 64) - 1):
        raise ValueError("expected the selected GNU declarations, aliases and pointer constant")
    source = (stub / "src/lib.rt").read_text()
    checks = r"""
#define _GNU_SOURCE
#include <stdint.h>
#include <errno.h>
#include <unistd.h>
#include <sys/mman.h>
_Static_assert(sizeof(int)==4 && sizeof(long)==8 && sizeof(size_t)==8, "LP64");
_Static_assert(_Generic((off64_t)0, long:1, default:0), "off64_t");
_Static_assert(_Generic(&__errno_location, int *(*)(void):1, default:0), "errno");
_Static_assert(_Generic(MAP_FAILED, void *:1, default:0), "pointer");
_Static_assert((uintptr_t)MAP_FAILED == UINTPTR_MAX, "sentinel");
"""
    for name, entry in entries.items():
        if source.count(entry["item"]) != 1:
            raise ValueError("missing " + name)
        if name in aliases:
            continue
        if name not in calls:
            item = re.fullmatch(r"pub const ([A-Z_][A-Z_0-9]*): i32 = (-?\d+);", entry["item"])
            if not item or item[1] != name:
                raise ValueError("unexpected declaration " + name)
            checks += f'_Static_assert({name} == {item[2]}, "{name}");\n'
            continue
        result, args = calls[name]
        params = ", ".join(f"v{i}: {ty}" for i, ty in enumerate(args))
        decl = f'unsafe extern "C" {{ pub fn {name}({params}) -> {result}; }}'
        if (entry["item"] != decl or entry["symbol"]["version"] != "GLIBC_2.2.5" or entry["symbol"]["ifunc"]
                or ("variadic" in entry) != (name == "mremap")):
            raise ValueError("review mapping signature " + name)
        c_args = [TYPES[t] for t in args]
        if name == "mremap":
            rust = f'unsafe extern "C" {{ pub fn mremap({params}, ...) -> {result}; }}'
            if entry["variadic"] != {"fixed": 4, "promoted": [], "rust_item": rust}:
                raise ValueError("unexpected mremap shape")
            c_args.append("...")
        pointer = f'{TYPES[result]} (*)({", ".join(c_args) or "void"})'
        checks += f'_Static_assert(_Generic(&{name}, {pointer}:1, default:0), "{name}");\n'
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", "-xc", "-"],
                   check=True, input=checks.encode())
    print("checked GNU C headers,", len(calls), "imports, errno, sentinel and", len(entries) - len(calls) - len(aliases),
          "integer constants", flush=True)


def linked(programs):
    for name, program in programs.items():
        symbols = subprocess.check_output(["nm", "-D", program], text=True)
        for symbol in [*CALLS, "__errno_location"]:
            if not re.search(rf"\bU {symbol}@GLIBC_2\.2\.5$", symbols, re.M):
                raise ValueError(f"expected {symbol} in {name}")
    check_resize(programs["rattle"], "memmap2::os::impl-MmapInner::remap")


def check_resize(rattle, caller):
    adapter = "libc::unix::linux_like::linux::mremap::adapter"
    path = disassemble(rattle, caller)
    after = path.partition(f"<{adapter}>")[2]
    if (path.count(f"<{adapter}>") != 1 or disassemble(rattle, adapter).count("<mremap>") != 1
            or not re.search(r"mov\s+eax,0x8\s+[0-9a-f]+:\s+jmp\s+r11\s*$", disassemble(rattle, "mremap"))
            or not re.search(r"call\s+[0-9a-f]+ <rt_errno::__errno_location::adapter>", after)):
        raise ValueError("review direct mremap adapter, vector register bound and failure path")
    print("linked libc and checked the remap/error path", flush=True)
