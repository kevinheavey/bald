"""Exercise GNU .symver aliases in the reference linker, GNU ld and Bald."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from link_dynamic import execute, observe, sections
from link_reference_tools import assemble, require, run


PROVIDER = """
.text
.globl previous, current
.type previous,@function
.type current,@function
previous: lea (%rdi,%rdi),%eax
          ret
.size previous,.-previous
current:  lea 4(%rdi),%eax
          ret
.size current,.-current
.symver previous,op@API_1,remove
.symver current,op@@API_2,remove
.data
.globl first, second
.type first,@object
.type second,@object
first:  .quad 1
.size first,.-first
second: .quad 7
.size second,.-second
.symver first,offset@API_1,remove
.symver second,offset@@API_2,remove
"""

CALLER = """
.text
.globl _start
_start:
    mov $17,%edi
    call previous@PLT
    mov %eax,%edi
    call op@PLT
    mov %eax,%edi
    call current@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
.symver previous,op@API_1
.symver current,op@API_2
"""

POINTERS = """
.data
.globl values
.type values,@object
values: .quad first, offset, second
.size values,.-values
.symver first,offset@API_1
.symver second,offset@API_2
"""

LOOKUP = """
find = c.CDLL(None).dlvsym
find.argtypes = (c.c_void_p, c.c_char_p, c.c_char_p)
find.restype = c.c_void_p
call = c.CFUNCTYPE(c.c_int, c.c_int)
print(lib.op(10), c.c_long.in_dll(lib, 'offset').value)
for v in (b'API_1', b'API_2'):
    print(call(find(lib._handle, b'op', v))(10),
          c.c_long.from_address(find(lib._handle, b'offset', v)).value)
"""


def swapped(path):
    # Both rows retain their spelling and valid indices into Verneed.
    image = bytearray(Path(path).read_bytes())
    off = sections(image)[".gnu.version"][0]
    a, b = off+2, off+4
    require(image[a:a+2] != image[b:b+2], "missing version distinction")
    image[a:a+2], image[b:b+2] = image[b:b+2], image[a:a+2]
    Path("swapped").write_bytes(image)
    return "swapped"


def host(tool):
    # The system C startup and versioned data access exercise a full
    # compiler-driver link against the Lean-built shared object.
    with tempfile.TemporaryDirectory() as directory:
        (Path(directory) / "ld").symlink_to(shutil.which(tool))
        run("gcc", f"-B{directory}/", "-fPIC", "-pie", "-O2", "-x", "c", "-", "-L.", "-lapi",
            "-o", "client", source="""
extern int previous(int), op(int);
extern long first, offset;
__asm__(".symver previous,op@API_1");
__asm__(".symver first,offset@API_1");
int main(void) {
    if (first != 1 || offset != 7 || &first == &offset) return 1;
    return op(op(previous(17)));
}
""")
        execute("client", 42)


def check(ref, tools):
    provider = assemble("provider", PROVIDER)
    start = assemble("start", CALLER)
    refs = assemble("refs", POINTERS)
    Path("api.map").write_text("API_1 {}; API_2 {} API_1;\n")
    library = "libapi.so"
    shared = ["-shared", "-soname", library, provider]
    pie = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", start, library]
    data = ["-shared", "-soname", "ptr.so", refs, library]
    for i, producer in enumerate([ref, *tools]):
        opts = [] if producer == ref else ["--version-script=api.map"]
        run(producer, "-o", library, *opts, *shared)
        run(ref, "--compare-data", library, *shared)
        observe(library, LOOKUP, "14 7\n20 1\n14 7")
        app, ptr = f"app{i}", f"ptr{i}.so"
        run(ref, "-o", app, *pie)
        run(ref, "-o", ptr, *data)
        # Explicit API_2 and the default share a slot, unlike API_1.
        require(sections(Path(app).read_bytes())[".rela.plt"][1] == 48, "expected two PLT slots")
        execute(app, 42)
        observe(ptr, "print(*(p[0] for p in (c.POINTER(c.c_long)*3).in_dll(lib,'values')))", "1 7 7")
        run(ref, "--compare-plt", swapped(app), *pie, failure="PLT reference differs")
        run(ref, "--compare-data", swapped(ptr), *data, failure="dynamic observations differ")
        if producer == ref:
            run(ref, "--check", library, *shared)
            for tool in tools:
                host(tool)
                run(tool, "-o", "external", *pie)
                run(ref, "--compare-plt", "external", *pie)
                execute("external", 42)
                run(tool, "-o", "other.so", *data)
                run(ref, "--compare-data", "other.so", *data)
            unknown = assemble("unknown", CALLER.replace("op@API_1", "op@API_3"))
            run(ref, "-o", "bad", *pie[:3], unknown, library, failure="unresolved import")
        Path(library).unlink()

    duplicate = assemble("duplicate", PROVIDER.replace("op@API_1", "op@@API_1"))
    run(ref, "-o", "bad", *shared[:3], duplicate, failure="multiple default definitions")
    clash = assemble("clash", PROVIDER.replace("op@API_1", "op@API_2"))
    run(ref, "-o", "bad", *shared[:3], clash, failure="duplicate versioned definition")
    require(not Path("bad").exists(), "published a rejected version")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        check(ref, tools)
    print("Lean default and non-default symbol versions passed lookup, PLT, pointer and mutation checks")


if __name__ == "__main__":
    main()
