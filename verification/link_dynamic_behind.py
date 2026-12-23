"""Check the libraries that a program loads through others, as GNU ld and LLD treat them.

GNU ld follows DT_NEEDED. What it finds can define names for other libraries and ask the program for
names, which the program then exports. LLD only looks at the libraries of the command, but at all of them."""

import argparse
from contextlib import chdir
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_dynamic_archives import PIE, inputs
from link_dynamic_needed import needed
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, hosted, require, run


REFUSED = "undefined reference"


def function(name, body):
    return assemble(name, "".join(f".text\n.globl {f}\n.type {f},@function\n{f}:\n{code}\n.size {f},.-{f}\n"
                                  for f, code in body.items()))


def shared(path, obj, *args):
    path = Path(path)
    path.parent.mkdir(exist_ok=True)
    run("ld.bfd", "-shared", "-soname", path.name, "-o", path, obj, *args)


def start(name, body):
    return function(name, {"_start": body+"\nmov %eax,%edi\nmov $60,%eax\nsyscall"})


def observe(tool, args, library_path="."):
    """The status, dependencies and exports of a program, or None if the linker refuses it."""
    out = Path("app")
    out.unlink(missing_ok=True)
    p = subprocess.run([*tool, "-o", out, *args], capture_output=True, text=True, timeout=30)
    if p.returncode:
        require(p.returncode > 0 and REFUSED in p.stderr, (tool, args, p))
        return None
    rows = [r.split() for r in run("readelf", "-W", "--dyn-syms", out).splitlines()]
    exports = sorted(r[7] for r in rows if len(r) == 8 and r[4] == "GLOBAL" and r[6] not in ("UND", "ABS"))
    status = subprocess.run(["./app"], env={"LD_LIBRARY_PATH": library_path}, capture_output=True, timeout=10).returncode
    return status, needed(out), exports


def compare(ref, flavor, args, expected=None):
    """Our program has to behave like that of the other linker, and to pass the comparison."""
    theirs = observe([flavor], args)
    if theirs:
        compare_file(ref, "app", "--flavor", flavor, *args)
    ours = observe([ref, "--flavor", flavor], args)
    if ours:
        compare_file(ref, "app", "--flavor", flavor, *args)
    require(ours == theirs, (flavor, args, theirs, ours))
    if expected is not None:
        require((ours and ours[0]) == expected, (flavor, args, ours, expected))
    return ours


def chain(ref):
    """outer.so needs inner.so, which needs deep/leaf.so. Each also takes a name from the next but one."""
    shared("deep/leaf.so", function("leaf", {"leaf": "call hook@PLT\nadd $2,%eax\nret"}))
    inner = function("inner", {"inner": "jmp leaf@PLT"})
    shared("sub/inner.so", inner, "deep/leaf.so", "-rpath", "$ORIGIN/../deep", "--allow-shlib-undefined")
    outer = function("outer", {"outer": "call inner@PLT\npush %rax\ncall leaf@PLT\npop %rdx\nadd %edx,%eax\nret"})
    shared("outer.so", outer, "sub/inner.so", "-rpath", "$ORIGIN/sub", "--allow-shlib-undefined")
    app = function("app-hook", {"_start": "call outer@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall", "hook": "mov $19,%eax\nret"})
    pie = ["-pie", "--dynamic-linker", INTERP, "-rpath", "$ORIGIN"]
    for flags in ([], ["--as-needed"]):
        # GNU ld finds both libraries through the paths in the files and exports the hook.
        for files in (["outer.so"], ["outer.so", "sub/inner.so"], ["sub/inner.so", "outer.so"]):
            compare(ref, "ld.bfd", [*pie, "-rpath", "$ORIGIN/sub", *flags, app, *files], 42)
        # LLD does not see that leaf.so needs a name, so the program does not start.
        compare(ref, "ld.lld", [*pie, *flags, app, "outer.so"], 127)
        # Here, it has to know leaf.so.
        compare(ref, "ld.lld", [*pie, "-rpath", "$ORIGIN/sub:$ORIGIN/deep", *flags, app, "outer.so", "sub/inner.so", "deep/leaf.so"], 42)
    require(compare(ref, "ld.lld", [*pie, "-rpath", "$ORIGIN/sub", app, "outer.so", "sub/inner.so"]) is None, "expected an open reference")
    # A dropped library still counts for the exports of LLD.
    require(compare(ref, "ld.lld", [*pie, "--as-needed", app, "deep/leaf.so", "outer.so"], 42)[1] == ["outer.so"], "expected one dependency")
    # Without the check of libraries, GNU ld does not look for more of them.
    compare(ref, "ld.bfd", [*pie, "--allow-shlib-undefined", app, "outer.so"], 127)
    # The needed library that a program defines a name for may be anywhere on the path.
    plain = start("app-plain", "call outer@PLT")
    require(compare(ref, "ld.bfd", [*pie, plain, "outer.so"]) is None, "expected a missing hook")


def search(ref):
    """The first directory that has the library decides, and a file for another machine does not count."""
    shared("good/dep.so", function("good", {"dep": "mov $11,%eax\nret"}))
    shared("bad/dep.so", function("bad", {"other": "ret"}))
    for name, path in [("plain", []), ("given", ["-rpath", "$ORIGIN/good"]), ("lib", ["-rpath", "${ORIGIN}/$LIB:$ORIGIN/bad"])]:
        shared(f"parent-{name}.so", function("parent", {"parent": "jmp dep@PLT"}), "good/dep.so", *path)
    Path("lib64").mkdir(exist_ok=True)
    shutil.copy("good/dep.so", "lib64/dep.so")
    Path("junk").mkdir(exist_ok=True)
    data = bytearray(Path("good/dep.so").read_bytes())
    data[18] = 183
    Path("junk/dep.so").write_bytes(data)
    Path("text").mkdir(exist_ok=True)
    Path("text/dep.so").write_text("INPUT(other.o)")
    app = start("app", "call parent@PLT")
    pie = ["-pie", "--dynamic-linker", INTERP, "--enable-new-dtags"]
    seen = set()
    for name, paths in product(("plain", "given", "lib"), (
            [], ["-rpath-link", "good"], ["-rpath-link", "bad:good"], ["-rpath-link", "bad", "-rpath-link", "good"],
            ["-rpath-link", "good:bad"], ["-rpath-link", "none:junk:text:good"], ["-rpath", "bad", "-rpath-link", "good"],
            ["-rpath", "good"], ["-rpath", "bad:good"], ["-rpath-link", "$ORIGIN/good"], ["-rpath", "$ORIGIN/bad"],
            ["-rpath-link", ""], ["-L", "good"])):
        args = [*pie, *paths, app, f"parent-{name}.so"]
        theirs, ours = (observe([tool], args, "good:.") for tool in ("ld.bfd", ref))
        # GNU ld also refuses a program if it does not find the library at all.
        found = theirs is not None or subprocess.run(["ld.bfd", "-o", "app", *args], capture_output=True, text=True).stderr.count("not found") == 0
        require(ours == theirs if found else ours[0] == 11, (args, theirs, ours, found))
        seen.add((theirs is not None, found))
    require(seen == {(True, True), (False, True), (False, False)}, seen)


def dropped(ref):
    """For LLD, a library that --as-needed drops still has its names and needs its own. For GNU ld it is gone."""
    shared("one.so", function("one", {"one": "mov $5,%eax\nret"}))
    shared("other.so", function("other", {"other": "ret"}))
    asks = function("asks", {"asks": "jmp one@PLT"})
    shared("open.so", asks)
    shared("closed.so", asks, "one.so", "-rpath", "$ORIGIN")
    shared("wrong.so", asks, "other.so", "-rpath", "$ORIGIN")
    plain, app = start("plain", "mov $3,%eax"), start("caller", "call asks@PLT")
    pie = ["-pie", "--dynamic-linker", INTERP, "-rpath", "$ORIGIN"]
    seen = set()
    for obj, middle, order, late, flavor in product((plain, app), ("open.so", "closed.so", "wrong.so"),
                                                    ([], ["one.so"], ["other.so"], ["one.so", "other.so"]), (False, True), ("ld.bfd", "ld.lld")):
        for files in ([obj, middle, *order], [obj, *order, middle]):
            result = compare(ref, flavor, [*pie, *([files.pop(0), files.pop(0)] if late else []), "--as-needed", *files])
            seen.add((flavor, result and result[0]))
    # LLD's program does not start if it only had the names of the dropped library.
    require(seen == {(f, status) for f in ("ld.bfd", "ld.lld") for status in (None, 3, 5)} | {("ld.lld", 127)}, seen)


def versions(ref):
    """A library that asks for answer@V takes that version from the program, but no other definition."""
    forms = inputs(True)
    for form in ("bare", "at", "default"):
        name, alias = ("impl", ".symver impl,answer@V") if form == "at" else ("answer", "")
        assemble(f"ask-{form}", f".text\n.globl ask\n.type ask,@function\nask: jmp {name}@PLT\n.size ask,.-ask\n{alias}\n")
        run("ld.bfd", "-shared", "-soname", f"ask-{form}.so", "-o", f"ask-{form}.so", f"ask-{form}.o", f"lib-{form}.so")
    app = start("app-ask", "call ask@PLT")
    count = 0
    for flavor, ask, own, more, flags in product(("ld.bfd", "ld.lld"), ("bare", "at", "default"), forms, ("none", "after", "before"),
                                                 ([], ["--as-needed"])):
        library = [f"lib-{ask}.so"]
        files = [*(library if more == "before" else []), f"ask-{ask}.so", *(library if more == "after" else [])]
        compare(ref, flavor, [*PIE, *flags, app, f"archive-{own}.o", *files])
        count += 1
    # The version has to exist, although the loader does without if the library has none at all.
    Path("wrong").mkdir(exist_ok=True)
    run("ld.bfd", "-shared", "-soname", "lib-at.so", "-o", "wrong/lib-at.so", "lib-bare.o")
    require(compare(ref, "ld.bfd", [*PIE, "-rpath-link", "wrong", app, "ask-at.so"]) is None, "expected a missing version")
    for flavor in ("ld.bfd", "ld.lld"):
        require(compare(ref, flavor, [*PIE, app, "ask-at.so", "wrong/lib-at.so"]) is None, "expected a missing version")
    return count


def runtimes(ref):
    """A library gets _Unwind_Resume or __tls_get_addr through another one."""
    flags = ["-fPIC", "-O1", "-fcf-protection=none"]
    base = "#include <string>\nthread_local int state = 40;\nint &cell() { return state; }\nint fail(int n) { std::string s(n, 'x'); throw (int)s.size(); }"
    outer = "#include <string>\nint fail(int); int &cell();\nint outer() { std::string s(30, 'y'); try { fail(2); } catch (int n) { return n+cell(); } return s.size(); }"
    for name, body in [("base", base), ("next", outer), ("main", "int outer(); int main() { return outer(); }")]:
        run("g++", *flags, "-c", "-x", "c++", "-", "-o", name+".o", source=body)
    run("g++", "-shared", "-Wl,-soname,base.so", "-o", "base.so", "base.o")
    # It has only one dependency, so its other names come from behind that one.
    run("ld.bfd", "-shared", "--eh-frame-hdr", "-soname", "next.so", "-o", "next.so", "next.o", "base.so", "-rpath", "$ORIGIN")
    require(needed("next.so") == ["base.so"], needed("next.so"))
    args = [a for a in hosted("-rpath", "$ORIGIN", "main.o", "next.so", "base.so") if a not in ("-lgcc_s", "-lstdc++", "-lm")]
    compare(ref, "ld.bfd", args, 42)
    require(compare(ref, "ld.lld", args) is None, "expected open references")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    ref = parser.parse_args().reference.resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        for part in (chain, search, dropped, runtimes):
            Path(part.__name__).mkdir()
            with chdir(part.__name__):
                part(ref)
        count = versions(ref)
    print(f"Lean matched GNU ld and LLD on libraries behind others, and in {count} links that ask for versions")


if __name__ == "__main__":
    main()
