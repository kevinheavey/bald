"""Exercise a single incremental LTCG output across edits and failed links."""
from collections import Counter
import os
import re

REUSED = b"Bald reused the unchanged MSVC LTCG object"


def compiled_nothing(log):
    """Whether Bald reused the whole object, or C2 every function in it."""
    return REUSED in log or re.search(rb"\b0 of [1-9]\d* functions", log) is not None


def incremental_links(directory, tools, driver, env, pdbutil, run, verify_pe, pdb_check):
    env = dict(env, VSLANG="1033")
    common = ["/nologo", "/entry:entry", "/nodefaultlib", "/subsystem:console", "/opt:ref",
              "/ltcg:incremental", "/incremental:no"]
    sources = ["first", "second", "caller"]
    inputs = [s + ".obj" for s in sources]
    count = 50

    def compile_part(name, source, *options):
        (directory / (name + ".c")).write_text(source, encoding="ascii")
        run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/Z7", "/GS-", "/Zl",
                        "/GL", *options, name + ".c"], env)

    def build_first(delta):
        compile_part("first", "".join(
            f"__declspec(noinline) int f{i}(int x) {{ return x + {i + (delta if i == 12 else 0)}; }}\n"
            for i in range(count)))

    build_first(0)
    compile_part("second", "".join(
        f"__declspec(noinline) int g{i}(int x) {{ return x - {i}; }}\n" for i in range(count)))
    names = [f"{prefix}{i}" for prefix in "fg" for i in range(count)]
    compile_part("caller", "".join(f"int {name}(int);\n" for name in names) +
                 "int entry(void) {return " + "+".join(f"{name}(1)" for name in names) + ";}")

    def link(name, expected, extra=(), mode=None):
        compiler = [tools / "link.exe"] if name == "ref" else driver
        exe = directory / (name + ".exe")
        log = bytearray()
        run(directory, [*compiler, *common, *extra, f"/out:{exe.name}", *inputs], env, capture=log)
        verify_pe(exe)
        run(directory, [exe], env, expected)
        stats = re.search(rb"(\d+) of (\d+) functions", log)
        if REUSED in log and (mode in ("cold", "edit") or extra or name == "ref"):
            raise RuntimeError(f"{name} unexpectedly bypassed code generation: {log!r}")
        if mode == "warm" and not compiled_nothing(log):
            raise RuntimeError(f"{name} did not reuse unchanged code: {log!r}")
        if mode == "edit" and (not stats or not 0 < int(stats[1]) < int(stats[2])):
            raise RuntimeError(f"{name} did not partially recompile: {log!r}")
        if mode == "cold" and stats and int(stats[1]) != int(stats[2]):
            raise RuntimeError(f"{name} reused invalid state: {log!r}")

    for name in ("ref", "bald"):
        link(name, 100, mode="cold")
        link(name, 100, mode="warm")
    build_first(7)
    for name in ("ref", "bald"):
        link(name, 107, mode="edit")

    files = [directory / f"bald.{ext}" for ext in ("iobj", "ipdb")]
    saved = [p.read_bytes() for p in files]
    build_first(9)
    run(directory, [*driver, *common, "/include:noSuchFunction", "/out:bald.exe", *inputs], env, expect=1)
    if saved != [p.read_bytes() for p in files]:
        raise RuntimeError("failed link changed the prior LTCG outputs")
    link("bald", 109, mode="edit")
    for path in files:
        data = bytearray(path.read_bytes())
        data[len(data) // 2] ^= 1
        path.write_bytes(data)
        link("bald", 109, mode="cold")
        path.unlink()
        link("bald", 109, mode="cold")

    flags = ["/ltcgout:custom state.bin"]
    if pdbutil:
        flags += ["/debug:full", "/pdb:custom.pdb"]
    link("custom", 109, flags, "cold")
    link("custom", 109, flags, "warm")
    if not all((directory / ("custom state.bin" + ext)).is_file() for ext in ("", ".ipdb")):
        raise RuntimeError("/LTCGOUT produced the wrong output names")
    if pdbutil:
        pdb_check(directory, "custom", pdbutil, [s + ".c" for s in sources])
    link("full", 109, ["/ltcg", "/ltcgout:full.iobj"])
    if not (directory / "full.iobj").is_file() or (directory / "full.ipdb").exists():
        raise RuntimeError("full LTCG should produce only the requested /LTCGOUT object")
    # Reusing all functions can still change data. Independently replay
    # the public object through LINK, including a switch to /Gy- and back.
    compile_part("read", "extern volatile int value; int entry(void){return value;}")
    inputs[:] = ["data.obj", "read.obj"]
    for output in ("data.iobj", "explicit.iobj"):
        extra = [] if output == "data.iobj" else ["/ltcgout:" + output]
        for step, value in enumerate((42, 47, 47, 48, 49, 50, 50)):
            if step not in (2, 6):
                options = ["/Od", "/Gy-"] if step in (3, 4) else []
                compile_part("data", f"volatile int value={value};", *options)
            link("data" if not extra else "override", value, extra, "warm" if step in (2, 6) else None)
            (directory / "replay.obj").write_bytes((directory / output).read_bytes())
            run(directory, [tools / "link.exe", *common, "/ltcg:off", "/out:replay.exe", "replay.obj"], env)
            run(directory, [directory / "replay.exe"], env, value)
    # Changing code can invalidate the whole pair. Several further /Gy-
    # links have no IPDB at all but must not leave a stale public object.
    inputs[:] = ["fallback-code.obj"]
    for value in range(51, 54):
        compile_part("fallback-code", f"int entry(void){{return {value};}}", "/Od", "/Gy-")
        link("data", value)
        (directory / "replay.obj").write_bytes((directory / "data.iobj").read_bytes())
        run(directory, [tools / "link.exe", *common, "/ltcg:off", "/out:replay.exe", "replay.obj"], env)
        run(directory, [directory / "replay.exe"], env, value)
    if pdbutil:
        # C2's incremental copier needs to rebase the inlinee type in a
        # copied function, even when a changed module supplied the table.
        compile_part("callee", "int twice(int x) {return 2*x;}")
        compile_part("outer", "int twice(int); int outer(int x) {return twice(x)+2;}")
        compile_part("start", "int outer(int); int entry(void) {return outer(20);}")
        inputs[:] = ["start.obj", "outer.obj", "callee.obj"]
        flags = ["/debug:full", "/include:outer", "/include:twice", "/pdb:inlined.pdb"]
        for iteration in range(4):
            if iteration == 2:
                compile_part("start", "int outer(int); int entry(void) {return outer(24);}")
            link("inlined", 42 if iteration < 2 else 50, flags, "warm" if iteration % 2 else None)
            pdb_check(directory, "inlined", pdbutil, ["start.c", "outer.c", "callee.c"])
            info = (directory / "inlined.txt").read_bytes()
            if b"S_CALLERS " in info or re.search(rb"inlinee[: =]+0x8[0-9A-Fa-f]{7}", info):
                raise RuntimeError("unresolved or incorrectly tagged incremental inlinee")
            names = re.findall(rb"inlinee: 0x\w+ \((.*?)\)", info)
            if iteration == 0:
                original = sorted(names)
            elif sorted(names) != original:
                raise RuntimeError("inlinee names changed between incremental generations")

        # C2 declines incremental generation for /Gy- inputs. Even without
        # an IPDB there can be separate type streams and /Gy functions.
        for name in ("callee", "outer", "start"):
            source = (directory / (name + ".c")).read_text(encoding="ascii")
            compile_part(name, source, "/Od", "/Gy-")
            link("fallback", 50, [*flags[:-1], "/pdb:fallback.pdb"])
            pdb_check(directory, "fallback", pdbutil, ["start.c", "outer.c", "callee.c"])
        # A leading /GL input without debug information can have a
        # module header with no associated type section.
        for name in ("outer", "callee"):
            compile_part(name, (directory / (name + ".c")).read_text(encoding="ascii"))
        for gy in ("Gy", "Gy-"):
            run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/" + gy,
                            "/GS-", "/Zl", "start.c"], env)
            for i, order in enumerate((["start", "outer", "callee"], ["outer", "start", "callee"])):
                inputs[:] = [name + ".obj" for name in order]
                name = f"untyped-{gy}{i}"
                link(name, 50, flags[:-1])
                pdb_check(directory, name, pdbutil, ["outer.c", "callee.c"])
    print("Incremental LTCG reuse, edit, rollback, damage recovery and /LTCGOUT passed")


def zlib_edits(directory, tools, driver, env, pdbutil, run, pdb_check, reference):
    env = dict(env, VSLANG="1033")
    for step in range(4):
        if step == 2:
            main = directory / "example.c"
            main.write_bytes(main.read_bytes().replace(b"large_inflate(): OK", b"large_inflate(): edited"))
            run(directory, [tools / "cl.exe", "/nologo", "/c", "/I.", "/MD", "/Z7", "/GL", "/O2", "example.c"], env)
        log = bytearray()
        run(directory, [*driver, "/ltcg:incremental", "/incremental:no", "/debug:full",
                        "/out:edit.exe", "/pdb:edit.pdb", "example.obj", "zlib.lib"], env, capture=log)
        run(directory, [directory / "edit.exe", "edit.gz"], env,
            diagnostic=b"large_inflate(): edited" if step >= 2 else b"large_inflate(): OK")
        stats = re.search(rb"(\d+) of (\d+) functions", log)
        if step % 2 and not compiled_nothing(log):
            raise RuntimeError(f"unchanged zlib functions were not reused: {log!r}")
        if step == 2 and (not stats or not 0 < int(stats[1]) < int(stats[2])):
            raise RuntimeError(f"expected a partial rebuild of zlib: {log!r}")
        observed = pdb_check(directory, "edit", pdbutil, ["example.c", "deflate.c", "inflate.c"])
        if reference != observed:
            raise RuntimeError(f"zlib line ranges, procedures or inline sites differ: {reference} vs {observed}")
        info = (directory / "edit.txt").read_bytes()
        # LINK can leave cross-scope IDs in its PDB. Bald resolves these
        # to local names. Check both lists and inline sites across edits.
        names = sorted(re.findall(rb"inlinee([: =]+)0x\w+ \((.*?)\)", info))
        if not names or b"S_CALLERS " in info or re.search(rb"inlinee[: =]+0x8[0-9A-Fa-f]{7}", info):
            raise RuntimeError("zlib contains invalid inlinee records")
        if not step:
            original = names
        elif names != original:
            raise RuntimeError("zlib inlinee names differ from full code generation")
    print("zlib warm codegen and partial edit matched the original debug records")


def procedure_owners(info, modules=(b"main.obj", b"case.obj", b"provider.obj")):
    # Follow S_OBJNAME across the PDB's module streams. The output can
    # order modules differently from LINK. Some older C2s spell pointer
    # widths explicitly or keep the local class method decorated.
    module = None
    result = Counter()
    for line in info.splitlines():
        if b"S_OBJNAME " in line:
            module = line.split(b"`", 2)[1].replace(b"/", b"\\").rsplit(b"\\", 1)[-1].lower()
        elif module in modules and (
                b"S_GPROC32 " in line or b"S_LPROC32 " in line):
            name = line.split(b"`", 1)[1].removesuffix(b"`").replace(b" __ptr64", b"")
            if re.fullmatch(rb"\?value@Local@\?A0x[0-9a-fA-F]+@@UEBAHXZ", name):
                name = b"`anonymous namespace'::Local::value"
            result[module, name] += 1
    return result


def cpp_debug_links(directory, tools, driver, env, pdbutil, run, pdb_check):
    # Copied C++ code can reorder both __CxxFrameHandler references and
    # weak destructor aliases. Two warm links also exercise the saved pair.
    (directory / "main.cpp").write_text("""
#include <string>
#include <vector>
int check(const std::vector<std::string>&);
int main() {
    std::vector<std::string> items = {"bald", "link"};
    try {return check(items);} catch (...) {return 7;}
}
""", encoding="ascii")
    (directory / "case.cpp").write_text("""
#include <string>
#include <stdexcept>
#include <vector>
__declspec(noinline) int check(const std::vector<std::string>& items) {
    if (items.at(0) != "bald") throw std::runtime_error("first item");
    return static_cast<int>(items.at(1).size()) + 38;
}
""", encoding="ascii")
    env = dict(env, VSLANG="1033")
    files = ["main.cpp", "case.cpp"]
    compiler = [tools / "cl.exe", "/nologo", "/c", "/MD", "/std:c++17", "/GL", "/O2", "/EHsc"]
    run(directory, [*compiler, "/Z7", *files], env)
    flags = ["/nologo", "/incremental:no", "/opt:ref,icf", "/debug:full", "main.obj", "case.obj"]

    def verify(label, *, full=False, fallback=False):
        mode = "/ltcg" if full else "/ltcg:incremental"
        steps = 2 if full else (3 if fallback else 4)
        for step in range(steps):
            name, cmd = ("reference", [tools / "link.exe"]) if step == 0 else ("copied", driver)
            name += "-" + label
            exe = directory / (name + ".exe")
            log = bytearray()
            run(directory, [*cmd, mode, *flags, f"/out:{exe.name}"], env, capture=log)
            run(directory, [exe], env, 42)
            if full and any(exe.with_suffix(ext).exists() for ext in (".iobj", ".ipdb")):
                raise RuntimeError(f"full debug link left incremental state for {exe.name}")
            if not fallback and step > 1 and not compiled_nothing(log):
                raise RuntimeError(f"expected unchanged C++ code on pass {step}: {log!r}")
            observed = pdb_check(directory, name, pdbutil, files)
            info = (directory / (name + ".txt")).read_bytes()
            names = Counter(re.findall(rb"inlinee[: =]+0x\w+ \((.*?)\)", info))
            owners = procedure_owners(info)
            if step == 0:
                reference, known, expected = observed, names, owners
            elif not owners or owners != expected:
                raise RuntimeError(f"procedure owners differ from LINK: {expected - owners} vs {owners - expected}")
            elif step == 1:
                # LINK can leave some cross-scope IDs unresolved. Every
                # inlinee it names must still be present in Bald's PDB.
                if not names or known - names:
                    raise RuntimeError(f"missing C++ inlinee names: {known - names}")
                original = names
            elif names != original:
                raise RuntimeError("inlinee names changed when copying C++ code")
            if step and re.search(rb"(?:inlinee|callee|caller)[: =]+0x8[0-9A-Fa-f]{7}", info):
                raise RuntimeError("unresolved cross-scope IDs in the linked PDB")
            if observed != reference:
                raise RuntimeError(f"C++ debug records differ from LINK: {reference} vs {observed}")
        if full:
            print("C++ full /LTCG debug records matched LINK", label, reference)
        elif fallback:
            print("Repeated C++ full codegen preserved PDB records", label, reference)
        else:
            print("Two warm C++ links preserved reuse and PDB records", label, reference)

    verify("embedded")
    # Cross-scope references can point to a different compiler PDB, even
    # when the local type and item numbers are the same in both files.
    run(directory, [*compiler, "/Zi", "/Fdcase-types.pdb", files[1]], env)
    verify("mixed")
    run(directory, [*compiler, "/Zi", "/Fdmain-types.pdb", files[0]], env)
    verify("separate")
    verify("full-separate", full=True)
    (directory / "case-types.pdb").unlink()
    run(directory, [*driver, "/ltcg:incremental", *flags, "/out:missing.exe"], env, diagnostic=b"LNK4099")
    run(directory, [directory / "missing.exe"], env, 42)
    pdb_check(directory, "missing", pdbutil, [files[0]])

    # /Z7 uses a .debug$P provider. /Zi uses a shared type server.
    # /Gy- leaves outlying COMDATs for templates, vftables and PCH data
    # but no IPDB. Check that these are assigned to the correct module.
    header = '#include "group.h"\n'
    (directory / "group.h").write_text(
        "#pragma once\n#include <string>\n#include <vector>\n#include <stdexcept>\n", encoding="ascii")
    (directory / "provider.cpp").write_text(header, encoding="ascii")
    for file in files:
        path = directory / file
        path.write_text(header + path.read_text(encoding="ascii"), encoding="ascii")
    # Force the vtable and type descriptor for a local type to survive
    # optimization even if C2 devirtualizes all calls.
    with (directory / "case.cpp").open("a", encoding="ascii") as output:
        output.write("""
namespace {
struct Local { virtual int value() const {return 38;} };
Local instance;
}
extern "C" const void* local_address() {return &instance;}
""")
    flags.extend(["provider.obj", "/include:local_address"])
    for fmt in ("Z7", "Zi"):
        for gy in ("Gy", "Gy-"):
            label = f"pch-{fmt}-{gy}"
            args = [*compiler, "/" + fmt, "/" + gy, "/Fpgroup.pch", "/Fdgroup.pdb"]
            run(directory, [*args, "/Ycgroup.h", "provider.cpp"], env)
            run(directory, [*args, "/Yugroup.h", *files], env)
            verify(label, fallback=gy == "Gy-")
            if gy == "Gy":
                verify("full-" + label, full=True)


def release_links(directory, tools, driver, env, run, verify_pe, compile_units):
    """Exercise changes that can affect specialization without renaming the function."""
    sources = {
        "entry": '#pragma comment(lib,"provider")\nint answer(int); int entry(void){return answer(7);}',
        "outside": "int answer(int); int other(void){return answer(12);}",
        "local": "int entry(void); int other(void){return entry()+11;}",
        "single": "int entry(void){return 42;}",
    }
    compile_units(directory, tools, env, sources, {"entry", "single"})
    for subdir, n in (("one", 35), ("two", 36)):
        root = directory / subdir
        root.mkdir()
        compile_units(root, tools, env, {
            "member": f"__declspec(noinline) int answer(int x){{return x+{n};}}"
        }, {"member"})
        run(root, [tools / "lib.exe", "/nologo", "/out:provider.lib", "member.obj"], env)
    common = ["/ltcg:incremental", "/nologo", "/incremental:no", "/subsystem:console", "/opt:ref"]

    def check(lib, result, expect, *flags, entry="entry", name="app", source="entry.obj"):
        exe = directory / (name + ".exe")
        log = bytearray()
        run(directory, [*driver, *common, "/out:" + exe.name, source, "/libpath:" + lib,
                        "/entry:" + entry, *flags], env, capture=log)
        verify_pe(exe)
        run(directory, [exe], env, result)
        if (REUSED in log) != expect:
            raise RuntimeError(f"{lib} {flags}, expected reuse {expect}, got {log!r}")

    check("one", 42, False)
    check("one", 42, True)
    check("two", 43, False)
    check("two", 43, True)
    check("two", 43, False, "/export:answer")
    check("two", 48, False, "outside.obj", entry="other")
    check("two", 54, False, "local.obj", entry="other")
    check("one", 42, False)
    check("one", 42, True)
    # Repeat a content change at the same path and preserve the old mtime.
    lib = directory / "one" / "provider.lib"
    old = lib.stat()
    lib.write_bytes((directory / "two" / "provider.lib").read_bytes())
    os.utime(lib, ns=(old.st_atime_ns, old.st_mtime_ns))
    check("one", 43, False)
    check("one", 43, True)
    # Change the native body while preserving the interface visible to IR.
    check("one", 48, False, "outside.obj", entry="other", name="native")
    check("one", 48, True, "outside.obj", entry="other", name="native")
    compile_units(directory, tools, env, {"outside": sources["outside"].replace("12", "18")}, set())
    check("one", 54, True, "outside.obj", entry="other", name="native")
    # Even a change to just the anonymous COFF timestamp must miss.
    # Identical generated bytes should be reusable on the following link.
    check("one", 42, False, name="stamp", source="single.obj")
    check("one", 42, True, name="stamp", source="single.obj")
    obj = directory / "single.obj"
    data = bytearray(obj.read_bytes())
    data[8] ^= 1
    obj.write_bytes(data)
    check("one", 42, False, name="stamp", source="single.obj")
    check("one", 42, True, name="stamp", source="single.obj")
    # An external type server adds an input outside the /GL payload.
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Zi", "/Zl", "/GS-",
                    "/Foexternal.obj", "/Fdexternal.pdb", "entry.c"], env)
    for _ in range(2):
        check("one", 43, False, name="external", source="external.obj")
    print("Incremental release reuse checked against library changes, exports and native callers")
