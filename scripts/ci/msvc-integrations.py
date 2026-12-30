"""Combined MSVC PGO, delay imports, exceptions and compiler debug formats."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from msvc_profile_tools import environments


def test(bald, root, arch, tools, env, work, test_case):
    def run(*args, expected=0):
        proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=120)
        if proc.returncode != expected:
            raise RuntimeError(f"{args}: {proc!r}")
        return proc.stdout + proc.stderr

    def source(name, content):
        (work / name).write_text(content)

    cl = [tools / "cl.exe", "/nologo", "/c", "/O2", "/EHsc"]
    link = [tools / "link.exe", "/nologo"]
    driver = [bald, "--flavor", "lld-link", "/ltcg", "/time"]
    if arch == "x86":
        shutil.copy(root / "bin/Hostx86/x86/pgort140.dll", work)
    if test_case == "dll":
        if arch == "x64":
            source("export.c", "int answer(void){return 42;}")
            run(*cl, "/GL", "/GS-", "export.c")
            proof = [*driver, "/dll", "/nodefaultlib", "/noentry", "/export:answer",
                     "/out:p.dll", "/implib:p.lib", "/brepro", "--cache=proof", "export.obj"]
            for case in ("cold", "hit", "missing", "hit", "damaged"):
                if case == "missing":
                    (work / "p.lib").unlink()
                if case == "damaged":
                    (work / "p.lib").write_bytes(b"damaged")
                log = run(*proof)
                if (b"pe-c2-image-replay:" in log) != (case == "hit"):
                    raise RuntimeError(f"unexpected DLL work: {log!r}")
                if b"answer" not in run(tools / "dumpbin.exe", "/linkermember", "p.lib"):
                    raise RuntimeError("failed to restore the import library")
            print("Verified deterministic DLL and import library", flush=True)
        source("provider.c", "__declspec(dllexport) int step(int n) {return n+40;}")
        source("plugin.cpp", '''extern "C" __declspec(dllimport) int step(int);
extern "C" int impl(int x) {
    try { if (x<0) throw x; return step(x); } catch (int n) { return -n; }
}''')
        source("plugin.def", "LIBRARY plugin\nEXPORTS\n  compute=impl\n")
        source("client.c", "__declspec(dllimport) int compute(int); int main(void){ return compute(1)+compute(-1); }")
        run(*cl, "provider.c", "client.c")
        run(*link, "/dll", "/out:provider.dll", "provider.obj")
        run(*cl, "/GL", "plugin.cpp")
        for mode in ["/genprofile", "/useprofile"]:
            run(*driver, "/dll", "/out:plugin.dll", "/def:plugin.def", "/implib:plugin.lib",
                "plugin.obj", "provider.lib", "delayimp.lib", "/delayload:provider.dll", mode)
            run(*link, "client.obj", "plugin.lib", "/out:client.exe")
            run(work / "client.exe", expected=42)
            details = run(tools / "dumpbin.exe", "/imports", "/exports", "plugin.dll").lower()
            if (b"compute" not in details or b"delay load imports" not in details or b"provider.dll" not in details
                    or (b"pgort140.dll" in details) != (mode == "/genprofile")):
                raise RuntimeError(f"wrong imports: {details[:800]!r}")
            print("Verified", arch, "delay-loaded PGO DLL", mode, flush=True)
        return

    source("common.h", "struct Pair { int a,b; };\n")
    source("main.cpp", '#include "common.h"\nint add(Pair); int main() {return add({22,20});}')
    source("add.cpp", '#include "common.h"\n__declspec(noinline) int add(Pair v) {return v.a+v.b;}')
    for mode in ("shared", "separate", "mixed", "pch"):
        for name in ("main", "add"):
            opts = ["/Zi", f"/Fd{name if mode == 'separate' else 'compiler'}.pdb"]
            if mode == "pch":
                opts.extend(["/Yccommon.h" if name == "main" else "/Yucommon.h", "/Fppair.pch"])
            if mode == "mixed" and name == "add":
                opts = ["/Z7"]
            run(*cl, "/GL", *opts, name + ".cpp")
        for impl, args in (("link", [*link, "/ltcg"]), ("bald", [*driver, "--msvc-ltcg=" + str(tools / "link.exe")])):
            run(*args, "/debug", "/out:" + impl + ".exe", "main.obj", "add.obj")
            run(work / (impl + ".exe"), expected=42)
            dump = run("llvm-pdbutil.exe", "dump", "-modules", "-l", impl + ".pdb").lower()
            if b"add.cpp" not in dump or b"main.cpp" not in dump:
                raise RuntimeError(f"missing lines: {dump[:900]!r}")
        print("Verified LINK debug", arch, mode, flush=True)
        if mode == "shared":
            helper = "--msvc-c2-bc26=" + str(bald.with_name("bald-c2.exe"))
            flags = [*driver, helper, "/out:current.exe", "/debug", "main.obj", "/start-lib", "add.obj", "/end-lib"]
            run(*flags, "/genprofile")
            run(work / "current.exe", expected=42)
            for ltcg in ("/ltcg", "/ltcg:incremental"):
                for _ in range(2):
                    log = run(*flags, ltcg, "/useprofile")
                    run(work / "current.exe", expected=42)
                if b"pe-c2-replay:" not in log:
                    raise RuntimeError(f"missing /Zi companion replay {log!r}")
            print("Verified BC26 /Zi PGO", arch, flush=True)
    # C2 can omit static procedure owners during instrumentation.
    for side, value, body in [
        ("left", 10, "int left(int n){return local(n);}"),
        ("right", 30, "int left(int); int main(int n,char**v){return left(n)+local(n);}"),
    ]:
        source(side + ".cpp", "static __forceinline int bump(int n){return n+" + str(value) + ";}\n"
               "static __declspec(noinline) int local(int n){return bump(n);}\n" + body)
    for types in ("embedded", "separate", "plain", "shared"):
        if types == "embedded":
            run(*cl, "/GL", "/Z7", "left.cpp", "right.cpp")
        elif types == "plain":
            run(*cl, "/GL", "/Zi", "/Fdplain-static.pdb", "left.cpp", "right.cpp")
        elif types == "shared":
            for side in ("left", "right"):
                path = work / (side + ".cpp")
                code = path.read_text()
                # Keep named, observable functions on both sides of each local.
                first, last = "aaa_" + side, "zzz_" + side
                prefix = f"volatile int delta_{side};\n"
                for fn in (first, last):
                    prefix += f"__declspec(noinline) int {fn}(int n){{return n+delta_{side};}}\n"
                path.write_text(prefix + code.replace("local(n)", f"{last}(local({first}(n)))"))
            run(*cl, "/GL", "/Zi", "/Fdshared-static.pdb", "left.cpp", "right.cpp")
        else:
            # Independent compiler PDBs both start at ID 0x1000. Add a
            # prior compilation to one so the local procedures are distinct.
            source("prior.cpp", "int prior(int n){return n+1;}")
            run(*cl, "/GL", "/Zi", "/Fdleft.pdb", "prior.cpp")
            for side in ("left", "right"):
                run(*cl, "/GL", "/Zi", "/Fd" + side + ".pdb", side + ".cpp")
        for label, args in (("vendor", [*link, "/ltcg"]), ("test", driver),
                            ("inc", [*driver, "/ltcg:incremental"]),
                            ("explicit", [*driver, "--msvc-ltcg=" + str(tools / "link.exe")])):
            label += types
            for phase in ("/genprofile", "/useprofile"):
                run(*args, "/out:" + label + ".exe", "/debug", "left.obj", "right.obj", phase)
                run(work / (label + ".exe"), expected=42)
                records = run("llvm-pdbutil.exe", "dump", "-symbols", "-l", label + ".pdb").lower()
                for side in (b"left", b"right"):
                    if side + b".cpp" not in records or not any(
                        side + b".obj" in module and b"`local`" in module and b"(bump)" in module
                        for module in records.split(b"\nmod ")
                    ):
                        raise RuntimeError(f"missing procedure, inline site or source for {side} in {label} {phase}")
            print("Verified same-named local and inline debug PGO", label, arch, flush=True)


if __name__ == "__main__":
    for root, arch, tools, env in environments():
        if root.name.startswith("14.44."):
            with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
                test(Path(sys.argv[1]).resolve(), root, arch, tools, env, Path(directory), sys.argv[2])
