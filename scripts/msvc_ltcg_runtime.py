"""Check CRT entry selection and delayed imports against MSVC LINK."""
import re
import struct
import subprocess
from hashlib import sha256

from msvc_ltcg_incremental import compiled_nothing
from pe_verify import Checker, DELAY_IMPORT, Image


def cross_edits(directory, tools, driver, env, pdbutil, run, pdb_check, publish):
    # runtime_links leaves the static CRT objects from the /MT build.
    # Replace the archive, keeping the executable and IPDB paths stable.
    env = dict(env, VSLANG="1033")
    for name in ("cold", "warm", "edit", "repeat"):
        if name == "edit":
            (directory / "twice.cpp").write_text("int twice(int x) { return x*2+4; }", encoding="ascii")
            run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Z7", "/EHsc", "/MT", "twice.cpp"], env)
        if name in ("cold", "edit"):
            run(directory, [tools / "lib.exe", "/nologo", "/out:twice.lib", "twice.obj"], env)
        log = bytearray()
        run(directory, [*driver, "/ltcg:incremental", "/incremental:no", "/opt:ref", "/debug:full",
                        "/out:cross.exe", "/pdb:cross.pdb", "main.obj", "twice.lib"], env, capture=log)
        if name in ("warm", "repeat") and not compiled_nothing(log):
            raise RuntimeError(f"{name} did not reuse unchanged cross-target code: {log!r}")
        pdb_check(directory, "cross", pdbutil, ["main.cpp"])
        # C2 can inline twice into main. Both LINK and Bald then record
        # twice.cpp only in the file checksums, without its own line range.
        files = subprocess.check_output([pdbutil, "dump", "-files", directory / "cross.pdb"], timeout=120)
        digest = sha256((directory / "twice.cpp").read_bytes()).hexdigest().encode()
        if not any(digest in line and line.endswith(b"twice.cpp") for line in files.lower().splitlines()):
            raise RuntimeError(f"missing current twice.cpp checksum after {name}")
        publish(directory / "cross.exe", name)


def startup_links(directory, tools, driver, env, run, verify_pe):
    sources = {
        "anchor": "int anchor(void){return 1;}",
        "native": "int native(void){return 2;}",
        "main": "int main(void){return 41;}",
        "wmain": "int wmain(void){return 42;}",
        "WinMain": "int WinMain(void *a,void *b,char *c,int d){return 43;}",
        "wWinMain": "int wWinMain(void *a,void *b,short *c,int d){return 44;}",
        "boot": "int mainCRTStartup(void){return 45;}",
        "library": "int state=11; __declspec(dllexport) int read_state(void){return state;}",
        "attach": "extern int state; int DllMain(void *p,unsigned long r,void *x){if(r==1)state=47;return 1;}",
        "reader": """
__declspec(dllimport) void *LoadLibraryA(const char *);
__declspec(dllimport) void *GetProcAddress(void *, const char *);
__declspec(dllimport) void __stdcall ExitProcess(unsigned);
void entry(void) {
    int (*f)(void) = (int (*)(void))GetProcAddress(LoadLibraryA("active.dll"), "read_state");
    ExitProcess(f ? f() : 1);
}
""",
    }
    for name, text in sources.items():
        (directory / (name + ".c")).write_text(text, encoding="ascii")
    cl = [tools / "cl.exe", "/nologo", "/c", "/GS-", "/O2", "/MD"]
    run(directory, [*cl, "/GL", *(s + ".c" for s in sources if s not in ("native", "reader"))], env)
    run(directory, [*cl, "/GL-", "native.c", "reader.c"], env)
    for name in ("main", "wmain", "WinMain", "wWinMain", "boot", "attach"):
        run(directory, [tools / "lib.exe", "/nologo", f"/out:{name}.lib", name + ".obj"], env)
    flags = ["/nologo", "/incremental:no", "/opt:ref"]
    run(directory, [tools / "link.exe", *flags, "/nodefaultlib", "/entry:entry", "/subsystem:console",
                    "/out:reader.exe", "reader.obj", "kernel32.lib"], env)
    cases = [
        (41, "main.obj"), (42, "wmain.obj"), (43, "WinMain.obj"), (44, "wWinMain.obj"),
        (41, "anchor.obj /subsystem:console main.lib"),
        (41, "native.obj /subsystem:console /defaultlib:main"),
        (41, "anchor.obj /subsystem:console wmain.lib main.lib"),
        (42, "anchor.obj /subsystem:console /entry:wmainCRTStartup wmain.lib"),
        (43, "anchor.obj /subsystem:windows main.lib WinMain.lib"),
        (43, "native.obj /subsystem:windows /defaultlib:WinMain"),
        (44, "anchor.obj /subsystem:windows /entry:wWinMainCRTStartup wWinMain.lib"),
        (45, "boot.obj /subsystem:console /nodefaultlib"),
        (45, "anchor.obj /subsystem:console /nodefaultlib boot.lib"),
    ]
    for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver)]:
        for i, (expected, inputs) in enumerate(cases):
            exe = directory / f"{name}-{i}.exe"
            run(directory, [*cmd, *flags, f"/out:{exe.name}", *inputs.split()], env)
            verify_pe(exe)
            run(directory, [exe], env, expected)
        # A DLL can link successfully with the wrong DllMain. Load it in
        # a fresh process to check whether the attach callback actually ran.
        for expected, inputs in [(11, "attach.lib"), (11, "/defaultlib:attach"), (47, "attach.obj"),
                                 (47, "/include:DllMain attach.lib"), (11, "/noentry attach.lib")]:
            run(directory, [*cmd, *flags, "/dll", "/out:active.dll", "library.obj", *inputs.split()], env)
            verify_pe(directory / "active.dll")
            run(directory, [directory / "reader.exe"], env, expected)
    print("Console, GUI, wide, archive, custom and DLL startup matched LINK")
    embedded_roots(directory, tools, driver, env, run, verify_pe)
    template_links(directory, tools, driver, env, run, verify_pe)


def delay_links(directory, tools, driver, env, run, verify_pe):
    # Reuse the native anti-dependencies and /GL caller and slot in the
    # weak tests. Bind a real exported function through the delayed thunk.
    (directory / "delay.c").write_text("""
__declspec(dllimport) void *LoadLibraryA(const char *);
__declspec(dllimport) void *GetProcAddress(void *, const char *);
void *__delayLoadHelper2(void *desc, void **slot) {
    return *slot = GetProcAddress(LoadLibraryA("provider.dll"), "hook");
}
""", encoding="ascii")
    for obj, gl in [("delay", "/GL"), ("nativestub", "/GL-")]:
        run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GS-", "/Zl", gl,
                        f"/Fo{obj}.obj", "delay.c"], env)
    run(directory, [tools / "lib.exe", "/nologo", "/out:delay.lib", "delay.obj"], env)
    cases = [
        (61, "caller.obj provider.lib delay.obj"),
        (61, "forward.obj caller.obj provider.lib delay.lib"),
        (61, "reverse.obj dllcall.obj /defaultlib:provider.lib delay.lib"),
        (61, "reverse.obj dllcall.obj provider.lib hook.lib delay.obj"),
        (17, "reverse.obj dllcall.obj hook.lib provider.lib delay.obj"),
        (19, "pointer.obj dllcall.obj slot.obj provider.lib delay.lib"),
        (61, "dllcall.obj pointer.obj slot.obj provider.lib nativestub.obj"),
        (61, "decl4.obj caller.obj alt.obj provider.lib delay.lib"),
        (17, "caller.obj hook.obj"),
    ]
    flags = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:launch", "/incremental:no",
             "/opt:ref", "/delayload:provider.dll", "/delay:unload"]
    for i, (expected, inputs) in enumerate(cases):
        for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver)]:
            exe = directory / f"delayed-{name}-{i}.exe"
            args = inputs.split()
            if name == "link" and args[0] == "decl4.obj":
                # LINK 14.44 reports LNK1237 for a helper it discovers
                # after codegen. Use the same native helper as its oracle.
                args[-1] = "nativestub.obj"
            opts = [s for s in flags if s != "/nodefaultlib" or "/defaultlib:" not in inputs]
            run(directory, [*cmd, *opts, f"/out:{exe.name}", *args, "launch.obj", "kernel32.lib"], env)
            verify_pe(exe)
            run(directory, [exe], env, expected)
            pe = Image(exe.read_bytes())
            rva, size = pe.directory(DELAY_IMPORT)
            if bool(size) != (expected == 61):
                raise RuntimeError(f"{exe}: unexpected delay directory")
            if size:
                reader = Checker(pe)
                attrs, dll, _, _, ilt, _, unload, _ = struct.unpack("<8I", reader.read(rva, 32))
                names = reader.thunks(ilt, "provider")
                if (attrs != 1 or reader.cstring(dll) != b"provider.dll" or not unload or len(names) != 1
                        or reader.cstring(names[0] + 2) != b"hook"):
                    raise RuntimeError(f"{exe}: invalid delayed provider.dll!hook")
    print("Delayed imports, helper selection, unload tables and anti-dependencies passed")


def embedded_roots(directory, tools, driver, env, run, verify_pe):
    # No CRT in the test libraries. Every startup reference comes from the
    # selected object. Read the exported value with the existing native client.
    src = {
        "value": "int value(void){return 29;}",
        "user": "int main(void){return 13;}",
        "bootexe": "int value(void); int main(void); int mainCRTStartup(void){return value()+main();}",
        "entryopt": '#pragma comment(linker, "/entry:value")\n#pragma comment(linker, "/subsystem:console")\n',
        "subopt": '#pragma comment(linker, "/subsystem:console,6.00")\nint anchor(void){return 1;}',
        "exportopt": '#pragma comment(linker, "/export:read_state=value,@7")\nint unused(void){return 12;}',
        "getter": "int state=11; __declspec(dllexport) int read_state(void){return state;}",
        "bootdll": """
int value(void);
int DllMain(void*,unsigned long,void*);
int _DllMainCRTStartup(void*p,unsigned long r,void*x){return value() && DllMain(p,r,x);}
""",
        "stub": "int DllMain(void*p,unsigned long r,void*x){return 1;}",
        "userdll": "extern int state; int DllMain(void*p,unsigned long r,void*x){if(r==1)state=47;return 1;}",
    }
    for name, code in src.items():
        (directory / (name + ".c")).write_text(code, encoding="ascii")
    native = {"bootexe", "bootdll", "stub"}
    cl = [tools / "cl.exe", "/nologo", "/c", "/O2", "/Zl", "/GS-"]
    run(directory, [*cl, "/GL", *(s + ".c" for s in src if s not in native)], env)
    run(directory, [*cl, "/GL-", *(s + ".c" for s in src if s in native)], env)
    for name in ("entryopt", "exportopt"):
        run(directory, [*cl, "/GL-", f"/Fo{name}-native.obj", name + ".c"], env)
    for name in ("value", "user", "bootexe", "bootdll", "userdll", "combined"):
        members = ["bootdll.obj", "stub.obj"] if name == "combined" else [name + ".obj"]
        run(directory, [tools / "lib.exe", "/nologo", f"/out:{name}.lib", *members], env)
    flags = ["/nologo", "/incremental:no", "/opt:ref"]
    programs = [
        (29, "entryopt.obj value.lib"), (29, "entryopt-native.obj value.lib"),
        (13, "entryopt.obj /entry:main user.obj value.lib"),
        (42, "user.obj /subsystem:console /defaultlib:bootexe value.lib"),
        (42, "subopt.obj /defaultlib:bootexe /defaultlib:user /defaultlib:value"),
    ]
    dlls = [
        (29, "/noentry exportopt.obj value.lib"),
        (29, "/noentry exportopt-native.obj /defaultlib:value"),
        (47, "getter.obj /defaultlib:bootdll value.lib userdll.lib"),
        (47, "getter.obj /defaultlib:bootdll /defaultlib:value /defaultlib:userdll"),
        (11, "getter.obj userdll.lib /defaultlib:combined value.lib"),
        (47, "getter.obj /include:DllMain userdll.lib /defaultlib:combined value.lib"),
    ]
    for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver)]:
        for i, (expected, inputs) in enumerate(programs):
            exe = directory / f"startup-{name}-{i}.exe"
            run(directory, [*cmd, *flags, f"/out:{exe.name}", *inputs.split()], env)
            verify_pe(exe)
            run(directory, [exe], env, expected)
        for expected, inputs in dlls:
            run(directory, [*cmd, *flags, "/dll", "/out:active.dll", *inputs.split()], env)
            verify_pe(directory / "active.dll")
            run(directory, [directory / "reader.exe"], env, expected)
    print("Embedded /ENTRY, /SUBSYSTEM and /EXPORT roots and native startup dependencies matched LINK")


def template_links(directory, tools, driver, env, run, verify_pe):
    # Two TUs instantiate the same vtable, RTTI, function template and mutable
    # inline variable. Tag the calls with the shared counter so silently keeping
    # two separate definitions is observable in the process exit code.
    (directory / "shared.hpp").write_text("""
struct Base {
    virtual int value(int) const = 0;
    virtual ~Base() = default;
};
template<class T> struct Derived : Base {
    inline static int calls = 0;
    __declspec(noinline) int value(int x) const override { return x + ++calls; }
};
template<class T> __declspec(noinline) int invoke(Base &b, T x) {
    return dynamic_cast<Derived<T> &>(b).value(x);
}
""", encoding="ascii")
    (directory / "left.cpp").write_text("""
#include "shared.hpp"
int other(Base &);
int main() {
    Derived<int> d;
    int x = invoke(d, 19);
    return x + other(d);
}
""", encoding="ascii")
    (directory / "right.cpp").write_text("""
#include "shared.hpp"
int other(Base &b) {
    Derived<int> d;
    int y = invoke(b, 20);
    return y + (d.calls != 2 ? 10 : 0);
}
""", encoding="ascii")
    cl = [tools / "cl.exe", "/nologo", "/c", "/MD", "/std:c++17", "/O2", "/EHsc"]
    run(directory, [*cl, "/GL", "left.cpp", "right.cpp"], env)
    run(directory, [*cl, "/GL-", "/Fonative-right.obj", "right.cpp"], env)
    # Only one of the two members appears in the archive index for invoke.
    # Selecting the other member for "other" must also preserve invoke's ABI.
    source = (directory / "right.cpp").read_text(encoding="ascii")
    (directory / "unused.cpp").write_text(source.replace("other(", "unused("), encoding="ascii")
    run(directory, [*cl, "/GL-", "unused.cpp"], env)
    lib = [tools / "lib.exe", "/nologo"]
    run(directory, [*lib, "/out:templates.lib", "native-right.obj", "unused.obj"], env)
    run(directory, [*lib, "/out:reverse.lib", "unused.obj", "native-right.obj"], env)
    for inputs in ("left.obj right.obj", "left.obj native-right.obj", "native-right.obj left.obj",
                   "left.obj templates.lib", "left.obj reverse.lib", "left.obj /defaultlib:templates"):
        for cmd in ([tools / "link.exe", "/ltcg"], driver):
            flags = ["/nologo", "/incremental:no", "/opt:ref,icf", "/out:templates.exe"]
            run(directory, [*cmd, *flags, *inputs.split()], env)
            verify_pe(directory / "templates.exe")
            run(directory, [directory / "templates.exe"], env, 42)
    print("IR and mixed C++ templates, RTTI and shared inline storage matched LINK")
