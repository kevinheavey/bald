"""Check CRT entry selection and delayed imports against MSVC LINK."""
import struct

from pe_verify import Checker, DELAY_IMPORT, Image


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
int entry(void) {
    int (*f)(void) = (int (*)(void))GetProcAddress(LoadLibraryA("active.dll"), "read_state");
    return f ? f() : 1;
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
    flags = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:entry", "/incremental:no",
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
            run(directory, [*cmd, *opts, f"/out:{exe.name}", *args, "kernel32.lib"], env)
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
