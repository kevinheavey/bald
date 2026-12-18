"""Selected MSVC default libraries must take part in the same C2 job."""
import os
import shutil


def library_links(directory, tools, driver, env, run, verify_pe, compile_units):
    search = directory / "lib path"
    search.mkdir()
    entry = "int bar(void); int entry(void){return bar();}"
    request = '#pragma comment(lib,"middle lib.lib")\n'
    include = '#pragma comment(linker,"/include:keepme")\n'
    sources = {
        "direct": request + include + entry,
        "native": request + include + entry,
        "command": entry,
        "ircommand": entry,
        "chain": '#pragma comment(lib,"bridge")\nint outer(void); int entry(void){return outer();}',
        "bridge": request + "int bar(void); int outer(void){return bar();}",
        "first": '#pragma comment(lib,"inner")\nint answer(void); int bar(void){return answer()+1;}',
        "keep": "int keepme(void){return 3;}",
        "answer": "int answer(void){return 41;}",
        "unused": '#pragma comment(lib,"does-not-exist")\nint unused(void){return 0;}',
        "plain": "int unrelated(void){return -1;}",
        "alternate": "int alternate(void){return -1;}",
    }
    gl = set(sources) - {"native", "command", "plain", "bridge", "alternate"}
    compile_units(directory, tools, env, sources, gl)
    for name, objects in [("inner", ["answer"]), ("middle lib", ["first", "keep", "unused", "plain"]),
                          ("bridge", ["bridge"])]:
        path = name + ".lib"
        run(directory, [tools / "lib.exe", "/nologo", "/out:" + path, *(s + ".obj" for s in objects)], env)
        shutil.move(directory / path, search / path)

    flags = ["/nologo", "/libpath:lib path", "/subsystem:console", "/entry:entry", "/incremental:no",
             "/opt:ref"]
    arguments = [
        ["direct.obj"], ["native.obj"], ["command.obj", "/defaultlib:middle lib"],
        ["ircommand.obj", "/defaultlib:middle lib"], ["chain.obj"],
        ["direct.obj", "/alternatename:bar=alternate", "alternate.obj"],
        ["native.obj", "lib path/middle lib.lib"],
    ]
    for i, args in enumerate(arguments):
        for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver),
                          ("implicit", driver[:-1])]:
            out = directory / f"{name}-{i}.exe"
            run(directory, [*cmd, *flags, f"/out:{out.name}", *args], env)
            verify_pe(out)
            run(directory, [out], env, 42)

    for i, args in enumerate([["direct.obj", "/nodefaultlib"], ["native.obj", "/nodefaultlib:middle lib.lib"],
                              ["direct.obj", "/nodefaultlib:inner.lib"]]):
        for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver)]:
            out = f"missing-{name}-{i}.exe"
            expect = (1120 if os.name == "nt" else 1120 % 256) if name == "link" else 1
            run(directory, [*cmd, *flags, f"/out:{out}", *args], env, expect=expect,
                diagnostic=b"LNK2001" if name == "link" else b"undefined")
            if (directory / out).exists():
                raise RuntimeError(f"link with a suppressed library created {out}")
    print("IR, native and command-line defaults, transitive and mixed archives and /NODEFAULTLIB passed")
