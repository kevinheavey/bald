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


def optional_links(directory, tools, driver, env, run, verify_pe, compile_units):
    sources = {
        "eager": "int plugin_zero(void){return 9;} int entry(void){return 42;}",
        "one": "int plugin_one(void){return 11;} int plugin_extra(void){return 13;}",
        "two": "int plugin_two(void){return 12;}",
        "bridge": "int plugin_one(void); int plugin_bridge(void){return plugin_one()+4;}",
        "poison": '#pragma comment(lib,"missing-optional")\nint poison(void){return 0;}',
        "native": "int entry(void){return 42;}",
    }
    compile_units(directory, tools, env, sources, set(sources) - {"bridge", "native"})
    run(directory, [tools / "lib.exe", "/nologo", "/out:plugins.lib",
                    "one.obj", "two.obj", "bridge.obj", "poison.obj"], env)
    flags = ["/nologo", "/subsystem:console", "/entry:entry", "/incremental:no", "/opt:ref,noicf"]
    cases = [
        (["/includeoptional:absent"], []),
        (["/includeoptional:plugin_zero"], []),
        (["/includeoptional:plugin_one"], ["one"]),
        (["/includeglob:plugin_[ot]*"], ["one", "two"]),
        (["/includeglob:plugin_z*"], ["zero"]),
        (["/includeglob:plugin_*"], ["zero", "one", "extra", "two", "bridge"]),
        (["/includeoptional:plugin_bridge"], ["bridge", "one"]),
        (["/include:plugin_one", "/includeoptional:plugin_extra"], ["one"]),
        (["/includeglob:absent*"], []),
        (["/includeoptional:plugin_one", "/includeoptional:plugin_extra"], ["one", "extra"]),
    ]
    # Expected roots from LLD with the same sources compiled /GL-.
    # The native entry also tests implicit LTCG discovery when only a
    # default library's optional index entries can trigger the retry.
    for entry in ("eager", "native"):
        cmd = [arg for arg in driver if entry == "eager" or arg != "/ltcg"]
        for library in ("plugins.lib", "/defaultlib:plugins.lib"):
            for i, (opts, expected) in enumerate(cases):
                name = f"opt-{entry}-{i}"
                exe = directory / (name + ".exe")
                run(directory, [*cmd, *flags, "/out:" + exe.name, "/map:" + name + ".map",
                                entry + ".obj", library, *opts], env)
                verify_pe(exe)
                run(directory, [exe], env, 42)
                symbols = (directory / (name + ".map")).read_bytes()
                present = {s for s in ("one", "two", "extra", "zero", "bridge")
                           if ("plugin_" + s).encode() in symbols}
                wanted = set(expected) - ({"zero"} if entry == "native" else set())
                if present != wanted:
                    raise RuntimeError(f"{entry} {library} {opts}: expected {wanted}, found {present}")
    print("Optional includes, globs and retained C2 definitions passed")


def lazy_links(directory, tools, driver, env, run, verify_pe, compile_units):
    call = "int bridge(void); int entry(void){return bridge()+1;}"
    bridge = "int answer(void); int bridge(void){return answer()+2;}"
    sources = {
        "call": call, "native": call, "ir": bridge, "middle": bridge,
        "first": "int answer(void){return 39;}",
        "second": "int answer(void){return 58;}",
        "plain": "int answer(void){return 15;}",
        "start": "int entry(void){return 42;}",
        "empty": "static int local(void){return 9;}",
        "plugin": "int keep(void){return 5;}",
        "poison": '#pragma comment(lib,"missing-lazy")\nint never(void){return 0;}',
        "bad": "int missing(void); int dead(void){return missing();}",
    }
    compile_units(directory, tools, env, sources, set(sources) - {"native", "middle", "plain", "bad", "start"})
    flags = ["/nologo", "/entry:entry", "/subsystem:console", "/incremental:no", "/opt:ref,noicf"]
    unused = ["empty.obj", "poison.obj", "bad.obj", "plugin.obj"]

    def check(name, result, inputs, extra=()):
        # Also check implicit detection when all /GL inputs are lazy.
        cmd = [arg for arg in driver if arg != "/ltcg" or not name.startswith("native")]
        exe = directory / (name + ".exe")
        run(directory, [*cmd, *flags, f"/out:{exe.name}", f"/map:{name}.map", *inputs, *extra], env)
        verify_pe(exe)
        run(directory, [exe], env, result)
        symbols = (directory / (name + ".map")).read_bytes()
        if (b" keep " in symbols) != bool(extra) or any(n in symbols for n in (b" never ", b" dead ")):
            raise RuntimeError(f"{name}: unexpected lazy definitions")

    for entry in ("call", "native"):
        for middle in ("ir", "middle"):
            key = entry + "-" + middle
            group = [entry + ".obj", "/start-lib", middle + ".obj", *unused]
            check(key, 42, [*group, "first.obj", "second.obj", "/end-lib"])
            check(key + "-order", 61, [*group, "second.obj", "first.obj", "/end-lib"])
            check(key + "-opt", 18, [*group, "plain.obj", "first.obj", "/end-lib"], ["/includeoptional:keep"])
    check("native-unused", 42, ["start.obj", "/start-lib", *unused, "/end-lib"])
    check("split", 42, ["/start-lib", "first.obj", "/end-lib", "call.obj",
                        "/start-lib", "middle.obj", *unused, "/end-lib"], ["/includeglob:k*"])
    print("Lazy groups preserved selection order, duplicate definitions, includes and transitive references")


def write_thin(path, members):
    """GNU thin archive with a first linker member and relative external paths."""
    import struct

    def header(key, size):
        return f"{key:<16}{0:<12}{0:<6}{0:<6}{0:<8}{size:<10}`\n".encode("ascii")

    long_names = bytearray()
    headers = bytearray()
    symbols = []
    for filename, names in members:
        ref = "/" + str(len(long_names))
        long_names.extend(filename.encode("ascii") + b"/\n")
        source = path.parent / filename
        symbols.extend((name, len(headers)) for name in names)
        headers.extend(header(ref, source.stat().st_size if source.exists() else 1))
    if len(long_names) % 2:
        long_names.extend(b"\n")
    strings = b"".join(name.encode("ascii") + b"\0" for name, _ in symbols)
    size = 4 + 4 * len(symbols) + len(strings)
    first = 8 + 60 + size + size % 2 + 60 + len(long_names)
    index = struct.pack(">I", len(symbols))
    index += b"".join(struct.pack(">I", first + off) for _, off in symbols) + strings
    path.write_bytes(b"!<thin>\n" + header("/", size) + index + b"\n" * (size % 2)
                     + header("//", len(long_names)) + long_names + headers)


def thin_links(directory, tools, driver, env, run, verify_pe, compile_units):
    call = "int bridge(void); int entry(void){return bridge()+1;}"
    step = "int answer(void); int bridge(void){return answer()+2;}"
    sources = {
        "call": call, "native": call, "ir": step, "middle": step,
        "first": "int answer(void){return 39;}",
        "second": "int answer(void){return 28;}",
        "start": "int entry(void){return 42;}",
        "extra": "int plugin(void){return 5;}",
        "poison": '#pragma comment(lib,"missing-lazy")\nint never(void){return 0;}',
    }
    compile_units(directory, tools, env, sources, set(sources) - {"native", "middle", "second", "start"})
    library = directory / "lib dir"
    library.mkdir()
    base = [("../middle.obj", ["bridge"]), ("../first.obj", ["answer"])]
    optional = [("../extra.obj", ["plugin"]), ("../poison.obj", ["never"]), ("../gone.obj", ["gone"])]
    write_thin(library / "indexed.lib", base + optional)
    # llvm-ar indexes the native members and skips MSVC /GL objects.
    write_thin(library / "partial.lib", [base[0], ("../first.obj", []),
               ("../extra.obj", []), ("../poison.obj", []), optional[-1]])
    write_thin(library / "reverse.lib", [("../ir.obj", ["bridge"]), ("../second.obj", ["answer"])])
    write_thin(library / "whole.lib", base)
    flags = ["/nologo", "/entry:entry", "/subsystem:console", "/incremental:no", "/opt:ref,noicf",
             "/libpath:lib dir"]

    def check(name, entry, library, expected, *extra):
        cmd = [arg for arg in driver if arg != "/ltcg" or entry not in ("native", "start")]
        exe = directory / (name + ".exe")
        run(directory, [*cmd, *flags, f"/out:{exe.name}", f"/map:{name}.map",
                        entry + ".obj", library, *extra], env)
        verify_pe(exe)
        run(directory, [exe], env, expected)
        symbols = (directory / (name + ".map")).read_bytes()
        if (b" plugin " in symbols) != bool(extra) or any(n in symbols for n in (b" never ", b" gone ")):
            raise RuntimeError(f"{name}: unexpected thin archive definitions")

    for entry in ("call", "native"):
        for stem, result in [("indexed", 42), ("partial", 42), ("reverse", 31)]:
            name = entry + "-" + stem
            lib = stem + ".lib"
            check(name, entry, lib, result)
            check(name + "-default", entry, "/defaultlib:" + lib, result)
            if stem != "reverse":
                check(name + "-optional", entry, lib, result, "/includeoptional:plugin")
                check(name + "-glob", entry, "/defaultlib:" + lib, result, "/includeglob:plug*")
        check(entry + "-whole", entry, "/wholearchive:whole.lib", 42)
    check("unused", "start", "partial.lib", 42)
    check("unused-default", "start", "/defaultlib:partial.lib", 42)
    run(directory, [*driver, *flags, "/out:missing.exe", "call.obj", "indexed.lib", "/include:gone"], env,
        1, b"gone.obj")
    print("Thin archive paths, native and IR indexes, omitted IR, transitive and optional members passed")


def weak_libraries(directory, driver, env, run, verify_pe):
    # Use the inputs from weak_links, including a weak declaration in
    # native COFF with a strong call from IR. Both ordinary and thin
    # archives must promote the native override even after C2 removes IR.
    flags = ["/nologo", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/opt:ref"]
    native = [("override.obj", ["hook"]), ("helper.obj", ["helper"])]
    write_thin(directory / "weak.lib", native + [("alt.obj", ["alt"])])
    write_thin(directory / "partial.lib", native + [("alt.obj", [])])
    for i, inputs in enumerate([["weak.lib"], ["partial.lib"],
                                ["/start-lib", "override.obj", "helper.obj", "alt.obj", "/end-lib"]]):
        for j, (entry, result) in enumerate([(["decl2.obj", "caller.obj"], 17), (["w3.obj"], 42)]):
            exe = directory / f"weak-library-{i}-{j}.exe"
            run(directory, [*driver, *flags, f"/out:{exe.name}", *entry, *inputs], env)
            verify_pe(exe)
            run(directory, [exe], env, result)
    print("Native overrides and weak aliases passed with /start-lib and thin archives")
