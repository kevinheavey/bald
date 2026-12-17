"""Exercise a single incremental LTCG output across edits and failed links."""
import re


def incremental_links(directory, tools, driver, env, pdbutil, run, verify_pe, pdb_check):
    env = dict(env, VSLANG="1033")
    common = ["/nologo", "/entry:entry", "/nodefaultlib", "/subsystem:console", "/opt:ref",
              "/ltcg:incremental", "/incremental:no"]
    sources = ["first", "second", "caller"]
    inputs = [s + ".obj" for s in sources]
    count = 50

    def compile_part(name, source):
        (directory / (name + ".c")).write_text(source, encoding="ascii")
        run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/Z7", "/GS-", "/Zl",
                        "/GL", name + ".c"], env)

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
        if mode == "warm" and (not stats or int(stats[1]) != 0):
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
    print("Incremental LTCG reuse, edit, rollback, damage recovery and /LTCGOUT passed")
