"""Check which ordering files LLVM drivers read and which function comes first."""
import struct
import subprocess

from linker_survey import linker_survey
from reference_lld import reference_lld


def check(command, argv, work, outcome):
    image = work / "out"
    image.unlink(missing_ok=True)
    result = subprocess.run([*command, *argv], cwd=work, capture_output=True, timeout=15)

    def require(condition):
        if not condition:
            raise AssertionError((command, argv, outcome, result.returncode, image.exists(), result.stderr[:300]))

    if outcome in ("error", "conflict"):
        require(result.returncode == 1 and not image.exists())
        if outcome == "conflict":
            require(b"may not be used together" in result.stderr)
        return
    require(result.returncode == 0)
    if outcome == "help":
        require(result.stdout and not image.exists())
        return
    require(image.is_file())
    data = image.read_bytes()
    # Each x86-64 function contains a distinct immediate. The input object
    # is unoptimized, so neither call can be folded into the entry point.
    f, g = (struct.pack("<I", n) for n in (0x11122334, 0x55667718))
    require(data.count(f) == data.count(g) == 1)
    return "fg" if data.index(f) < data.index(g) else "gf"


def histories(mode):
    def symbols(path):
        if mode == "macho":
            return ["-order_file", path]
        return [{"elf": "--symbol-ordering-file=", "coff": "/order:@", "mingw": "--Xlink=/order:@"}[mode] + path]

    help_arg = {"coff": "/help", "macho": "-help"}.get(mode, "--help")
    yield symbols("missing") + [help_arg], "help"
    yield symbols("missing") + symbols("order"), "gf"
    yield symbols("order") + symbols("missing"), "error"
    yield symbols("order") + symbols("reverse"), "fg"
    yield symbols("reverse") + symbols("order"), "gf"
    yield symbols("missing") + symbols("empty"), "ok"
    if mode == "macho":
        yield symbols("missing") + symbols(""), "fg"
        return
    if mode == "elf":
        graph = "--call-graph-ordering-file="
        off, on = "--no-call-graph-profile-sort", "--call-graph-profile-sort=hfsort"
    else:
        prefix = "--Xlink=/" if mode == "mingw" else "/"
        graph = prefix + "call-graph-ordering-file:"
        on = prefix + "call-graph-profile-sort"
        off = on + ":no"
    yield [graph + "missing", help_arg], "help"
    yield [off, graph + "graph", on], "gf"
    for bad in ("missing", "malformed", ""):
        yield [graph + bad, graph + "graph"], "gf"
        yield [graph + "graph", graph + bad], "error"
        yield [graph + bad, off], "fg"
        yield [off, graph + bad], "fg"
        yield [off, graph + bad, on], "error"
    for path in ("missing", "empty"):
        yield symbols(path) + [graph + path], "conflict"
        yield [graph + path] + symbols(path), "conflict"
        yield [graph + path, off] + symbols(path), "conflict"


def survey(linker, work):
    count = 0
    (work / "graph").write_text("g f 500\n")
    (work / "empty").write_text("")
    (work / "malformed").write_text("not an edge\n")
    for mode, target, driver, options in [
        ("elf", "x86_64-linux-gnu", "ld.lld", ["-e", "entry", "-o", "out"]),
        ("coff", "x86_64-pc-windows-msvc", "lld-link",
         ["/entry:entry", "/out:out", "/subsystem:console", "/nodefaultlib"]),
        ("mingw", "x86_64-pc-windows-msvc", "ld.lld", ["-m", "i386pep", "-e", "entry", "-o", "out"]),
        ("macho", "x86_64-apple-macosx10.15", "ld64.lld",
         ["-dylib", "-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-o", "out"]),
    ]:
        name = "_" if mode == "macho" else ""
        (work / "order").write_text(f"{name}g\n{name}f\n")
        (work / "reverse").write_text(f"{name}f\n{name}g\n")
        subprocess.run(["clang", "--target=" + target, "-ffunction-sections", "-fno-stack-protector",
                        "-x", "c", "-c", "-", "-o", "input.obj"], cwd=work, check=True,
                       input=b"int f(void){return 0x11122334;} int g(void){return 0x55667718;} "
                             b"int entry(void){return f()+g();}")
        for switches, outcome in histories(mode):
            argv = [*options, "input.obj", *switches]
            reference = check([reference_lld(driver)], argv, work, outcome)
            actual = check([linker, "--flavor", driver], argv, work, outcome)
            if actual != reference or (outcome in ("fg", "gf") and reference != outcome):
                raise AssertionError((mode, argv, outcome, reference, actual))
            count += 1
    print(f"Verified {count} ordering-file comparisons.")


if __name__ == "__main__":
    with linker_survey(__doc__) as (linker, work):
        survey(linker, work)
