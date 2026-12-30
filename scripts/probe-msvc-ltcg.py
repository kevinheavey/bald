"""Test symbol discovery and replay of actual MSVC incremental LTCG output.

Run from an x64 VS Native Tools prompt or under Wine. See clanker-docs/msvc-ltcg.md.
"""
import argparse
import bisect
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path
from statistics import median
from time import perf_counter
from uuid import UUID

from pe_verify import ARM64, I386, IMPORT, Checker, Image, check

FLAGS = ["/nologo", "/nodefaultlib", "/machine:x64", "/entry:entry",
         "/subsystem:console", "/incremental:no", "/opt:ref"]
SOURCES = {
    "caller": "int f(int); int entry(void) { return f(20); }",
    "f": "int g(int); int f(int x) { return g(x) + 2; }",
    "g": "int g(int x) { return 2*x; }",
    "unused": "int missing(void); int unused(void) { return missing(); }",
}


def archive_definitions(path):
    # First linker member in an MSVC library. Only read probe-generated files.
    data = path.read_bytes()
    if not data.startswith(b"!<arch>\n/ ") or data[66:68] != b"`\n":
        raise ValueError(f"{path} has no first linker member")
    body = data[68:68 + int(data[56:66])]
    count, = struct.unpack_from(">I", body)
    names = body[4 + count * 4:].split(b"\0")
    if len(names) <= count or not all(names[:count]):
        raise ValueError(f"truncated index in {path}")
    return set(names[:count])


def run(directory, args, env, expect=0, diagnostic=None, *, capture=None):
    # Use the ordinary Wine Z: mapping for Windows executables. The host
    # Bald binary uses POSIX library paths in the same search order.
    if os.name != "nt" and Path(args[0]).suffix.lower() == ".exe":
        if env.get("LIB"):
            env = dict(env, LIB=";".join("Z:" + d.replace("/", "\\") if d.startswith("/") else d
                                         for d in env["LIB"].split(";")))
        args = ["wine64", args[0], *("Z:" + str(a).replace("/", "\\") if isinstance(a, Path) else a
                                     for a in args[1:])]
    with (directory / "probe.log").open("ab") as log:
        log.write((subprocess.list2cmdline(args) + "\n").encode())
        log.flush()
        start = perf_counter()
        result = subprocess.run(args, check=False, cwd=directory, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=120)
        elapsed = (perf_counter() - start) * 1000
        log.write(result.stdout)
        log.write(f"\nexit {result.returncode} in {elapsed:.2f} ms\n".encode())
    if result.returncode != expect:
        raise RuntimeError(f"{subprocess.list2cmdline(args)[-1000:]} returned {result.returncode}, expected {expect}: "
                           f"{result.stdout[-2000:].decode(errors='replace')}. See {directory / 'probe.log'}")
    if diagnostic and diagnostic not in result.stdout:
        raise RuntimeError(f"Missing {diagnostic!r} in {directory / 'probe.log'}")
    if capture is not None:
        capture.extend(result.stdout)
    return elapsed


def compile_units(directory, tools, env, sources, gl_units):
    for unit, source in sources.items():
        (directory / (unit + ".c")).write_text(source, encoding="ascii")
        run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GS-", "/Zl",
                        "/GL" if unit in gl_units else "/GL-", unit + ".c"], env)


def case(directory, tools, bald, env, archive):
    link = tools / "link.exe"
    sources = {k: v for k, v in SOURCES.items() if archive or k != "unused"}
    compile_units(directory, tools, env, sources, {"f", "g", "unused"})
    inputs = ["f.obj", "g.obj"]
    if archive:
        # A standalone f.obj needs g. LIB should list f but not its dependency.
        for name, members in [("f", ["f"]), ("gl", ["f", "g", "unused"])]:
            run(directory, [tools / "lib.exe", "/nologo", f"/out:{name}.lib",
                            *(m + ".obj" for m in members)], env)
            definitions = archive_definitions(directory / (name + ".lib"))
            print(name, "index", sorted(definitions))
            expected = {m.encode() for m in members}
            if definitions & {b"f", b"g", b"unused", b"missing"} != expected:
                raise RuntimeError(f"unexpected archive index for {name}")
        inputs = ["gl.lib"]
    run(directory, [link, *FLAGS, "/ltcg:incremental", "/ltcgout:generated.iobj",
                    "/out:reference.exe", "caller.obj", *inputs], env)
    run(directory, [directory / "reference.exe"], env, 42)
    print(directory.name, "MSVC reference passed")

    # Neither replay gets the original /GL inputs, library, .ipdb or reference EXE.
    failures = []
    for name, driver in [("bald", [bald, "--flavor", "lld-link"]), ("control", [link, "/ltcg:off"])]:
        try:
            replay_image(directory, name, driver, env)
        except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
            failures.append(f"{name}: {error}")
    if failures:
        raise RuntimeError(", ".join(failures))


def replay_image(directory, name, driver, env):
    replay = directory / name
    replay.mkdir()
    shutil.copyfile(directory / "caller.obj", replay / "caller.obj")
    shutil.copyfile(directory / "generated.iobj", replay / "generated.obj")
    run(replay, [*driver, *FLAGS, "/out:replay.exe", "caller.obj", "generated.obj"], env)
    verify_pe(replay / "replay.exe")
    run(replay, [replay / "replay.exe"], env, 42)
    print(directory.name, name, "replay passed")


def verify_pe(image):
    errors = check(image)
    if errors != []:
        raise RuntimeError(f"{image} failed PE checks: {errors}")


def build_launcher(directory, tools, env):
    # Returning from a raw PE entry point can terminate only the initial
    # thread. A loader thread can outlive it and change the process status.
    # Keep testing the original caller and return its value explicitly.
    launch = ("__declspec(dllimport) void __stdcall ExitProcess(unsigned); "
              "int entry(void); void launch(void) { ExitProcess(entry()); }")
    compile_units(directory, tools, env, {"launch": launch}, set())
    # The CRT-free toolset matrix can run without a Windows SDK.
    (directory / "exit.def").write_text("LIBRARY kernel32.dll\nEXPORTS\nExitProcess\n", encoding="ascii")
    run(directory, [tools / "lib.exe", "/nologo", "/machine:x64", "/def:exit.def", "/out:exit.lib"], env)


def dll_client(directory, driver, env, name, library):
    image = directory / (name + ".exe")
    flags = ["/entry:launch" if f == "/entry:entry" else f for f in FLAGS]
    run(directory, [*driver, *flags, f"/out:{image.name}", "caller.obj", library + ".lib",
                    "launch.obj", "exit.lib"], env)
    verify_pe(image)
    check_imports(image, [(b"kernel32.dll", b"ExitProcess"), ((library + ".dll").encode("ascii"), b"f")])
    run(directory, [image], env, 42)


def split_link(directory, tools, bald, env):
    # Give LINK an explicit root and a stand-in for the native definition.
    # The caller and the real implementation do not exist until after LTCG.
    sources = {"f": "int bump(int); int g(int); int f(int x) { return bump(g(x)); }",
               "g": SOURCES["g"], "unused": SOURCES["unused"],
               "stub": "int bump(int x) { return x-10; }"}
    compile_units(directory, tools, env, sources, {"f", "g", "unused"})
    run(directory, [tools / "lib.exe", "/nologo", "/out:gl.lib", "f.obj", "g.obj", "unused.obj"], env)
    run(directory, [tools / "link.exe", "/nologo", "/dll", "/noentry", "/nodefaultlib", "/machine:x64",
                    "/include:f", "/opt:ref", "/ltcg:incremental", "/ltcgout:generated.iobj",
                    "/out:NUL", "gl.lib", "stub.obj"], env)

    final = directory / "final"
    final.mkdir()
    shutil.copyfile(directory / "generated.iobj", final / "generated.obj")
    compile_units(final, tools, env, {"caller": SOURCES["caller"], "impl": "int bump(int x) { return x+2; }"}, set())
    driver = [bald, "--flavor", "lld-link"]
    run(final, [*driver, *FLAGS, "/out:direct.exe", "caller.obj", "impl.obj", "generated.obj"], env)
    verify_pe(final / "direct.exe")
    run(final, [final / "direct.exe"], env, 42)
    run(final, [*driver, "/dll", "/noentry", "/nodefaultlib", "/export:f", "/out:actual.dll",
                "/implib:actual.lib", "impl.obj", "generated.obj"], env)
    verify_pe(final / "actual.dll")
    build_launcher(final, tools, env)
    dll_client(final, driver, env, "client", "actual")
    print("Bald direct and DLL links passed with a new native callback")


def backend_path(bald, backend):
    path = backend.resolve()
    if os.name != "nt" and bald.suffix.lower() == ".exe":
        return "Z:" + str(path).replace("/", "\\")
    return str(path)


def benchmark(directory, tools, driver, inputs, flags, rounds, env, verify, *,
              reuse=False, full_debug=False, per_file=False, edit=None):
    # Keep the four-way fresh-output comparison separate from the two
    # repeat-link commands. Only the latter should ever reuse state.
    from msvc_ltcg_bench import check_reuse
    commands = {"link": [tools / "link.exe", "/ltcg"],
                "incremental": [tools / "link.exe", "/ltcg:incremental"],
                "bald": driver}
    if "/ltcg" in driver or any(str(arg).startswith("--msvc-c2=") for arg in driver):
        commands["bald-incremental"] = [*driver, "/ltcg:incremental"]
    if full_debug:
        commands = {"link-debug": commands["link"], "bald-debug": driver}
    if per_file:
        commands = {"link-off": [tools / "link.exe", "/ltcg:off"], "bald-off": [*driver, "/ltcg:off"]}
    env = dict(env, VSLANG="1033")
    groups = [list(commands)]
    if reuse:
        commands["link-warm"] = commands["incremental"]
        commands["bald-warm"] = commands["bald-incremental"]
        groups.append(["link-warm", "bald-warm"])
        if edit:
            commands["link-edit"] = commands["incremental"]
            commands["bald-edit"] = commands["bald-incremental"]
            groups.append(["link-edit", "bald-edit"])
    for order in groups:
        times = {label: [] for label in order}
        edited = order[0].endswith("-edit")
        warm = edited or order[0].endswith("-warm")
        for n in range(rounds + 1):
            current, check = edit(n) if edited else (inputs, verify)
            for label in order:
                exe = f"{label}.exe" if warm else f"{label}-{n}.exe"
                log = bytearray()
                ms = run(directory, [*commands[label], *flags, f"/out:{exe}", *current], env, capture=log)
                verify_pe(directory / exe)
                check(directory / exe)
                if n:
                    if warm:
                        print(directory.name, label, n, check_reuse(log.decode(errors="replace"), edited=edited))
                    times[label].append(ms)
            order = order[1:] + order[:1]
        for label, samples in times.items():
            if not samples:
                continue
            print(directory.name, label, f"median of {rounds} links {median(samples):.2f} ms",
                  "samples", " ".join(f"{t:.2f}" for t in samples))


def per_file_links(directory, tools, native, env, providers):
    # With all three inputs in IR the compiler can fold the entire call
    # chain to a constant. /LTCG:OFF must keep the translation units apart.
    compile_units(directory, tools, env, {"separate": SOURCES["caller"]}, {"separate"})
    inputs = ["separate.obj", *providers]

    def link(driver, stem, options):
        log = bytearray()
        image = directory / (stem + ".exe")
        run(directory, [*driver, *FLAGS, *options, f"/out:{image.name}", *inputs], env, capture=log)
        verify_pe(image)
        run(directory, [image], env, 42)
        pe = Image(image.read_bytes())
        return Checker(pe).read(pe.entry, 5), log

    off = ["/ltcg:incremental", "/ltcg:off", "/ltcgout:disabled.iobj"]
    reference, _ = link([tools / "link.exe"], "ref-off", off)
    separate, _ = link(native, "off", off)
    if any((directory / ("disabled." + ext)).exists() for ext in ("iobj", "ipdb")):
        raise RuntimeError("/LTCG:OFF emitted a combined compiler output")
    full, progress = link(native, "status", ["/ltcg:off", "/ltcg:status"])
    if separate != reference or separate == full:
        raise RuntimeError(f"per-file entry differs from LINK or lost the call: {separate}, {reference}, {full}")
    if b"LTCG 100%" not in progress:
        raise RuntimeError(f"missing /LTCG:STATUS completion: {progress!r}")
    _, quiet = link(native, "quiet", ["/ltcg:status", "/ltcg:incremental", "/ltcg:nostatus"])
    if b"LTCG 100%" in quiet or not (directory / "quiet.ipdb").is_file():
        raise RuntimeError("/LTCG:NOSTATUS failed to preserve incremental generation")
    _, repeat = link(native, "quiet", ["/ltcg:incremental", "/ltcg:status"])
    if b"Bald reused the unchanged MSVC LTCG object" not in repeat:
        raise RuntimeError(f"changing only progress settings invalidated the release object: {repeat!r}")
    for mode, diagnostic in [("pginstrument", b"profile-guided"), ("unknown", b"invalid /LTCG option")]:
        # Combined profile instrumentation cannot be used for per-file generation.
        incompatible = ["/ltcg:off"] if mode == "pginstrument" else []
        run(directory, [*native, *FLAGS, f"/ltcg:{mode}", *incompatible, "/out:unexpected.exe", *inputs],
            env, expect=1, diagnostic=diagnostic)
        if (directory / "unexpected.exe").exists():
            raise RuntimeError(f"/ltcg:{mode} emitted an ordinary executable")


def integrated(directory, tools, bald, env, backend, rounds):
    native = [bald, "--flavor", "lld-link"]
    driver = [*native, backend]

    def check_image(name, inputs, expected=42):
        run(directory, [*driver, *FLAGS, f"/out:{name}.exe", *inputs], env)
        verify_pe(directory / (name + ".exe"))
        run(directory, [directory / (name + ".exe")], env, expected)
        print(directory.name, name, "passed")

    if directory.name == "split":
        # Use the real callback. No stub, explicit root or prebuilt iobj.
        for name in ("caller.obj", "impl.obj", "launch.obj", "exit.lib"):
            shutil.copyfile(directory / "final" / name, directory / name)
        check_image("callback", ["caller.obj", "gl.lib", "impl.obj"])
        run(directory, [tools / "lib.exe", "/nologo", "/out:mixed.lib", "f.obj", "g.obj",
                        "unused.obj", "impl.obj"], env)
        check_image("mixed", ["caller.obj", "mixed.lib"])
        for library, symbol in [("gl.lib", b"bump"), ("/wholearchive:mixed.lib", b"missing")]:
            run(directory, [*driver, *FLAGS, "/out:failed.exe", "caller.obj", library], env,
                expect=1, diagnostic=symbol)
            if (directory / "failed.exe").exists():
                raise RuntimeError("backend failure left an output")
        print("missing callback and /wholearchive diagnostics passed")
        run(directory, [*driver, "/dll", "/noentry", "/nodefaultlib", "/export:f",
                        "/out:chosen.dll", "/implib:chosen.lib", "gl.lib", "impl.obj"], env)
        verify_pe(directory / "chosen.dll")
        dll_client(directory, native, env, "client", "chosen")
        (directory / "exports.def").write_text("EXPORTS\n  f\n", encoding="ascii")
        run(directory, [*driver, "/dll", "/noentry", "/nodefaultlib", "/def:exports.def",
                        "/out:from-def.dll", "/implib:from-def.lib", "gl.lib", "impl.obj"], env)
        verify_pe(directory / "from-def.dll")
        dll_client(directory, native, env, "def-client", "from-def")
        print("integrated /export and /def DLLs and native clients passed")
        return

    inputs = ["caller.obj", "gl.lib"] if directory.name == "archive" else ["caller.obj", "f.obj", "g.obj"]
    check_image("integrated", inputs)
    if backend == "/ltcg":
        # Match LINK when a build system omits /LTCG. Exercise standalone
        # objects and an archive selected by a native caller, including a
        # repeat link whose compiler disappeared after the first invocation.
        automatic = [*native, *FLAGS, "/incremental", "--cache=implicit.cache", "/out:implicit.exe", *inputs]
        run(directory, automatic, env)
        verify_pe(directory / "implicit.exe")
        run(directory, [directory / "implicit.exe"], env, 42)
        missing = dict(env, BALD_C2_DLL=env["BALD_C2_DLL"] + ".missing")
        run(directory, automatic, missing, expect=1, diagnostic=b"requires MSVC c2.dll")
        run(directory, [*native, *FLAGS, "/ltcg:off", "/out:off.exe", *inputs], missing,
            expect=1, diagnostic=b"requires MSVC c2.dll")
        per_file_links(directory, tools, native, env, inputs[1:])
        print(directory.name, "implicit /LTCG, cache veto, /LTCG:OFF and progress passed")
    if rounds:
        benchmark(directory, tools, driver, inputs, FLAGS, rounds, env,
                  lambda exe: run(directory, [exe], env, 42))
    if directory.name == "direct":
        if backend == "/ltcg" or backend.startswith("--msvc-c2="):
            compile_units(directory, tools, env, {"duplicate": "int f(int x) { return x; }"}, {"duplicate"})
            for extras, settings, expected in [
                (["duplicate.obj"], env, b"duplicate"),
                ([], dict(env, BALD_C2_DLL="c2.dll"), b"absolute path"),
                ([], dict(env, BALD_C2_DLL=env["BALD_C2_DLL"] + ".missing"), b"requires MSVC c2.dll"),
            ]:
                run(directory, [*driver, *FLAGS, "/out:invalid.exe", *inputs, *extras],
                    settings, expect=1, diagnostic=expected)
                if (directory / "invalid.exe").exists():
                    raise RuntimeError("C2 failure left an output")
            print("direct C2 rejects duplicate definitions and invalid compiler paths")
            # CPython places its runtime state in a nine-byte section. The
            # two COFF names must stay distinct until the final PE headers.
            compile_units(directory, tools, env, {"sections": """
#pragma section("PyRuntime", read, write)
__declspec(allocate("PyRuntime")) volatile int _PyRuntime = 42;
#pragma section("PyRuntimeData", read, write)
__declspec(allocate("PyRuntimeData")) volatile int _PyOtherGlobal = 17;
int entry(void) { return _PyRuntime + _PyOtherGlobal - 17; }
"""}, {"sections"})
            check_image("long-sections", ["sections.obj"])
            sections = Image((directory / "long-sections.exe").read_bytes()).sections
            if sum(s["name"] == "PyRuntim" for s in sections) != 2:
                raise RuntimeError("Long COFF section names collided before PE output")
        compile_units(directory, tools, env, {"caller": SOURCES["caller"]}, {"caller"})
        check_image("all-gl", inputs)
        compile_units(directory, tools, env, {"g": "int g(int x) { return 3*x; }"}, {"g"})
        check_image("all-gl", inputs, 62)
        compile_units(directory, tools, env, {
            "g": "extern int factor; int g(int x) { return factor*x; }",
            "data": "int factor = 2;",
        }, {"g"})
        check_image("native-data", [*inputs, "data.obj"])
    else:
        compile_units(directory, tools, env, {"plain": "int entry(void) { return 42; }"}, set())
        check_image("unselected", ["plain.obj", "gl.lib"])
        if backend == "/ltcg":
            run(directory, [*native, *FLAGS, "/out:unused.exe", "plain.obj", "gl.lib"], missing)
            run(directory, [directory / "unused.exe"], env, 42)


def pdb_lines(info):
    # llvm-pdbutil 19 can repeat the preceding module's lines for an
    # import or oldnames module with no debug stream. Consult the module
    # list so genuine duplicates and unknown filenames still get checked.
    empty = set()
    module = None
    lines = []
    for line in info.splitlines():
        if line.lstrip().startswith(b"Mod "):
            module = line.split(maxsplit=2)[1]
        elif line.lstrip().startswith(b"debug stream: 65535,"):
            empty.add(module)
        elif b"line/addr entries" in line and module not in empty:
            lines.append(line.strip())
    return lines


def misplaced_procedures(info):
    """Procedures that lie in another module's section contributions: a
    debugger then finds no line for their addresses. Folded functions share
    one contribution, which belongs to one of their modules."""
    contributions = sorted(
        (int(section), int(offset), int(size), int(module)) for module, section, offset, size in
        re.findall(rb"SC\[[^\]]*\]\s*\| mod = (\d+), (\d+):(\d+), size = (\d+)", info))
    module = None
    procedures = {}
    names = {}
    for line in info.splitlines():
        line = line.strip()
        if found := re.match(rb"Mod (\d+) \|", line):
            module = int(found[1])
        elif found := re.search(rb"\| S_[GL]PROC32 .*`(.*)`", line):
            name = found[1]
        elif found := re.match(rb"parent = .* addr = (\d+):(\d+), code size = [1-9]", line):
            address = int(found[1]), int(found[2])
            procedures.setdefault(address, set()).add(module)
            names[address] = name
    if not contributions or not procedures:
        raise RuntimeError("no section contributions or procedures in PDB dump")
    wrong = []
    for address, modules in procedures.items():
        if address[0] == 0:
            continue
        at = bisect.bisect_right(contributions, (*address, 1 << 32, 0)) - 1
        section, offset, size, owner = contributions[at]
        if at < 0 or section != address[0] or address[1] >= offset + size or owner not in modules:
            wrong.append(names[address])
    return wrong


def pdb_check(directory, name, pdbutil, sources):
    image = directory / (name + ".exe")
    verify_pe(image)
    pdb = directory / (name + ".pdb")
    info = subprocess.check_output([pdbutil, "dump", "-summary", "-modules", "-l", "-publics", "-symbols", "-section-contribs",
                                    pdb],
                                   timeout=120)
    (directory / (name + ".txt")).write_bytes(info)
    fields = dict(line.strip().split(b": ", 1) for line in info.splitlines()
                  if line.strip().startswith((b"GUID: ", b"Age: ")))
    guid = UUID(fields[b"GUID"].decode()).bytes_le
    if b"RSDS" + guid + struct.pack("<I", int(fields[b"Age"])) not in image.read_bytes():
        raise RuntimeError(f"image and PDB identities differ for {name}")
    for source in sources:
        if source.encode() not in info:
            raise RuntimeError(f"missing {source} in {pdb}")
    lines = pdb_lines(info)
    if not lines or any(line.startswith(b"0000:") for line in lines) or b"S_PUB32" not in info:
        raise RuntimeError(f"missing or discarded debug addresses in {pdb}")
    if wrong := misplaced_procedures(info):
        raise RuntimeError(f"{len(wrong)} procedures outside their module's contributions in {pdb}: {wrong[:5]}")
    print(name, len(lines), "line ranges and PE/PDB identity passed")
    return (len(lines), info.count(b"S_GPROC32 ") + info.count(b"S_LPROC32 "), info.count(b"S_INLINESITE "))


def cross_entry(path, tools, env):
    # Windows x64 runs x86 code directly, as does Windows on Arm for
    # its own compiler. A true cross-link can emulate this CRT-free entry.
    target = tools.name.lower()
    if os.name == "nt" and (target == "x86" or tools.parent.name.lower() == "hostarm64"):
        if Image(path.read_bytes()).machine != {"x86": I386, "arm64": ARM64}[target]:
            raise RuntimeError(f"wrong machine for {target}")
        run(path.parent, [path], env, 42)
        print(target, "native entry returned 42")
        return

    import unicorn as uc
    from unicorn import arm64_const as arm
    from unicorn import x86_const as x86

    image = Image(path.read_bytes())
    stop = 0x80000
    if target == "arm64" and image.machine == ARM64:
        cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        cpu.reg_write(arm.UC_ARM64_REG_LR, stop)
        pc, result = arm.UC_ARM64_REG_PC, arm.UC_ARM64_REG_W0
    elif target == "x86" and image.machine == I386:
        cpu = uc.Uc(uc.UC_ARCH_X86, uc.UC_MODE_32)
        cpu.mem_map(0x90000, 4096)
        cpu.reg_write(x86.UC_X86_REG_ESP, 0x90800)
        cpu.mem_write(0x90800, struct.pack("<I", stop))
        pc, result = x86.UC_X86_REG_EIP, x86.UC_X86_REG_EAX
    else:
        raise RuntimeError(f"unexpected machine for {target}")
    text = next(s for s in image.sections if s["name"] == ".text")
    start = image.image_base + text["va"]
    cpu.mem_map(start, (text["raw_size"] + 4095) & ~4095, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    cpu.mem_write(start, image.data[text["raw_at"]:text["raw_at"] + text["raw_size"]])
    cpu.emu_start(image.image_base + image.entry, stop, count=80)
    if cpu.reg_read(pc) != stop or cpu.reg_read(result) != 42:
        raise RuntimeError(f"wrong return from {target} entry")
    print(target, "emulated entry returned 42")


def debug_links(directory, tools, driver, env, pdbutil):
    for name in ("caller", "f", "g"):
        (directory / (name + ".c")).write_text(SOURCES[name], encoding="ascii")
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/GL", "/GS-", "/Zl", "/Z7", "/O2",
                    "caller.c", "f.c", "g.c"], env)
    run(directory, [tools / "lib.exe", "/nologo", "/out:fg.lib", "f.obj", "g.obj"], env)
    flags = [f for f in FLAGS if not f.startswith(("/machine:", "/opt:"))]
    cases = [("kept", "/opt:noref"), ("gc", "/opt:ref")]
    if tools.name.lower() == "x64":
        cases.append(("type-server", "/opt:noref"))
    for name, opt in cases:
        inputs = ["caller.obj", "fg.lib"]
        if name == "type-server":
            run(directory, [tools / "cl.exe", "/nologo", "/c", "/GL", "/GS-", "/Zl", "/Zi", "/Fdcompile.pdb",
                            "/O2", "caller.c", "f.c", "g.c"], env)
            inputs = ["caller.obj", "f.obj", "g.obj"]
        run(directory, [*driver, *flags, "/debug:full", opt, f"/out:{name}.exe", f"/pdb:{name}.pdb", *inputs], env)
        if tools.name.lower() == "x64":
            run(directory, [directory / (name + ".exe")], env, 42)
        else:
            cross_entry(directory / (name + ".exe"), tools, env)
        sources = ["caller.c"] if name == "gc" else ["caller.c", "f.c", "g.c"]
        lines, procedures, _ = pdb_check(directory, name, pdbutil, sources)
        if lines != len(sources) or procedures != len(sources):
            raise RuntimeError(f"{name} PDB has unexpected live procedures or line ranges")


    if tools.name.lower() == "x64" and driver[-1] == "/ltcg":
        # All three /Zi objects refer to compile.pdb. Concurrent converters
        # can fail with C1090 if they open that compiler PDB at the same time.
        for _ in range(2):
            run(directory, [*driver, *flags, "/ltcg:off", "/debug:full", "/opt:ref",
                            "/out:shared.exe", "caller.obj", "f.obj", "g.obj"], env)
            run(directory, [directory / "shared.exe"], env, 42)
            counts = pdb_check(directory, "shared", pdbutil, ["caller.c", "f.c", "g.c"])
            if counts[:2] != (3, 3):
                raise RuntimeError(f"/LTCG:OFF lost shared type-server debug records: {counts}")

    if tools.name.lower() != "x64" and driver[-1] == "/ltcg":
        # Reuse the archive and the original CRT-free caller on both targets.
        prefix = "_" if tools.name.lower() == "x86" else ""
        flags += ["/ltcg:incremental", "/debug:full", "/opt:ref", "/out:cross.exe",
                  "/pdb:cross.pdb", f"/include:{prefix}f", f"/include:{prefix}g"]
        from msvc_ltcg_incremental import compiled_nothing
        for warm in (False, True):
            log = bytearray()
            run(directory, [*driver, *flags, "caller.obj", "fg.lib"], dict(env, VSLANG="1033"), capture=log)
            if warm and not compiled_nothing(log):
                raise RuntimeError(f"expected unchanged cross-target code: {log!r}")
            cross_entry(directory / "cross.exe", tools, env)
            lines, procedures, _ = pdb_check(directory, "cross", pdbutil, ["caller.c", "f.c", "g.c"])
            if lines != 3 or procedures != 3:
                raise RuntimeError("cross-target incremental link lost debug records")


def runtime_links(directory, tools, driver, env, pdbutil, publish=None):
    (directory / "main.cpp").write_text("""
#include <windows.h>
#include <cstdio>
#include <numeric>
#include <vector>
extern int twice(int);
int main() {
    std::vector<int> v{3,9,9};
    int n = twice(std::accumulate(v.begin(), v.end(), 0));
    std::printf("sum %d\\n", n);
    return GetCurrentProcessId() ? n : 1;
}
""", encoding="ascii")
    (directory / "twice.cpp").write_text("int twice(int x) { return x*2; }", encoding="ascii")
    for runtime in ("MD", "MT"):
        run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Z7", "/EHsc", "/" + runtime,
                        "main.cpp", "twice.cpp"], env)
        # No /entry, /subsystem or explicit libraries. Require default CRT discovery.
        flags = ["/debug:full", "/pdb:MD.pdb"] if runtime == "MD" and pdbutil else []
        run(directory, [*driver, *flags, f"/out:{runtime}.exe", "main.obj", "twice.obj"], env)
        image = directory / (runtime + ".exe")
        verify_pe(image)
        if publish:
            publish(image, runtime)
        else:
            run(directory, [image], env, 42, diagnostic=b"sum 42")
        if flags:
            pdb_check(directory, runtime, pdbutil, ["main.cpp", "twice.cpp"])
        if not publish:
            print(runtime, "C++ and Windows SDK passed")
    if driver[-1] == "/ltcg":
        # Reuse the static runtime objects. Preserve CRT directives, member
        # names and independent native CodeView sections from both sources.
        run(directory, [tools / "lib.exe", "/nologo", "/out:per-file.lib", "twice.obj"], env)
        flags = ["/debug:full", "/pdb:per-file.pdb"] if pdbutil else []
        run(directory, [*driver, "/ltcg:off", *flags, "/out:per-file.exe", "main.obj", "per-file.lib"], env)
        image = directory / "per-file.exe"
        verify_pe(image)
        if flags:
            pdb_check(directory, "per-file", pdbutil, ["main.cpp", "twice.cpp"])
        if publish:
            publish(image, "per-file")
        else:
            run(directory, [image], env, 42, diagnostic=b"sum 42")
            print("C++ per-file conversion, runtime libraries and archive passed")


def cross_runtime(directory, tools, bald, env, pdbutil, output):
    from msvc_ltcg_runtime import cross_edits
    target = tools.name.lower()
    output.mkdir(parents=True, exist_ok=False)

    def publish(path, name):
        if Image(path.read_bytes()).machine != {"x86": I386, "arm64": ARM64}[target]:
            raise RuntimeError(f"wrong machine in {path}")
        shutil.copyfile(path, output / (name + ".exe"))
        print("Prepared", target, name, "for Windows execution")

    driver = [bald, "--flavor", "lld-link"]
    runtime_links(directory, tools, [*driver, "/ltcg"], env, pdbutil, publish)
    run(directory, [*driver, "/ltcg", "/out:lazy.exe", "main.obj", "/start-lib", "twice.obj", "/end-lib"], env)
    verify_pe(directory / "lazy.exe")
    publish(directory / "lazy.exe", "lazy")
    cross_edits(directory, tools, driver, env, pdbutil, run, pdb_check, publish)


def zlib_links(directory, tools, driver, env, pdbutil, source, reuse, rounds=0):
    files = sorted(source.glob("*.c"))
    for path in [*files, *source.glob("*.h"), source / "test" / "example.c"]:
        shutil.copyfile(path, directory / path.name)
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/I.", "/MD", "/Z7", "/GL", "/O2",
                    "example.c", *(path.name for path in files)], env)
    run(directory, [tools / "lib.exe", "/nologo", "/out:zlib.lib", *(path.stem + ".obj" for path in files)], env)

    def link_reference(name, mode):
        run(directory, [tools / "link.exe", "/nologo", mode, "/debug:full", f"/out:{name}.exe",
                        f"/pdb:{name}.pdb", "example.obj", "zlib.lib"], env)
        run(directory, [directory / (name + ".exe"), name + ".gz"], env, diagnostic=b"large_inflate(): OK")
        return pdb_check(directory, name, pdbutil, ["example.c", "deflate.c", "inflate.c"])

    if pdbutil:
        # C2 makes different inlining decisions in full and incremental
        # mode. Only the automatic driver supports full debug generation.
        reference = link_reference("reference", "/ltcg" if reuse else "/ltcg:incremental")
    for name in ("release", "debug") if pdbutil else ("release",):
        flags = ["/debug:full", "/pdb:debug.pdb"] if name == "debug" else []
        run(directory, [*driver, *flags, f"/out:{name}.exe", "example.obj", "zlib.lib"], env)
        verify_pe(directory / (name + ".exe"))
        run(directory, [directory / (name + ".exe"), name + ".gz"], env, diagnostic=b"large_inflate(): OK")
        if flags:
            observed = pdb_check(directory, name, pdbutil, ["example.c", "deflate.c", "inflate.c"])
            if reference != observed:
                raise RuntimeError(f"line, procedure or inline-site counts differ: {reference} vs {observed}")
            print("Zlib matched LINK for line ranges, procedures and inline sites", observed)
        print("zlib", name, "passed")
    if reuse and pdbutil:
        from msvc_ltcg_incremental import zlib_edits

        off_counts = set()

        def check_per_file(image):
            run(directory, [image, image.stem + ".gz"], env, diagnostic=b"large_inflate(): OK")
            off_counts.add(pdb_check(directory, image.stem, pdbutil, ["example.c", "deflate.c", "inflate.c"]))

        flags = ["/nologo", "/opt:ref", "/incremental:no", "/debug:full"]
        benchmark(directory, tools, driver, ["example.obj", "zlib.lib"], flags, rounds, env, check_per_file,
                  per_file=True)
        if len(off_counts) != 1:
            raise RuntimeError(f"per-file PDB counts differ: {off_counts}")
        print("Zlib /LTCG:OFF matched LINK for line ranges, procedures and inline sites", off_counts.pop())

        incremental = link_reference("ref-edit", "/ltcg:incremental")
        zlib_edits(directory, tools, driver, env, pdbutil, run, pdb_check, incremental)


def check_imports(image, expected):
    pe = Image(image.read_bytes())
    rva, size = pe.directory(IMPORT)
    reader = Checker(pe)
    observed = []
    if size:
        # verify_pe has already checked the table, names and terminator.
        while True:
            lookup, _, _, dll, iat = struct.unpack("<5I", reader.read(rva, 20))
            if not dll:
                break
            name = reader.cstring(dll).lower()
            for thunk in reader.thunks(lookup or iat, "provider"):
                observed.append((name, reader.cstring(thunk + 2)))
            rva += 20
    if sorted(observed) != sorted(expected):
        raise RuntimeError(f"{image}: expected imports {expected}, got {observed}")


def weak_links(directory, tools, driver, env):
    # A native entry point with a REL32 jump to a COFF weak external.
    # A separate object without code lets an IR caller use the same alias.
    def weak(name, primary, fallback, search, entry):
        strings = bytearray(4)

        def symbol(label, section=0, storage=2, aux=0):
            if len(label) > 8:
                offset = len(strings)
                strings.extend(label + b"\0")
                label = struct.pack("<II", 0, offset)
            return struct.pack("<8sIhHBB", label, 0, section, 0x20, storage, aux)

        sections = symbols = b""
        if entry:
            sections = struct.pack("<8sIIIIIIHHI", b".text", 0, 0, 5, 60, 65, 0, 1, 0, 0x60500020)
            sections += b"\xe9" + bytes(4) + struct.pack("<IIH", 1, 1, 4)
            symbols = symbol(b"entry", 1)
        symbols += symbol(primary, storage=105, aux=1)
        symbols += struct.pack("<II10x", 2 + int(entry), search) + symbol(fallback)
        header = struct.pack("<HHIIIHH", 0x8664, int(entry), 0, 20 + len(sections), len(symbols) // 18, 0, 0)
        struct.pack_into("<I", strings, 0, len(strings))
        (directory / name).write_bytes(header + sections + symbols + strings)

    caller = "int hook(void); int entry(void) { return hook(); }"
    alias = '#pragma comment(linker, "/alternatename:hook=alt")\n' + caller
    compile_units(directory, tools, env, {
        "caller": caller, "alias": alias, "native": alias,
        "override": "int helper(void); int hook(void) { return helper(); }",
        "helper": "int helper(void) { return 17; }",
        "step": "int step(void) { return 29; }",
        "dllcall": "__declspec(dllimport) " + caller,
        "nativecall": "__declspec(dllimport) " + caller,
        "provider": "__declspec(dllexport) int hook(void) { return 61; }",
        "slot": "int local(void) { return 19; } int (*slot)(void) = local;",
        "hook": "int hook(void) { return 17; }", "alt": "int alt(void) { return 42; }",
        "unused": "int missing(void); int alt(void) { return missing(); }",
    }, {"caller", "alias", "alt", "hook", "unused", "step", "dllcall", "slot"})
    run(directory, [tools / "link.exe", "/nologo", "/dll", "/noentry", "/nodefaultlib",
                    "/out:provider.dll", "/implib:provider.lib", "provider.obj"], env)
    verify_pe(directory / "provider.dll")
    build_launcher(directory, tools, env)
    weak("forward.obj", b"hook", b"__imp_hook", 4, False)
    weak("reverse.obj", b"__imp_hook", b"hook", 4, False)
    weak("pointer.obj", b"__imp_hook", b"slot", 4, False)
    for unit in ("hook", "alt", "unused"):
        run(directory, [tools / "lib.exe", "/nologo", f"/out:{unit}.lib", f"{unit}.obj"], env)
    run(directory, [tools / "lib.exe", "/nologo", "/out:mixed.lib",
                    "override.obj", "helper.obj", "alt.obj"], env)
    for search in (1, 2, 3, 4):
        weak(f"w{search}.obj", b"hook", b"alt", search, True)
        weak(f"decl{search}.obj", b"hook", b"alt", search, False)
        weak(f"step{search}.obj", b"hook", b"step", search, False)
    weak("last.obj", b"step", b"alt", 3, False)
    chain = ["caller.obj", "/alternatename:hook=step", "/alternatename:step=alt"]
    cases = [
        (42, ["w1.obj", "hook.lib", "alt.lib"]),
        (17, ["w2.obj", "hook.lib", "alt.lib"]),
        (42, ["w2.obj", "alt.lib"]),
        (17, ["w2.obj", "mixed.lib"]),
        (42, ["w3.obj", "mixed.lib"]),
        (42, ["w3.obj", "hook.lib", "alt.lib"]),
        (17, ["w3.obj", "alt.obj", "hook.obj"]),
        (42, ["caller.obj", "step3.obj", "last.obj", "alt.lib"]),
        (42, ["caller.obj", "/alternatename:hook=alt", "alt.lib"]),
        (42, ["alias.obj", "alt.lib"]),
        (42, ["native.obj", "alt.lib"]),
        (17, ["alias.obj", "unused.lib", "hook.lib"]),
        # First weak default wins unless an alias replaces an anti-dependency.
        (42, ["w1.obj", "step2.obj", "alt.obj", "step.obj", "hook.lib"]),
        (17, ["w2.obj", "step1.obj", "alt.obj", "step.obj", "hook.lib"]),
        (42, ["w3.obj", "step2.obj", "alt.obj", "step.obj", "hook.lib"]),
        (29, ["w4.obj", "step3.obj", "alt.obj", "step.obj", "hook.lib"]),
        (42, ["w3.obj", "step4.obj", "alt.obj", "step.obj"]),
        (17, ["w4.obj", "hook.obj", "alt.obj"]),
        # A pre-existing strong reference can search even with NOLIBRARY.
        (17, ["caller.obj", "decl1.obj", "hook.lib", "alt.lib"]),
        (17, ["caller.obj", "decl1.obj", "mixed.lib"]),
        (17, ["decl2.obj", "caller.obj", "mixed.lib"]),
        (17, ["caller.obj", "decl4.obj", "hook.lib", "alt.lib"]),
        (42, ["caller.obj", "decl3.obj", "hook.lib", "alt.lib"]),
        (42, ["caller.obj", "decl1.obj", "/alternatename:hook=alt", "alt.obj"]),
        (42, [*chain, "/include:step", "alt.lib"]),
        (29, [*chain, "step.obj", "alt.lib"]),
        (17, [*chain, "hook.lib", "alt.lib"]),
        # The function and its IAT slot are different addresses. Exercise
        # imported thunks, explicit pointers and local definitions in both orders.
        (61, ["decl4.obj", "caller.obj", "alt.obj", "provider.lib"]),
        (61, ["decl4.obj", "caller.obj", "alt.obj", "hook.lib", "provider.lib"]),
        (17, ["caller.obj", "decl4.obj", "alt.obj", "hook.lib", "provider.lib"]),
        (61, ["decl4.obj", "caller.obj", "alt.obj", "/defaultlib:provider.lib"]),
        (61, ["caller.obj", "decl4.obj", "alt.obj", "/defaultlib:provider.lib"]),
        (61, ["forward.obj", "caller.obj", "provider.lib"]),
        (61, ["caller.obj", "forward.obj", "provider.lib"]),
        (61, ["reverse.obj", "dllcall.obj", "provider.lib"]),
        (61, ["dllcall.obj", "reverse.obj", "provider.lib"]),
        (61, ["nativecall.obj", "reverse.obj", "alt.obj", "provider.lib"]),
        (61, ["reverse.obj", "nativecall.obj", "alt.obj", "provider.lib"]),
        (17, ["reverse.obj", "dllcall.obj", "hook.obj", "provider.lib"]),
        (17, ["reverse.obj", "dllcall.obj", "hook.lib", "provider.lib"]),
        (61, ["reverse.obj", "dllcall.obj", "provider.lib", "hook.lib"]),
        (17, ["reverse.obj", "dllcall.obj", "hook.obj"]),
        (19, ["pointer.obj", "dllcall.obj", "slot.obj", "provider.lib"]),
        (61, ["dllcall.obj", "pointer.obj", "slot.obj", "provider.lib"]),
    ]
    dump = [tools / "link.exe", "/dump", "/headers", "provider.dll"]
    banner = subprocess.check_output(dump if os.name == "nt" else ["wine64", *dump],
                                     cwd=directory, env=env, stderr=subprocess.STDOUT, timeout=30)
    version = re.search(rb"\b14\.(\d+)\.\d+\.\d+\b", banner)
    if not version:
        raise RuntimeError("Could not determine LINK version")
    # LINK 14.36 changed the treatment of a late strong reference after NOLIBRARY.
    late = ["decl1.obj", "caller.obj", "mixed.lib"]
    legacy = int(version[1]) < 36
    if legacy:
        cases.append((17, late))
    for i, (result, inputs) in enumerate(cases):
        linkers = [("link", [tools / "link.exe", "/ltcg:incremental"]), ("bald", driver)]
        # Use the combined LINK result for the per-file import checks too.
        # CVTCIL under Wine can leave a jump to the image header here.
        if driver[-1] == "/ltcg" and any(arg.endswith("provider.lib") for arg in inputs):
            linkers.append(("per-file", [*driver, "/ltcg:off"]))
        for name, linker in linkers:
            exe = f"{name}-{i}.exe"
            flags = [f for f in FLAGS if f != "/nodefaultlib" or "/defaultlib:provider.lib" not in inputs]
            launcher = any(arg.endswith("provider.lib") for arg in inputs)
            if launcher:
                flags[flags.index("/entry:entry")] = "/entry:launch"
            start = ["launch.obj", "exit.lib"] if launcher else []
            run(directory, [*linker, *flags, f"/out:{exe}", *inputs, *start], env)
            verify_pe(directory / exe)
            expected = [(b"kernel32.dll", b"ExitProcess")] if launcher else []
            if result == 61:
                expected.append((b"provider.dll", b"hook"))
            check_imports(directory / exe, expected)
            run(directory, [directory / exe], env, result)
    # LINK exits with the fatal LNK number. Unix truncates the status
    # returned through Wine to its low byte.
    failures = [
        (1120, [*chain, "alt.lib"]),
        (1120, [*chain, "alt.obj"]),
        (1120, ["alias.obj", "/alternatename:alt=hook"]),
        (1120, ["caller.obj", "decl1.obj", "alt.obj"]),
        (1120, ["caller.obj", "decl2.obj", "alt.lib"]),
        (1120, ["caller.obj", "decl4.obj", "alt.lib"]),
        (1120, ["w2.obj", "/include:hook", "alt.lib"]),
        (1227, ["w1.obj", "step3.obj", "alt.obj", "step.obj"]),
        (1227, ["w3.obj", "step3.obj", "alt.obj", "step.obj"]),
        (1120, ["reverse.obj", "dllcall.obj"]),
        (1120, ["dllcall.obj", "pointer.obj", "slot.obj"]),
        (1169, ["forward.obj", "caller.obj", "hook.obj", "provider.lib"]),
        (1169, ["dllcall.obj", "reverse.obj", "hook.obj", "provider.lib"]),
        (1169, ["dllcall.obj", "reverse.obj", "hook.lib", "provider.lib"]),
    ]
    if not legacy:
        failures.append((1120, late))
    for i, (code, inputs) in enumerate(failures):
        run(directory, [tools / "link.exe", "/ltcg:incremental", *FLAGS, f"/out:ref-fail-{i}.exe", *inputs],
            env, expect=code if os.name == "nt" else code & 255, diagnostic=f"LNK{code}".encode())
        modes = [("fail", [])]
        if code == 1169 and driver[-1] == "/ltcg":
            modes.append(("per-file-fail", ["/ltcg:off"]))
        for mode, extra in modes:
            image = f"{mode}-{i}.exe"
            run(directory, [*driver, *extra, *FLAGS, f"/out:{image}", *inputs], env, expect=1, diagnostic=b"hook")
            if (directory / image).exists():
                raise RuntimeError(f"unexpected output for failed link with {inputs}")
    print(f"Matched LINK for {len(cases)} successful and {len(failures)} rejected weak links")
    print("Weak externals, overrides, aliases and archive searches passed")


def bigobj_link(directory, tools, driver, env, pdbutil):
    # Each function contributes code, CodeView, pdata and xdata. More than
    # 32K functions also puts some associative COMDAT parents above 65535.
    count = 34000
    units = []
    for start in range(0, count, 2000):
        unit = f"unit{start}"
        units.append(unit)
        body = "".join(f"int fn{i}(int x) {{ return adjust(x)+{i}; }}\n" for i in range(start, start + 2000))
        (directory / (unit + ".c")).write_text("int adjust(int);\n" + body, encoding="ascii")
    declarations = "".join(f"int fn{i}(int);\n" for i in range(count))
    pointers = ",".join(f"fn{i}" for i in range(count))
    caller = ("int adjust(int x) { return x+1; }\n" + declarations +
              "int (*volatile table[])(int)={" + pointers + "};\n" +
              f"int entry(void) {{ return table[{count-1}](41)-{count-1}; }}")
    compile_units(directory, tools, env, {"caller": caller}, set())
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/GL", "/GS-", "/Zl", "/Gy", "/Z7",
                    "/bigobj", "/O2", *(u + ".c" for u in units)], env)
    flags = [f for f in FLAGS if not f.startswith("/opt:")]
    inputs = ["caller.obj", *(u + ".obj" for u in units)]
    links = [("reference", [tools / "link.exe", "/ltcg:incremental", "/ltcgout:ref.iobj"]),
             ("large", driver)]
    if "/ltcg" in driver:
        links.append(("large-edit", [*driver, "/ltcg:incremental"]))
    for name, linker in links:
        run(directory, [*linker, *flags, "/debug:full", f"/out:{name}.exe", f"/pdb:{name}.pdb", *inputs], env)
        verify_pe(directory / (name + ".exe"))
        run(directory, [directory / (name + ".exe")], env, 42)
        lines, procedures, _ = pdb_check(directory, name, pdbutil, [u + ".c" for u in units])
        if (lines, procedures) != (count, count):
            raise RuntimeError(f"{name}: expected {count} live functions, got {lines} ranges and {procedures} procedures")
    objects = ["ref.iobj"]
    if "/ltcg" in driver:
        from msvc_ltcg_incremental import REUSED
        objects.append("large-release.iobj")
        for warm in (False, True):
            log = bytearray()
            run(directory, [*driver, *flags, "/ltcg:incremental", "/opt:ref,noicf",
                            "/out:large-release.exe", *inputs], env, capture=log)
            verify_pe(directory / "large-release.exe")
            run(directory, [directory / "large-release.exe"], env, 42)
            if (REUSED in log) != warm:
                raise RuntimeError(f"unexpected bigobj reuse on warm={warm}: {log!r}")
    for obj in objects:
        with (directory / obj).open("rb") as file:
            header = file.read(56)
        if header[:6] != b"\0\0\xff\xff\x02\0" or struct.unpack_from("<I", header, 44)[0] <= 65535:
            raise RuntimeError(f"{obj} is not a bigobj with 32-bit section numbers")
    print("Bigobj image, unwind info and multi-module PDB passed")


def incompatible_link(directory, tools, driver, env, compiler):
    # The reference must reject this specific pair with C1047. Some pairs
    # actually work despite Microsoft's requirement for a toolset match.
    compile_units(directory, tools, env, {"caller": SOURCES["caller"]}, {"caller"})
    (directory / "f.c").write_text("int f(int x) { return x + 22; }", encoding="ascii")
    run(directory, [compiler, "/nologo", "/c", "/O2", "/GS-", "/Zl", "/GL", "f.c"], env)
    inputs = [*FLAGS, "/out:mixed.exe", "caller.obj", "f.obj"]
    # C1047 is followed by the fatal LINK error LNK1257.
    for command, code, message in [
        ([tools / "link.exe", "/ltcg"], 1257 if os.name == "nt" else 1257 & 255, b"C1047"),
        (driver, 1, b"MSVC LTCG failed"),
    ]:
        run(directory, [*command, *inputs], env, expect=code, diagnostic=message)
        if (directory / "mixed.exe").exists():
            raise RuntimeError("incompatible /GL input left an image")
    print("Incompatible /GL inputs rejected by LINK and direct C2")


def profile(directory, tools, bald, env):
    """Exercise the automatic backend, including the Linux to Wine boundary."""
    env = dict(env, BALD_CACHE=str(directory / "profile-cache"))
    (directory / "main.c").write_text("int sub(int); int main(int n, char **v) { return sub(n); }", encoding="ascii")
    (directory / "part.c").write_text("int sub(int n) { return n-1; }", encoding="ascii")
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "main.c", "part.c"], env)
    image = directory / "app.exe"
    driver = [bald, "--flavor", "lld-link", "/nologo", "/ltcg", "/out:app.exe", "/pgd:Training café.pgd",
              "main.obj", "/start-lib", "part.obj", "/end-lib"]
    run(directory, [*driver, "/genprofile"], env)
    run(directory, [image], env)
    if not list(directory.glob("*.pgc")):
        raise RuntimeError("Missing execution counts")
    for phase, expected in [("merge", b"profiled functions"), ("reuse", b"Bald reused the unchanged MSVC LTCG object")]:
        image.unlink()
        log = bytearray()
        run(directory, [*driver, "/useprofile", "/time"], env, capture=log)
        if f"pe-c2-profile-{phase}:".encode() not in log or expected not in log:
            raise RuntimeError(f"Unexpected profile {phase} result: {log!r}")
        run(directory, [image], env)
        run(directory, [image, "cold"], env, 1)
        if b"pe-c2-index-reuse:" not in log:
            raise RuntimeError(f"expected cached lazy input index: {log!r}")
        if phase == "reuse" and (b"pe-c2-replay:" not in log or b"pe-c2-helper:" in log):
            raise RuntimeError(f"expected replay without a compiler worker: {log!r}")
        print(f"Profile {phase} and lazy index verified", flush=True)
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Zi", "/Fdcompile.pdb",
                    "main.c", "part.c"], env)
    debug_driver = [flag for flag in driver if not str(flag).startswith("/pgd:")]
    for _ in range(2):
        log = bytearray()
        run(directory, [*debug_driver, "/debug", "/time"], env, capture=log)
        run(directory, [image], env)
    if b"pe-c2-replay:" not in log or b"pe-c2-index-reuse:" not in log:
        raise RuntimeError(f"expected /Zi replay with a mapped compiler PDB: {log!r}")
    print("Verified /Zi replay and lazy index", flush=True)
    run(directory, [*driver, "/ltcg:incremental", "/useprofile", "/debug"], env)
    (directory / "part.cpp").write_text('extern "C" int sub(int n) { return n+1; }')
    run(directory, [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Zi", "/Fdother.pdb",
                    "part.cpp"], env)
    for _ in range(2):
        log = bytearray()
        run(directory, [*driver, "/ltcg:incremental", "/useprofile", "/debug", "/time"], env, capture=log)
        run(directory, [image], env, 2)
    if b"pe-c2-replay:" not in log:
        raise RuntimeError(f"expected C++ debug profile replay: {log!r}")
    server = directory / "other.pdb"
    backup = server.with_suffix(".backup")
    server.rename(backup)
    try:
        log = bytearray()
        run(directory, [*driver, "/ltcg:incremental", "/useprofile", "/debug", "/time"], env,
            diagnostic=b"LNK4099", capture=log)
        if b"pe-c2-replay:" in log:
            raise RuntimeError("replayed despite a missing compiler PDB")
    finally:
        backup.rename(server)
    run(directory, [*driver, "/ltcg:incremental", "/useprofile", "/debug"], env)
    run(directory, [image], env, 2)
    print("Verified Wine edited C++ profile use and missing compiler PDB", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", default="bald.exe")
    parser.add_argument("--wine-msvc-drive", help="Wine drive mapped to the MSVC binary directory")
    parser.add_argument("--wine-msvc-bin", type=Path,
                        help="MSVC Hostx64 target tools directory for wine64")
    parser.add_argument("--work-dir", type=Path, help="parent directory for a fresh run and its logs")
    parser.add_argument("--backend", type=Path, help="also exercise --msvc-ltcg with LINK or a Wine launcher")
    parser.add_argument("--direct-c2", action="store_true",
                        help="test automatic /LTCG or use --backend to test a specific C2 companion")
    parser.add_argument("--profile", action="store_true",
                        help="only test direct x64 PGO training, count merging and object reuse")
    parser.add_argument("--incompatible-cl", type=Path, help="also test a known-incompatible x64 CL against direct C2")
    parser.add_argument("--rounds", type=int, default=0, help="compare integrated links to LINK /LTCG")
    parser.add_argument("--benchmark-projects", action="store_true",
                        help="download pinned zlib and Ninja sources and benchmark only those projects")
    parser.add_argument("--pdbutil", help="validate /Z7 and /Zi debug builds with this llvm-pdbutil")
    parser.add_argument("--runtime", action="store_true", help="also test C++ with an installed CRT and SDK")
    parser.add_argument("--cross-runtime", type=Path, metavar="DIR",
                        help="only build x86 or ARM64 C++ runtime tests for execution on a separate Windows host")
    parser.add_argument("--bigobj", action="store_true", help="exercise 34,000 functions and 32-bit COFF indices")
    parser.add_argument("--zlib", type=Path, help="also build and run the example from a zlib 1.3.1 source tree")
    args = parser.parse_args()
    integrated_link = args.direct_c2 or args.backend
    if (args.runtime or args.pdbutil or args.zlib or args.rounds) and not integrated_link:
        parser.error("integrated tests require --direct-c2 or --backend")
    if args.rounds < 0:
        parser.error("--rounds requires a nonnegative count")
    if args.benchmark_projects and not (args.direct_c2 and args.rounds):
        parser.error("--benchmark-projects requires --direct-c2 and positive --rounds")
    bald = shutil.which(args.bald)
    if not bald:
        parser.error("Bald executable missing")
    bald = Path(bald).resolve()
    env = os.environ.copy()
    if args.wine_msvc_drive and not args.wine_msvc_bin:
        parser.error("--wine-msvc-drive needs --wine-msvc-bin")
    if args.wine_msvc_bin:
        if os.name == "nt" or not shutil.which("wine64"):
            parser.error("Wine mode requires wine64 on a Linux host")
        tools = args.wine_msvc_bin.resolve()
        env["WINEPATH"] = "Z:" + str(tools).replace("/", "\\")
    else:
        cl = shutil.which("cl.exe")
        if os.name != "nt" or not cl:
            parser.error("Requires a Visual Studio Native Tools prompt or --wine-msvc-bin")
        tools = Path(cl).resolve().parent
    if tools.name.lower() not in ("x64", "arm64", "x86") or not (tools / "cl.exe").is_file():
        parser.error("Select the x64, x86 or ARM64 MSVC target tools")
    if args.profile and (not args.direct_c2 or args.backend or tools.name.lower() != "x64"):
        parser.error("--profile requires automatic x64 --direct-c2")
    if args.incompatible_cl and (not args.direct_c2 or tools.name.lower() != "x64"):
        parser.error("--incompatible-cl requires x64 and --direct-c2")
    if args.bigobj and (tools.name.lower() != "x64" or not args.pdbutil):
        parser.error("--bigobj requires x64, --backend and --pdbutil")
    if tools.name.lower() != "x64" and (not args.pdbutil or args.zlib or args.runtime or args.rounds):
        parser.error("Cross targets require --pdbutil and --direct-c2 or --backend, without --runtime, --zlib or --rounds")
    if args.cross_runtime and (tools.name.lower() == "x64" or not args.direct_c2 or args.backend):
        parser.error("--cross-runtime requires x86 or ARM64 tools, --direct-c2 and --pdbutil")
    for key in ("CL", "_CL_", "LINK", "_LINK_"):
        env.pop(key, None)
    backend = "/ltcg"
    if args.backend:
        option = "--msvc-c2" if args.direct_c2 else "--msvc-ltcg"
        backend = f"{option}={backend_path(bald, args.backend)}"
    if args.direct_c2:
        dll = str(tools / "c2.dll")
        env["BALD_C2_DLL"] = "Z:" + dll.replace("/", "\\") if args.wine_msvc_bin else dll
    if args.wine_msvc_drive:
        letter = args.wine_msvc_drive.lower()
        prefix = Path(os.environ.get("WINEPREFIX", Path.home() / ".wine"))
        if len(letter) != 1 or not "a" <= letter <= "z" or not (prefix / "dosdevices" / (letter + ":")).samefile(tools):
            parser.error("Wine drive must map to the selected MSVC binary directory")
        env["BALD_C2_DLL"] = letter.upper() + r":\c2.dll"
        print("Using mapped C2", env["BALD_C2_DLL"], flush=True)
    root = Path(tempfile.mkdtemp(prefix="bald-ltcg-", dir=args.work_dir)).resolve()
    print("Results and logs in", root, flush=True)
    print("MSVC toolset", tools)
    if args.direct_c2 and not args.backend:
        print("Automatic /LTCG")
        # Exercise Native Tools discovery without a DLL override. The main
        # matrix also uses explicitly staged toolsets with the same headers.
        # os.environ is case-insensitive on Windows. Its plain dict copy
        # contains uppercase keys, so mixed-case lookups there silently fail.
        installed = os.environ.get("VCToolsInstallDir")
        if os.name == "nt" and installed and args.cross_runtime and tools.parent.parent == Path(installed) / "bin":
            env.pop("BALD_C2_DLL", None)
            print("Testing Native Tools C2 discovery for", tools.parent.name, tools.name)
        if os.name == "nt" and installed and Path(installed) / "bin/Hostx64/x64" == tools:
            native = env.copy()
            native.pop("BALD_C2_DLL", None)
            compile_units(root, tools, native, {"f": "int entry(void) { return 42; }"}, {"f"})
            run(root, [bald, "--flavor", "lld-link", "/ltcg", *FLAGS, "/out:auto.exe", "f.obj"], native)
            run(root, [root / "auto.exe"], native, 42)
            print("Native Tools C2 discovery passed")
    if args.profile:
        profile(root, tools, bald, env)
        return 0
    if args.cross_runtime:
        cross_runtime(root, tools, bald, env, args.pdbutil, args.cross_runtime.resolve())
        return 0
    if args.benchmark_projects:
        from msvc_ltcg_bench import projects
        driver = [bald, "--flavor", "lld-link", backend]
        from functools import partial
        check_debug = partial(pdb_check, pdbutil=args.pdbutil) if args.pdbutil else None
        source = projects(root, tools, driver, env, args.rounds, run, benchmark, check_debug)
        if args.pdbutil:
            directory = root / "zlib"
            directory.mkdir()
            zlib_links(directory, tools, driver, env, args.pdbutil, source, not args.backend, args.rounds)
        return 0
    # Record entry point names only. An export does not establish a usable ABI.
    run(root, [tools / "link.exe", "/dump", "/exports", tools / "c2.dll"], env)
    failures = 0
    core_names = ("direct", "archive", "split") if tools.name.lower() == "x64" else ()

    def run_core(name):
        directory = root / name
        directory.mkdir()
        try:
            if name == "split":
                split_link(directory, tools, bald, env)
            else:
                case(directory, tools, bald, env, name == "archive")
            if integrated_link:
                integrated(directory, tools, bald, env, backend, args.rounds)
            return 0
        except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as error:
            print(name, "failed", error)
            return 1

    from concurrent.futures import ThreadPoolExecutor
    workers = min(4, os.cpu_count() or 4)
    if core_names:
        if args.rounds > 0 or workers <= 1:
            for name in core_names:
                failures += run_core(name)
        else:
            with ThreadPoolExecutor(max_workers=min(workers, len(core_names))) as pool:
                failures += sum(pool.map(run_core, core_names))
    if integrated_link:
        driver = [bald, "--flavor", "lld-link", backend]
        tasks = []
        if args.incompatible_cl:
            incompatible_cl = args.incompatible_cl.resolve()

            def run_incompatible():
                directory = root / "incompatible"
                directory.mkdir()
                incompatible_link(directory, tools, driver, env, incompatible_cl)

            tasks.append(run_incompatible)
        if args.direct_c2 and tools.name.lower() == "x64":
            if not args.backend:
                from msvc_ltcg_definitions import definition_links
                from msvc_ltcg_incremental import cpp_debug_links, incremental_links, release_links
                from msvc_ltcg_libraries import lazy_links, library_links, optional_links, thin_links, weak_libraries
                from msvc_ltcg_runtime import delay_links, startup_links

            def run_weak():
                directory = root / "weak"
                directory.mkdir()
                weak_links(directory, tools, driver, env)
                if not args.backend:
                    weak_libraries(directory, driver, env, run, verify_pe)
                    if args.runtime:
                        delay_links(directory, tools, driver, env, run, verify_pe)

            tasks.append(run_weak)
            if not args.backend:
                if args.runtime:
                    def run_startup():
                        directory = root / "startup"
                        directory.mkdir()
                        startup_links(directory, tools, driver, env, run, verify_pe)

                    tasks.append(run_startup)
                    if args.pdbutil:
                        def run_cpp_debug():
                            directory = root / "cpp-debug"
                            directory.mkdir()
                            cpp_debug_links(directory, tools, driver, env, args.pdbutil, run, pdb_check)

                        tasks.append(run_cpp_debug)
                for subname, fn in [
                    ("definitions", definition_links),
                    ("libraries", library_links),
                    ("optional", optional_links),
                    ("lazy", lazy_links),
                    ("thin", thin_links),
                    ("release-reuse", release_links),
                ]:
                    def run_compile_probe(subname=subname, fn=fn):
                        directory = root / subname
                        directory.mkdir()
                        fn(directory, tools, driver, env, run, verify_pe, compile_units)

                    tasks.append(run_compile_probe)

                def run_incremental():
                    directory = root / "incremental"
                    directory.mkdir()
                    incremental_links(directory, tools, driver, env, args.pdbutil, run, verify_pe, pdb_check)

                tasks.append(run_incremental)
        for name, enabled, probe in [
            ("bigobj", args.bigobj, bigobj_link),
            ("debug", args.pdbutil, debug_links),
            ("runtime", args.runtime, runtime_links),
        ]:
            if enabled:
                def run_extra(name=name, probe=probe):
                    directory = root / name
                    directory.mkdir()
                    probe(directory, tools, driver, env, args.pdbutil)

                tasks.append(run_extra)
        if tasks:
            if workers <= 1 or len(tasks) == 1:
                for task in tasks:
                    task()
            else:
                with ThreadPoolExecutor(max_workers=min(workers, len(tasks))) as pool:
                    for future in [pool.submit(task) for task in tasks]:
                        future.result()
        if args.zlib:
            directory = root / "zlib"
            directory.mkdir()
            zlib_links(directory, tools, driver, env, args.pdbutil, args.zlib.resolve(),
                       args.direct_c2 and not args.backend, args.rounds)
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
