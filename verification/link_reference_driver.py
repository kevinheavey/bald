"""Run the reference linker behind the compiler drivers people use.

Ordinary C, C++ and Rust programs run like the ones GNU ld links.
Freestanding ones are compared with LLD and Bald as well.
"""

import argparse
import ctypes
import os
from pathlib import Path
import random
import shlex
import shutil
import stat
import subprocess
import tempfile

from link_reference_tools import require, run


START = """
static long call(long n, long a, const void *b, long c) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "0"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
    return r;
}
extern int answer(int);
void _start(void) {
    /* GNU ld leaves the relocations of a static PIE to startup files. */
    int (*volatile pointer)(int) = answer;
    call(1, 1, "linked\\n", 7);
    call(60, pointer(41), 0, 0);
    __builtin_unreachable();
}
"""
ANSWER = "int answer(int x) { return x + 1; }"
KINDS = {
    "static": ["-static", "-fno-pie"],
    "static-pie": ["-static-pie", "-fPIE"],
    "pie": ["-pie", "-fPIE"],
    "no-pie": ["-no-pie", "-fno-pie"],
}


def shim(folder, linker):
    """A directory whose ld runs this linker, for the driver's -B option."""
    folder.mkdir()
    for name in ("ld", "ld.bfd", "ld.lld"):
        path = folder / name
        path.write_text(f'#!/bin/sh\nexec {linker} "$@"\n')
        path.chmod(0o755)
    return f"-B{folder}"


def finish(path, output=b"linked\n", status=42):
    p = subprocess.run([Path(path).absolute()], capture_output=True, timeout=10)
    require((p.returncode, p.stdout) == (status, output), (path, p))


def refuse(message, *command):
    p = subprocess.run(command, text=True, capture_output=True, timeout=60)
    require(p.returncode != 0 and message in p.stderr, (command, p.returncode, p.stderr))


def complete(use):
    """Whole programs, with startup files, libc and language runtimes. The
    drivers choose the options, and each result runs as it does with GNU ld."""
    Path("main.c").write_text('#include <stdio.h>\nint main(void) { puts("1"); return 3; }\n')
    Path("main.cc").write_text("""
#include <iostream>
int main(int n, char **) {
    try { if (n) throw n; } catch (int x) { std::cout << x; }
}
""")
    Path("main.rs").write_text('fn main() { println!("1"); }\n')
    Path("lib.c").write_text(ANSWER)
    commands = {}
    for cc in ("gcc", "clang"):
        for kind, flags in KINDS.items():
            commands[f"{cc} {kind}"] = [cc, *flags, "main.c"]
        commands[f"{cc} shared"] = [cc, "-shared", "-fPIC", "lib.c"]
        commands[f"{cc} options"] = [cc, "-pthread", "-rdynamic", "-Wl,-O1,--sort-common",
                                     "-Wl,-rpath,/opt/lib", "-Wl,--gc-sections", "main.c", "-lm"]
    commands["g++"] = ["g++", "main.cc"]
    commands["g++ static"] = ["g++", "-static", "main.cc"]
    commands["clang++ static"] = ["clang++", "-static", "main.cc"]
    commands["g++ lto"] = ["g++", "-flto", "main.cc"]
    commands["rustc"] = ["rustc", "main.rs"]
    commands["rustc release"] = ["rustc", "-O", "main.rs"]
    commands["rustc cdylib"] = ["rustc", "--crate-type=cdylib", "main.rs"]
    commands["rustc static"] = ["rustc", "-Ctarget-feature=+crt-static", "main.rs"]
    count = 0
    for name, command in commands.items():
        if shutil.which(command[0]) is None:
            print(f"skipped {name}: no {command[0]}")
            continue
        results = []
        for who in ("gnu", "reference"):
            out = f"complete-{who}"
            flags = ["-Clinker=gcc", f"-Clink-arg={use[who]}"] if command[0] == "rustc" else [use[who]]
            line = [command[0], *flags, *command[1:], "-o", out]
            p = subprocess.run(line, text=True, capture_output=True, timeout=300)
            if (name, who) == ("g++ lto", "reference"):
                require(p.returncode != 0 and "needs link-time compilation" in p.stderr, (line, p.stderr))
                break
            require(p.returncode == 0, (line, p.stderr))
            if "shared" in name or "cdylib" in name:
                ctypes.CDLL(str(Path(out).absolute()))
                results.append(None)
            else:
                p = subprocess.run([Path(out).absolute()], capture_output=True, timeout=30)
                results.append((p.returncode, p.stdout))
        else:
            require(results[0] == results[1], (name, results))
        count += 1
    print(f"linked and ran the programs of {count} driver commands")


def freestanding(drivers, use):
    Path("start.c").write_text(START)
    Path("answer.c").write_text(ANSWER)
    for cc in drivers:
        for kind, flags in KINDS.items():
            for who, b in use.items():
                # LLD names an interpreter here without any dynamic section,
                # and glibc's loader crashes on that.
                if (kind, who) == ("no-pie", "lld"):
                    continue
                out = f"{cc}-{kind}-{who}"
                run(cc, b, "-O1", "-nostdlib", *flags, "start.c", "answer.c", "-o", out)
                finish(out)
        for who, b in use.items():
            for soname in ([], ["-Wl,-soname,libanswer.so"]):
                run(cc, b, "-O1", "-nostdlib", "-shared", "-fPIC", *soname, "answer.c", "-o", "libanswer.so")
                rows = run("readelf", "-dW", "libanswer.so")
                require(("SONAME" in rows) == bool(soname), rows)
                shutil.copy("libanswer.so", f"answer-{cc}-{who}-{len(soname)}.so")
                lib = ctypes.CDLL(str(Path(f"answer-{cc}-{who}-{len(soname)}.so").absolute()))
                require(lib.answer(9) == 10, "wrong shared result")
                # The driver finds the new library through -L and -l.
                run(cc, b, "-nostdlib", "-pie", "-fPIE", "start.c", "-L.", "-lanswer", "-Wl,-rpath,$ORIGIN",
                    "-o", "client")
                needed = "libanswer.so"
                require(f"[{needed}]" in run("readelf", "-dW", "client"), who)
                finish("client")
    print("linked and ran freestanding programs of every output kind")


def inputs(ref):
    """Search order, groups, saved state, response files and replacement."""
    os.mkdir("search")
    run("gcc", "-c", "-fPIC", "answer.c", "-o", "answer.o")
    run("gcc", "-c", "-fPIE", "start.c", "-o", "start.o")
    run("ar", "rcs", "search/libanswer.a", "answer.o")
    pie = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", "$ORIGIN"]
    for linker in (["ld.bfd"], [ref]):
        run(*linker, "-shared", "-soname", "libanswer.so", "answer.o", "-o", "search/libanswer.so")
        for flags, dynamic in [
                ([], True), (["-Bstatic"], False), (["-static"], False), (["-Bstatic", "-Bdynamic"], True),
                (["-Bstatic", "--push-state", "-Bdynamic", "--pop-state"], False),
                (["--push-state", "-Bstatic", "--pop-state"], True)]:
            run(*linker, *pie, "start.o", "-Lsearch", *flags, "-lanswer", "-o", "search/program")
            require(("NEEDED" in run("readelf", "-dW", "search/program")) == dynamic, (linker, flags))
            finish("search/program")

    # Mutually dependent archives need a group in GNU ld's search order.
    for name, body in {"a": "extern int second(int); int answer(int x) { return second(x); }",
                       "b": "extern int third(int); int second(int x) { return third(x); }",
                       "c": "int third(int x) { return x + 1; }"}.items():
        run("gcc", "-c", "-fPIE", "-x", "c", "-", "-o", f"{name}.o", source=body)
    run("ar", "rcs", "libleft.a", "a.o", "c.o")
    run("ar", "rcs", "libright.a", "b.o")
    group = ["--start-group", "libleft.a", "libright.a", "--end-group"]
    for kind in (["-static"], ["-static-pie"], pie):
        gnu = ["-static", "-pie", "--no-dynamic-linker"] if kind == ["-static-pie"] else kind
        for linker, flags in ((["ld.bfd"], gnu), ([ref], kind)):
            run(*linker, *flags, "start.o", *group, "-o", "grouped")
            finish("grouped")
            run(*linker, *flags, "start.o", "--whole-archive", "libright.a", "libleft.a", "-o", "whole")
            finish("whole")
    for linker in ("ld.bfd", ref):
        refuse("", linker, *pie, "start.o", "libleft.a", "libright.a", "-o", "ungrouped")

    # The same file can be rewritten while the old program runs.
    before = os.stat("grouped").st_ino
    Path("args").write_text('-pie --dynamic-linker "/lib64/ld-linux-x86-64.so.2"\n'
                            "start.o 'answer.o' -o gr\\ouped\n")
    run(ref, "@args")
    require(os.stat("grouped").st_ino != before and stat.S_IMODE(os.stat("grouped").st_mode) == 0o755,
            "output was not replaced")
    finish("grouped")
    require(not list(Path(".").glob("*.part*")), "unfinished output")

    machine = ["-m", "elf_x86_64"]
    run(ref, *machine, "-static", "start.o", "answer.o", "-o", "machine")
    finish("machine")
    refuse("expected a file for AArch64", ref, "-m", "aarch64linux", "-static", "start.o", "answer.o", "-o", "bad")
    refuse("unknown option --surprise", ref, "--surprise", "start.o", "-o", "bad")
    refuse("unknown keyword -z surprise", ref, "-z", "surprise", "start.o", "-o", "bad")
    refuse("-z execstack is not supported for a static executable", ref, "-z", "execstack", "--relax-gp", "start.o", "-o", "bad")
    refuse("--relax-gp is not supported for a dynamic PIE", ref, *pie, "--relax-gp", "start.o", "-o", "bad")
    refuse("missing argument to -o", ref, "start.o", "-o")
    # Without a name for the loader, GNU ld has one of its own, and LLD writes none.
    for flavor, loader in (([], True), (["--flavor=ld.lld"], False)):
        run(ref, *flavor, "-pie", "start.o", "answer.o", "-o", "unnamed")
        text = run("readelf", "-lW", "unnamed")
        require(("/lib/ld64.so.1" in text) == loader == ("INTERP" in text), (flavor, text))
    refuse("shared library", ref, "start.o", "search/libanswer.so", "-o", "bad")
    run("gcc", "-flto", "-fno-fat-lto-objects", "-c", "answer.c", "-o", "slim.o")
    refuse("needs link-time compilation", ref, "-static", "start.o", "slim.o", "-o", "bad")
    run("gcc", "-flto", "-ffat-lto-objects", "-c", "answer.c", "-o", "fat.o")
    run(ref, "-static", "start.o", "fat.o", "-o", "fat")
    finish("fat")
    Path("versions").write_text("{ global: answer; missing; local: *; };\n")
    for linker in ("ld.lld", ref):
        flags = ["-shared", "-soname", "libversioned.so", "--version-script=versions", "answer.o"]
        run(linker, *flags, "--undefined-version", "-o", "libversioned.so")
        refuse("missing", linker, *flags, "--no-undefined-version", "-o", "bad")
    require(not Path("bad").exists(), "a refused link wrote output")
    print("checked searches, groups, response files and refusals")


def machines(ref, bald):
    """A search passes over libraries of other machines, which systems with several sets of libraries have."""
    code = {"start": "void answer(void); void _start(void) { answer(); }", "good": "void answer(void) {}"}
    for name, body in code.items():
        run("gcc", "-c", "-ffreestanding", "-x", "c", "-", "-o", f"{name}.o", source=body)
    # The search reads the header alone, so an i386 one makes an object for another machine.
    other = bytearray(Path("good.o").read_bytes())
    other[18] = 3
    Path("other.o").write_bytes(other)
    # Executables and files of an unknown type are not for this machine either.
    for name, kind in (("exec", 2), ("strange", 9)):
        other[16] = kind
        Path(f"{name}.o").write_bytes(other)
    if bald:
        os.symlink(bald, "ld.bfd")
    for folder in ("good", "wrong"):
        os.mkdir(folder)
    run("ar", "rcs", "good/libx.a", "good.o")
    shutil.copy("good.o", "good/member.o")
    shutil.copy("other.o", "wrong/member.o")

    def archive(*members, flags="rc"):
        Path("wrong/libx.a").unlink(missing_ok=True)
        run("ar", flags, "wrong/libx.a", *members)
        return Path("wrong/libx.a")

    def nested(*members):
        """A thin archive of the members of an ordinary one."""
        Path("wrong/nested.a").unlink(missing_ok=True)
        run("ar", "rc", "wrong/nested.a", *members)
        return archive("wrong/nested.a", flags="rcT")

    def gone():
        """A thin archive whose first member is no longer there."""
        shutil.copy("other.o", "wrong/gone.o")
        path = archive("wrong/gone.o", "good.o", flags="rcT")
        Path("wrong/gone.o").unlink()
        return path

    def text(body):
        Path("wrong/libx.so").write_text(body)
        return Path("wrong/libx.so")

    def raw(*parts):
        """An archive of these names and contents, as tools other than GNU ar write them."""
        out = b"!<arch>\n"
        for name, data in parts:
            out += f"{name:<16}{0:<12}{0:<6}{0:<6}{644:<8}{len(data):<10}`\n".encode() + data + b"\n" * (len(data) % 2)
        Path("wrong/libx.a").write_bytes(out)
        return Path("wrong/libx.a")

    good_object, other_object = (Path(name).read_bytes() for name in ("good.o", "other.o"))
    names, index = ("//", b"a_very_long_member_name.o/\n"), ("/", bytes(4))
    here = Path.cwd()
    good = f"INPUT({here}/good/libx.a)"
    cases = {
        "archive": lambda: archive("other.o"),
        "thin": lambda: archive("other.o", flags="rcT"),
        "archive fits": lambda: archive("good.o"),
        "thin fits": lambda: archive("good.o", flags="rcT"),
        "thin with an index": lambda: archive("other.o", flags="rcsT"),
        "thin with a long name": lambda: archive(shutil.copy("other.o", "wrong/a_very_long_member_name.o"), flags="rcT"),
        "thin first of two": lambda: archive("other.o", "good.o", flags="rcT"),
        "thin second of two": lambda: archive("good.o", "other.o", flags="rcT"),
        "thin of an archive": lambda: nested("other.o", "good.o"),
        "thin of an archive that fits": lambda: nested("good.o"),
        "thin with nothing there": gone,
        "empty": lambda: archive(),
        "shared": lambda: Path(shutil.copy("other.o", "wrong/libx.so")),
        "relative": lambda: text("INPUT(member.o)"),
        "executable": lambda: Path(shutil.copy("exec.o", "wrong/libx.so")),
        "strange": lambda: Path(shutil.copy("strange.o", "wrong/libx.so")),
        "archived executable": lambda: archive("exec.o"),
        "bsd name": lambda: raw(("#1/8", b"mem.o\0\0\0" + other_object)),
        "bsd index": lambda: raw(("__.SYMDEF", bytes(8)), ("m.o/", other_object)),
        "index": lambda: raw(index, ("m.o/", other_object)),
        "wide index": lambda: raw(("/SYM64/", bytes(8)), ("m.o/", other_object)),
        "names": lambda: raw(names, ("/0", other_object)),
        "index and names": lambda: raw(index, names, ("/0", other_object)),
        "two indices and names": lambda: raw(index, index, names, ("/0", other_object)),
        "odd index": lambda: raw(("/", bytes(5)), ("m.o/", other_object)),
        "first of two": lambda: raw(("m.o/", other_object), ("n.o/", good_object)),
    }
    for name, line in {"none": "", "fits": "OUTPUT_FORMAT(elf64-x86-64)", "quoted": 'OUTPUT_FORMAT("elf64-x86-64")',
                       "other": "OUTPUT_FORMAT(elf32-i386)", "unknown": "OUTPUT_FORMAT(binary)",
                       "three": "OUTPUT_FORMAT(elf64-x86-64,elf64-x86-64,elf64-x86-64)",
                       "three quoted": 'OUTPUT_FORMAT("elf64-x86-64", "elf32-i386", "elf32-i386")',
                       "three others": 'OUTPUT_FORMAT("elf32-i386", "elf64-x86-64", "elf64-x86-64")',
                       "two": "OUTPUT_FORMAT(elf64-x86-64) OUTPUT_FORMAT(elf32-i386)",
                       "two others": "OUTPUT_FORMAT(elf32-i386) OUTPUT_FORMAT(elf64-x86-64)",
                       "freebsd": "OUTPUT_FORMAT(elf64-x86-64-freebsd)", "capitals": "OUTPUT_FORMAT(ELF64-X86-64)",
                       "spaces": "OUTPUT_FORMAT\n(\telf32-i386 )", "comment": "/* OUTPUT_FORMAT(elf32-i386) */",
                       "line comment": "# OUTPUT_FORMAT(elf32-i386)\n",
                       "spaced list": "OUTPUT_FORMAT(elf64-x86-64 , elf32-i386 , elf32-i386)",
                       "spaced quoted list": 'OUTPUT_FORMAT("elf64-x86-64" , "elf32-i386" , "elf32-i386")',
                       "sections": "SECTIONS { OUTPUT_FORMAT(elf32-i386) }", "negated": "! OUTPUT_FORMAT(elf32-i386)",
                       "listed": "INPUT(OUTPUT_FORMAT(elf32-i386))", "after a number": "5OUTPUT_FORMAT(elf32-i386)",
                       "assigned": "a = 1; OUTPUT_FORMAT(elf32-i386);", "path": "OUTPUT_FORMAT(./elf64-x86-64)"}.items():
        cases[f"script {name}"] = lambda line=line: text(f"{line} {good}")
        cases[f"script {name} at the end"] = lambda line=line: text(f"{good} {line}")
    taken = {}
    for name, make in cases.items():
        path = make()
        for request in ("-lx", f"-l:{path.name}"):
            shutil.copy("good/libx.a", "good/libx.so")
            # Without this one, a search that passes over everything has to fail.
            for folders in (["-Lwrong", "-Lgood"], ["-Lwrong"]):
                options = ["start.o", *folders, request, "-o", "found"]
                # GNU ld also names the files that it passed over as dependencies, but does not trace them.
                done = subprocess.run(["ld.bfd", *options, "-t"], capture_output=True, text=True)
                files = done.stdout.splitlines() if done.returncode == 0 else []
                gnu = {Path(file).absolute() for file in files if "libx" in file or "member" in file}
                if bald:
                    done = subprocess.run(["./ld.bfd", *options, "-t"], capture_output=True, text=True)
                    files = done.stdout.splitlines() if done.returncode == 0 else []
                    ours = {Path(file).absolute() for file in files if "libx" in file or "member" in file}
                    require(gnu == ours, ("bald", name, request, folders, gnu, ours))
                Path("reads").unlink(missing_ok=True)
                done = subprocess.run([ref, *options, "--dependency-file=reads"], capture_output=True, text=True)
                if name == "thin second of two":
                    # The search accepts this archive. The reference then refuses its member for another machine.
                    require("unsupported ELF machine" in done.stderr, (request, folders, done.stderr))
                    continue
                files = Path("reads").read_text().replace("\\\n", " ").splitlines()[0].split() if done.returncode == 0 else []
                ours = {Path(file).absolute() for file in files if "libx" in file or "member" in file}
                require(gnu == ours, (name, request, folders, gnu, ours))
                taken[name, request, len(folders)] = path.absolute() in ours
        path.unlink()
        Path("good/libx.so").unlink()
    require(not taken["archive", "-lx", 2] and taken["archive fits", "-lx", 2] and taken["script fits", "-lx", 1], taken)
    print(f"checked {len(taken)} searches among libraries of several machines")


def neighbours(ref, bald):
    """The files that a library script names lie next to it, here, or in a directory of the search."""
    run("gcc", "-c", "-ffreestanding", "-x", "c", "-", "-o", "caller.o", source="void answer(void); void _start(void) { answer(); }")
    run("gcc", "-c", "-ffreestanding", "-x", "c", "-", "-o", "kept.o", source="void answer(void) {}")
    os.makedirs("site/sub/deep")
    os.mkdir("far")
    requests = [[script] for script in ("site/sub/liby.so", "site//sub///liby.so", "./site/./sub/liby.so",
                                        f"{Path.cwd()}/site/sub//liby.so", "liby.so")]
    requests += [["-Lsite/sub", "-ly"], ["-Lsite/sub/", "-l:liby.so"], ["-L.", "-ly"]]
    count = 0
    for name, nested in ((name, nested) for name in ("deep/callee.o", "../callee.o", "./callee.o", "callee.o") for nested in (0, 1)):
        for folder in ("site/sub/", ""):
            Path(f"{folder}liby.so").write_text(f"INPUT({'libz.so' if nested else name})\n")
            Path(f"{folder}libz.so").write_text(f"GROUP({name})\n")
        for place in ("site/sub/", "site/sub/deep/", "site/", "", "far/"):
            shutil.copy("kept.o", f"{place}callee.o")
            for words in requests:
                line = ["caller.o", *words, "-Lfar", "-o", "found"]

                def traced(linker):
                    done = subprocess.run([linker, *line, "-t"], capture_output=True, text=True)
                    return [file for file in done.stdout.splitlines() if "callee" in file] if done.returncode == 0 else []

                gnu = traced("ld.bfd")
                # Even the spelling is the same: users see it, and section patterns match it.
                if bald:
                    require(gnu == (found := traced("./ld.bfd")), ("bald", name, nested, place, words, gnu, found))
                Path("reads").unlink(missing_ok=True)
                done = subprocess.run([ref, *line, "--dependency-file=reads"], capture_output=True, text=True)
                files = Path("reads").read_text().replace("\\\n", " ").splitlines()[0].split() if done.returncode == 0 else []
                found = [file for file in files if "callee" in file]
                require(gnu == found, (name, nested, place, words, gnu, found, done.stderr))
                count += bool(gnu)
            Path(f"{place}callee.o").unlink()
    require(count > 60, count)
    print(f"found {count} files that library scripts name")


def roots(ref, bald):
    """Libraries below --sysroot, whose scripts name files there, and the odd names of -l."""
    for folder in ("root/lib", "root/usr/lib", "root/own", "other", "own"):
        os.makedirs(folder)
    here = Path.cwd()
    os.symlink("root", "link")
    os.symlink("root/lib", "way")
    os.symlink(here / "other", "root/out")
    for place in ("root/own", "own", "root/usr/lib"):
        shutil.copy("kept.o", f"{place}/callee.o")
    run("ar", "rcs", "root/usr/lib/libw.a", "kept.o")
    # A mark after -l adds the name of the root directory.
    run("ar", "rcs", "root/usr/lib/librootw.a", "kept.o")
    run("ar", "rcs", "root/own/lib.a", "kept.o")
    # The one in the root directory, and the same place outside.
    for place in ("root/lib", "other", "root"):
        Path(f"{place}/libv.so").write_text(f"INPUT({here}/own/callee.o)\n")
        Path(f"{place}/libu.so").write_text("INPUT(/own/callee.o)\n")
    os.makedirs(f"root{here}/own")
    shutil.copy("kept.o", f"root{here}/own/callee.o")
    os.makedirs("${SYSROOT}/own")
    run("ar", "rcs", "${SYSROOT}/own/libw.a", "kept.o")
    lines = [[f"--sysroot={root}", *words] for root in ("root", "root/", "./root", "link", f"{here}/root", "/", "//", "root/lib", "gone")
             for words in (["-L=/lib", "-lu"], ["-L=/lib", "-lv"], ["-Lroot/lib", "-lu"], ["-Lway", "-lu"], ["-Lway", "-lv"], ["way/libu.so"],
                           ["-L=/out", "-lu"], ["-Lroot/out", "-lu"], ["-Lroot/out", "-lv"], ["-Lother", "-lv"], ["-Lroot", "-lu"],
                           ["-Llink", "-lu"], ["link/lib/libv.so"], ["-lw"], ["-L$SYSROOT/usr/lib", "-lw"], ["-L${SYSROOT}/own", "-l:libw.a"], ["-L=/usr/lib", "-l:callee.o"], ["-l=w"], ["-l$SYSROOTw"], ["-l:=libw.a"], ["-l="])]
    lines += [["-Lroot/own", *words] for words in (["-l", ""], ["-l:/callee.o"], ["-l:../own/callee.o"], ["-L=root/usr/lib", "-l=w"], ["-Lroot/usr/lib", "-l$SYSROOTw"], [f"-l:{here}/own/callee.o"])]
    count = 0
    for words in lines:
        line = ["caller.o", *words, "-o", "found"]

        def traced(linker):
            done = subprocess.run([linker, *line, "-t"], capture_output=True, text=True)
            files = done.stdout.splitlines() if done.returncode == 0 else []
            return [file for file in files if "callee" in file or file.endswith(".a")]

        gnu = traced("ld.bfd")
        if bald:
            require(gnu == (found := traced("./ld.bfd")), ("bald", words, gnu, found))
        Path("reads").unlink(missing_ok=True)
        done = subprocess.run([ref, *line, "--dependency-file=reads"], capture_output=True, text=True)
        files = Path("reads").read_text().replace("\\\n", " ").replace("$$", "$").splitlines()[0].split() if done.returncode == 0 else []
        found = [file for file in files if "callee" in file or file.endswith(".a")]
        require(gnu == found, (words, gnu, found, done.stderr))
        count += bool(gnu)
    require(count > 60, count)
    print(f"compared {len(lines)} searches below another root directory")


def spellings(ref, bald):
    """The words of library scripts. The reference may refuse a script, but what it accepts means the same to GNU ld."""
    os.makedirs("top/own")
    for name in ("Foo.o", "c++.o", "two words.o", "-lq", "~x$y.o", "a:b.o", "q.o", "top/own/r.o", "topn.o", "libk.a"):
        run("gcc", "-c", "-ffreestanding", "-x", "c", "-", "-o", Path(name).absolute(), source="")
    Path("libq.so").write_text("INPUT(q.o)\n")
    Path("libtopq.so").write_text("INPUT(c++.o)\n")
    here = Path.cwd()
    # Only SEARCH_DIR leads to the files here. libfar.so adds another directory for the names behind it.
    os.makedirs("deep/er")
    for name in ("deep/near.o", "deep/er/far.o"):
        run("gcc", "-c", "-ffreestanding", "-x", "c", "-", "-o", Path(name).absolute(), source="")
    Path("deep/libnear.so").write_text("INPUT(near.o)\n")
    Path("deep/libfar.so").write_text("SEARCH_DIR(deep/er) INPUT(far.o)\n")
    Path("deep/er/liblast.so").write_text("INPUT(-lnear far.o)\n")
    Path("part.ld").write_text("/* part */ INPUT(q.o) SEARCH_DIR(deep)\n")
    Path("deep/more.ld").write_text("INCLUDE part.ld GROUP(near.o -lnear)\n")
    # These have to be accepted, also by Bald's small reader.
    certain = ["INPUT(Foo.o , c++.o)", 'INPUT("two words.o" "-lq" -lq)', "GROUP(-l:libk.a);INPUT(-l=q);", "INPUT(~x$y.o a:b.o)",
               "# Copyright \u00e9\nGROUP(AS_NEEDED(q.o , Foo.o))", "OUTPUT_FORMAT(elf64-x86-64) INPUT(q.o) OUTPUT_FORMAT(elf64-x86-64)",
               'OUTPUT_FORMAT("elf64-x86-64", "elf64-x86-64", elf64-x86-64)/**/INPUT(q.o)', f'INPUT("{here}/q.o")', "INPUT(=/own/r.o)",
               "INPUT($SYSROOT/own/r.o)", "/* a * b **/INPUT(/* # */q.o)#x",
               "INPUT(near.o)SEARCH_DIR(deep)", 'SEARCH_DIR("deep") GROUP(-lnear)', "INCLUDE part.ld INPUT(near.o)",
               'SEARCH_DIR(deep);INCLUDE "more.ld";', 'ASSERT(1, "never") INPUT(q.o)', "OUTPUT_ARCH(i386:x86-64)TARGET(elf64-x86-64)INPUT(q.o)",
               "SEARCH_DIR(deep) INPUT(-lfar far.o -llast)"]
    words = ["q.o", "Foo.o", "-lq", '"-lq"', '"two words.o"', "c++.o", "-l=q", "-l:libk.a", "=/own/r.o", "$SYSROOT/own/r.o", '"$SYSROOT/own/r.o"',
             "~x$y.o", "a:b.o", "/*x*/", f"{here}/q.o", "AS_NEEDED(q.o)", 'AS_NEEDED ( "-lq" , c++.o )', "near.o", "-lnear", "-lfar", "far.o"]
    odd = ["INPUT", "GROUP", "INPUT(", "AS_NEEDED(", "AS_NEEDED", "(", ")", ",", ";", "=n.o", "#x\n", '""', "1", "-x", "OUTPUT_FORMAT(elf32-i386)",
           "@", "\\", "\u00e9", "\v"]
    # Fixed choices, so that a failure comes back.
    choose = random.Random(90)

    def command():
        if choose.random() < 0.35:
            return choose.choice(["OUTPUT_FORMAT(elf64-x86-64)", "OUTPUT_FORMAT(elf32-i386)", "#x\n", "/*x*/", "SEARCH_DIR(deep)", "SEARCH_DIR(deep)",
                                  'SEARCH_DIR ( "deep/er" ) ', 'SEARCH_DIR("=/own")', "INCLUDE part.ld ", "INCLUDE more.ld;", 'INCLUDE "deep/more.ld"',
                                  'ASSERT(1, "no")', 'ASSERT(0, "yes")', "OUTPUT_ARCH(i386:x86-64)", "OUTPUT_ARCH(i386)", "TARGET(elf64-x86-64)",
                                  "SEARCH_DIR(=/own)", "INCLUDE near.ld "])
        names = "".join(choose.choice(odd if choose.random() < 0.08 else words) + choose.choice([" ", " ", " ", "\n", " , ", ",", ""])
                        for _ in range(choose.randrange(1, 5)))
        return choose.choice(["INPUT(", "GROUP(", "INPUT ( "]) + names + ")" + choose.choice(["", " ", ";", "\n"])

    scripts = certain + ["".join(command() for _ in range(choose.randrange(1, 4))) for _ in range(2000)]
    count = 0
    for script in scripts:
        Path("libodd.so").write_text(script)
        # A marked path has to be absolute. The mark in -l=q only finds a file below a relative directory.
        line = ["caller.o", "kept.o", f"--sysroot={'top' if '-l=' in script else here / 'top'}", "-L.", "-lodd", "-o", "found"]
        # The directories of the script count for the next inputs, but not with -nostdlib.
        if script not in certain:
            line += choose.choice([[], [], ["-lnear"], ["-nostdlib"], ["-nostdlib", "-lnear"], ["-llast"]])
        Path("reads").unlink(missing_ok=True)
        done = subprocess.run([ref, *line, "--dependency-file=reads"], capture_output=True, text=True)
        if done.returncode != 0:
            require(script not in certain, (script, done.stderr))
            continue
        files = shlex.split(Path("reads").read_text().replace("\\\n", " ").replace("$$", "$").splitlines()[0])[1:]
        ours = [file for file in files if not file.endswith((".so", ".ld"))]

        def traced(linker):
            done = subprocess.run([linker, *line, "-t"], capture_output=True, text=True)
            require(done.returncode == 0, (linker, script, done.stderr))
            return [file for file in done.stdout.splitlines() if not file.endswith((".so", ".ld"))]

        gnu = traced("ld.bfd")
        require(list(dict.fromkeys(ours)) == list(dict.fromkeys(gnu)), (line, script, ours, gnu))
        if bald:
            require(gnu == (found := traced("./ld.bfd")), ("bald", line, script, gnu, found))
        count += 1
    require(count > 100, count)
    print(f"compared the words of {count} library scripts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.absolute()
    bald = args.bald and args.bald.absolute()
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        use = {"reference": shim(Path("reference").absolute(), ref),
               "gnu": shim(Path("gnu").absolute(), shutil.which("ld.bfd")),
               "lld": shim(Path("lld").absolute(), shutil.which("ld.lld"))}
        if bald:
            use["bald"] = shim(Path("bald").absolute(), f"{bald} --no-incremental")
        complete(use)
        freestanding([cc for cc in ("gcc", "clang") if shutil.which(cc)], use)
        inputs(ref)
        machines(ref, bald)
        neighbours(ref, bald)
        roots(ref, bald)
        spellings(ref, bald)
        os.chdir("/")


if __name__ == "__main__":
    main()
