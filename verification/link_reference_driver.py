"""Run the reference linker behind the compiler drivers people use.

Every option in their real link commands has to be accepted. Commands
without startup files or libc also link, and the results run like the
ones from GNU ld, LLD and Bald.
"""

import argparse
import ctypes
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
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


def recorder(folder):
    """Save each command before running GNU ld, so that the driver finishes."""
    folder.mkdir()
    path = folder / "ld"
    path.write_text(f"#!{sys.executable}\n"
                    "import os, sys\n"
                    "with open(os.environ['LINK_COMMANDS'], 'a') as f:\n"
                    "    f.write('\\0'.join(sys.argv[1:]) + '\\n')\n"
                    "os.execvp('ld.bfd', ['ld.bfd', *sys.argv[1:]])\n")
    path.chmod(0o755)
    return f"-B{folder}"


def finish(path, output=b"linked\n", status=42):
    p = subprocess.run([Path(path).absolute()], capture_output=True, timeout=10)
    require((p.returncode, p.stdout) == (status, output), (path, p))


def refuse(message, *command):
    p = subprocess.run(command, text=True, capture_output=True, timeout=60)
    require(p.returncode != 0 and message in p.stderr, (command, p.returncode, p.stderr))


def captured(record):
    """Accept the full commands, including startup files, libc and rlibs.

    Linking those inputs belongs to other parts of the roadmap. Here only
    the option parser must not object.
    """
    Path("main.c").write_text("int main(void) { return 0; }\n")
    Path("main.cc").write_text("#include <iostream>\nint main() { std::cout << 1; }\n")
    Path("main.rs").write_text('fn main() { println!("1"); }\n')
    Path("lib.c").write_text(ANSWER)
    commands = {}
    for cc in ("gcc", "clang"):
        for kind, flags in KINDS.items():
            commands[f"{cc} {kind}"] = [cc, record, *flags, "main.c"]
        commands[f"{cc} shared"] = [cc, record, "-shared", "-fPIC", "lib.c"]
        commands[f"{cc} options"] = [cc, record, "-pthread", "-rdynamic", "-Wl,-O1,--sort-common",
                                     "-Wl,-rpath,/opt/lib", "-Wl,--gc-sections", "main.c", "-lm"]
    commands["g++"] = ["g++", record, "main.cc"]
    commands["g++ static"] = ["g++", record, "-static", "main.cc"]
    commands["g++ lto"] = ["g++", record, "-flto", "main.cc"]
    commands["rustc"] = ["rustc", "-Clinker=gcc", f"-Clink-arg={record}", "main.rs"]
    commands["rustc release"] = ["rustc", "-O", "-Clinker=gcc", f"-Clink-arg={record}", "main.rs"]
    commands["rustc cdylib"] = ["rustc", "--crate-type=cdylib", "-Clinker=gcc", f"-Clink-arg={record}", "main.rs"]
    commands["rustc static"] = ["rustc", "-Ctarget-feature=+crt-static", "-Clinker=gcc",
                                f"-Clink-arg={record}", "main.rs"]
    log = Path("commands").absolute()
    result = {}
    for name, command in commands.items():
        if shutil.which(command[0]) is None:
            print(f"skipped {name}: no {command[0]}")
            continue
        log.unlink(missing_ok=True)
        p = subprocess.run([*command, "-o", "driver-output"], text=True, capture_output=True,
                           env={**os.environ, "LINK_COMMANDS": str(log)}, timeout=120)
        require(log.exists(), (command, p.stderr))
        # LTO runs a partial link first. The last command makes the output.
        result[name] = log.read_text().splitlines()[-1].split("\0")
    return result


def accepted(ref, commands):
    for name, args in commands.items():
        p = subprocess.run([ref, *args], text=True, capture_output=True, timeout=300)
        require("usage:" not in p.stderr, (name, args, p.stderr))
    print(f"accepted the options of {len(commands)} driver commands")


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
    refuse("disagrees", ref, "-m", "aarch64linux", "-static", "start.o", "answer.o", "-o", "bad")
    refuse("unknown option --surprise", ref, "--surprise", "start.o", "-o", "bad")
    refuse("unknown keyword -z surprise", ref, "-z", "surprise", "start.o", "-o", "bad")
    refuse("-z execstack is not supported for a static executable", ref, "-z", "execstack", "start.o", "-o", "bad")
    refuse("--script is not supported for a dynamic PIE", ref, *pie, "-T", "x.ld", "start.o", "-o", "bad")
    refuse("missing argument to -o", ref, "start.o", "-o")
    refuse("needs --dynamic-linker", ref, "-pie", "start.o", "answer.o", "-o", "bad")
    refuse("is a shared library", ref, "start.o", "search/libanswer.so", "-o", "bad")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.absolute()
    bald = args.bald and args.bald.absolute()
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        record = recorder(Path("record").absolute())
        accepted(ref, captured(record))
        use = {"reference": shim(Path("reference").absolute(), ref),
               "gnu": shim(Path("gnu").absolute(), shutil.which("ld.bfd")),
               "lld": shim(Path("lld").absolute(), shutil.which("ld.lld"))}
        if bald:
            use["bald"] = shim(Path("bald").absolute(), f"{bald} --no-incremental")
        freestanding([cc for cc in ("gcc", "clang") if shutil.which(cc)], use)
        inputs(ref)
        os.chdir("/")


if __name__ == "__main__":
    main()
