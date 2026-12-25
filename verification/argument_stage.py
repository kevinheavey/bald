"""Compare the options that Bald's parser reads from a command with those of the Lean linker, for `Stages.Settings.Claim`.

`show_options`, an example of the crate bald-args, prints what the parser returns. Each command has one option, or several random
ones. The Lean linker refuses some of them, which are left out.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import tempfile

from link_reference_tools import driver_arguments, require, run

NAMES = ["run", "other", "local1", "data", "_ZN1a1bEv", "x", "_start"]
KINDS = [["-static"], ["-static", "-pie", "--no-dynamic-linker"], ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"],
         ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"], ["-shared"],
         # Some rules of -shared stay.
         ["-shared", "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"], ["-shared", "-no-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]]
FILES = {
    "versions": "V1 { global: run; ot*; local: *; }; V2 { global: data; } V1;\n",
    "plain": "{ global: run; x; local: local*; };\n",
    "all": "{ global: *; };\n",
    "list": "{ run; da*; };\n",
    "other": "{ x; extern \"C++\" { a::b*; }; };\n",
}
Z = ["now", "lazy", "relro", "norelro", "defs", "undefs", "origin", "nodelete", "nodlopen", "nodump", "interpose", "initfirst", "global", "loadfltr",
     "nodefaultlib", "combreloc", "nocombreloc", "copyreloc", "nocopyreloc", "execstack", "noexecstack", "stack-size=65536", "max-page-size=65536",
     "max-page-size=0x200000", "common-page-size=4096", "ibt", "shstk", "ibtplt", "pack-relative-relocs", "nopack-relative-relocs", "muldefs",
     "separate-code", "noseparate-code", "text", "notext", "dynamic-undefined-weak", "nodynamic-undefined-weak", "unique-symbol", "start-stop-gc", "unique", "nounique"]
OPTIONS = [["-z", word] for word in Z] + [[word] for word in """
    -E --export-dynamic --no-export-dynamic -Bsymbolic -Bsymbolic-functions -Bno-symbolic --Bsymbolic-non-weak-functions --eh-frame-hdr --no-eh-frame-hdr
    --gc-sections --no-gc-sections --gc-keep-exported --hash-style=gnu --hash-style=sysv --hash-style=both --build-id --build-id=md5 --build-id=sha1
    --build-id=0x1234 --build-id=none --enable-new-dtags --disable-new-dtags --as-needed --no-as-needed --no-undefined --allow-shlib-undefined
    --no-allow-shlib-undefined --unresolved-symbols=ignore-all --unresolved-symbols=report-all --unresolved-symbols=ignore-in-object-files
    --unresolved-symbols=ignore-in-shared-libs --fatal-warnings -w --warn-unresolved-symbols --error-unresolved-symbols --allow-multiple-definition --no-gnu-unique
    --gnu-unique --undefined-version --no-undefined-version --dynamic-list-data --version-script=versions --version-script=plain
    --version-script=all --dynamic-list=list --dynamic-list=other --export-dynamic-symbol=run --export-dynamic-symbol=da* --export-dynamic-symbol-list=list
    --defsym=x=16 --defsym=x=run --defsym=other=0x1000 --ignore-unresolved-symbol=x --require-defined=run -s -S -x -X -O1 --sort-common --no-relax --relax
    --image-base=0x600000 -init=run -fini=other -soname=own.so -rpath=/a -rpath=/b:/a -rpath-link=/c -h=own.so --audit=/audit.so --depaudit=/dep.so
    -f/aux.so -F/filter.so --no-ld-generated-unwind-info --no-keep-memory --warn-common --discard-none --no-demangle --nostdlib""".split()] + [
    ["-u", "run"], ["-u", "x"], ["--undefined=other"], ["-e", "run"], ["--entry=run"], ["-e", "0x1000"], ["-soname", "a.so"], ["-soname", "é.so"], ["-rpath", "/é:/x"], ["-u", "é"], ["--audit", "/é"], ["-h", "b.so"], ["-rpath", "/x:/y"],
    ["-rpath", "$ORIGIN"], ["--wrap", "run"], ["-Map", "map"], ["--exclude-libs", "ALL"], ["--exclude-libs", "liba.a"], ["--exclude-libs", "liba.a:libb.a"], ["--wrap", "x"], ["-I", "/loader"], ["--dynamic-linker=/other"], ["-Ttext=0x700000"],
    ["-m", "elf_x86_64"], ["-Bstatic"], ["-Bdynamic"], ["-P", "/dep.so"], ["-init", "other"], ["-fini", "run"], ["--dynamic-list", "list"], ["-R", "/r"], ["--just-symbols=/r:/a"],
    ["-F", "/filter.so"], ["-b", "elf64-x86-64"], ["-v"], ["--stats"], ["--sort-section=name"], ["--sort-section", "alignment"], ["--incremental"], ["--no-incremental"]]


def prepare(folder):
    for name, text in FILES.items():
        (folder/name).write_text(text)
    source = "".join(f".globl {n}\n.type {n},@function\n{n}: ret\n" for n in ("_start", "run", "other", "local1", "_ZN1a1bEv"))
    run("as", "-o", folder/"a.o", source=source+'.data\n.globl data\ndata: .quad 1\n.section .note.GNU-stack,"",@progbits\n')
    # The same without a note for the stack, and with one that asks for code there.
    run("as", "-o", folder/"b.o", source='.section .note.GNU-stack,"x",@progbits\n')


def commands(rng, count):
    for kind in KINDS:
        yield [*kind, "a.o"]
        yield [*kind, "a.o", "b.o"]
        for option in OPTIONS:
            yield [*kind, *option, "a.o"]
    for _ in range(count):
        words = [w for option in rng.choices(OPTIONS, k=rng.randint(2, 7)) for w in option]
        yield [*rng.choice(KINDS), *words, "a.o", *(["b.o"] if rng.random() < 0.1 else [])]
    for driver in (["gcc", "-pie"], ["gcc", "-no-pie"], ["gcc", "-static"], ["gcc", "-static-pie"], ["gcc", "-shared"], ["clang", "-pie"], ["clang", "-shared"],
                   ["g++", "-pie", "-Wl,--gc-sections"], ["gcc", "-pie", "-rdynamic"], ["gcc", "-pie", "-Wl,-z,relro,-z,now,-rpath,/a"]):
        args = driver_arguments(*driver, "a.o", "-o", "out")
        at = args.index("-o")
        args = args[:at]+args[at+2:]
        yield args


def judge(job):
    n, folder, shows, checker, command = job
    told = subprocess.run([shows, ",".join(NAMES), *command], cwd=folder, text=True, capture_output=True)
    if told.returncode:
        return command, f"crashed: {told.stderr}"
    report = folder/f"report{n}"
    # -v prints a line first.
    report.write_text("".join(x for x in told.stdout.splitlines(True) if not x.startswith("GNU ld (")))
    p = subprocess.run([checker, report, ",".join(NAMES), *command], cwd=folder, text=True, capture_output=True)
    report.unlink()
    if p.returncode == 2 and "unknown word" not in p.stderr and "bad line" not in p.stderr:
        return command, "refused by the Lean linker: "+p.stderr.strip()
    return command, "refused by Bald: "+told.stdout.strip() if told.stdout.startswith("refused") else p.stdout.strip() or f"crashed: {p.stderr}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shows", type=lambda p: Path(p).resolve(), help="Bald's example show_options")
    parser.add_argument("checker", type=lambda p: Path(p).resolve(), help="the compiled ArgumentStageMain")
    parser.add_argument("--random", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    totals, bad = Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        folder = Path(root)
        prepare(folder)
        os.chdir(folder)
        jobs = [(n, folder, args.shows, args.checker, c) for n, c in enumerate(commands(random.Random(args.seed), args.random))]
        for command, result in pool.map(judge, jobs):
            word = result.split(":")[0]
            totals[word] += 1
            totals["definitions not shown"] += "does not show" in result
            wrong = word in ("differs", "crashed")
            bad += wrong
            if wrong or args.verbose and word != "agrees":
                print(result, "|", *command)
    print(dict(totals))
    require(totals["agrees"] and not bad, f"{bad} commands differ")


if __name__ == "__main__":
    main()
