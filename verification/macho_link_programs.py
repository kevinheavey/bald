#!/usr/bin/env python3
"""Build Apple programs through `clang`, `rustc` and `swiftc`, then compare what they do.

Each program is built with the drivers' own link commands, once per linker,
for arm64 and x86-64. Every linker must give the expected output.

On Linux the links use the small SDK in macho_link_programs/sdk, and
scripts/macho_dyld_emulator.py runs the result. It has few library
functions, so some programs are only linked and others are left out. On a
Mac every program links against the real SDK and runs natively, and Apple's
linker joins in. See clanker-docs/macho-programs.md.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SOURCES = Path(__file__).with_suffix("")
MAC = platform.system() == "Darwin"
ARCHES = {"arm64": "aarch64-apple-darwin", "x86_64": "x86_64-apple-darwin"}

# How much of a program Linux can check.
RUN, LINK, NOTHING = "run", "link", "nothing"


@dataclass
class Program:
    """`steps` are command lines. `cc`, `cxx`, `ar`, `rustc` and `swiftc` stand for the
    real tool with the options that choose the target and the linker, and
    `{rust}` for the directory of Rust's libraries. A step starting with `!`
    must fail in the linker."""
    name: str
    source: str
    steps: list
    output: str = ""
    status: int = 0
    linux: str = RUN
    # Images that `out` loads, for the emulator.
    libraries: list = field(default_factory=list)
    # The names that an image must export.
    exports: dict = field(default_factory=dict)
    # The oldest macOS it may run on. Linkers choose formats by this.
    minimum: str = "13.0"
    arches: list = field(default_factory=lambda: list(ARCHES))
    # The linkers that cannot link it.
    without: tuple = ()


BASIC = "twice 6 3\nsquare 16 5\nnegate -5 7\n3 9 1\n0 11 5\n[shared]6[shared]6[tail-shared]11[]0\n"
SHAPES = """start first
start second
shape 9
~Shape
cube 24
~Shape
102 104 106 3 51
guard 0
guard 1
guard 2
error 9
guard 7
int 7
end second
end first
"""
ANIMALS = "... 4 8\ntweet 4 4\n1 Animal doubled\n"
RUST = """{"a": 3, "b": 1, "c": 1}
14 2 6
rex woof 1.414
drop rex
hook true
drop d0
drop d1
drop d2
Some("bottom") true
"""
SWIFT = """Square 9.0
no shape
Circle 3.0
no shape
["side=2.0"]
circle of 4.0 4.0
free 2.0
free 4.0
14
["cc", "bb", "aa"] c
checked 3
3
checked 30
caught tooLarge(30), true
fill names
2 6
{"name":"x","sizes":[1,2]} [1, 2]
385 55
rings 0 5
true 42 HEY!
"""
GREETED = "HELLO world 1\nhello you 1\nHELLO again 2 true\n2\n[2, 3, 4] 81\n"
FRAMES = """~bottom
~shared
~bottom
~shared
~middle
~bottom
~shared
~middle
~bottom
~shared
~middle
3 700 8
~bottom
~shared
"""
LIBRARY = """0:3,1:3,2:3,3.1415927ff
411
~deep
~deep
custom7
range
any
once
main-threadmain3
a#b#=xyz
ab   |
~global
"""


def programs():
    """Yield the corpus."""
    basic = "cc -O1 main.c table.c -o out"
    # The formats of fixups, and options that builds commonly pass.
    for name, options, minimum in [
        ("", "", "13.0"),
        ("-old", "", "11.0"),
        ("-opcodes", "-Wl,-no_fixup_chains", "13.0"),
        ("-dead-strip", "-Wl,-dead_strip", "13.0"),
        ("-debug", "-g -O0", "13.0"),
        ("-stripped", "-Wl,-x,-S", "13.0"),
        ("-sections", "-ffunction-sections -fdata-sections -Wl,-dead_strip -Wl,-headerpad_max_install_names", "13.0"),
    ]:
        yield Program(f"c-basic{name}", "c_basic", [f"{basic} {options}"], BASIC, 3, minimum=minimum)
    yield Program("c-common", "c_common", ["cc -fcommon one.c two.c -o out"], "42 1 5 0\n")
    yield Program("c-common-hidden", "c_common_hidden", ["cc -fcommon one.c two.c -o out"], "0 1 0 1\n", linux=NOTHING)

    for name, options in [("", ""), ("-dead-strip", "-Wl,-dead_strip")]:
        yield Program(f"c-instructions{name}", "c_instructions", [f"cc -O1 {options} main.c -o out"],
                      "2 203 4050607 1 1234 1234567b 0\n102030407002b0e\n103 6 16\n1 1\n")

    # A range ends where the next constant starts, which linkers can put elsewhere.
    ranges = "one. 4\nnext. 5\nthree. 6\n. 1\nlast. 5\nin code. 8\nbetween. 8\nthe end. 8\n1 1 3 2\n5 3 between 2\nnamed\n"
    for name, options in [("", "-O1"), ("-debug", "-g -O0"), ("-dead-strip", "-O2 -Wl,-dead_strip")]:
        yield Program(f"c-ranges{name}", "c_ranges", [f"cc {options} first.c main.c -o out"], ranges)
        yield Program(f"c-labels{name}", "c_labels", [f"cc {options} first.c main.c -o out"], "abcdefg 8 8\npadding\n")
        # LLD and Apple's linker count from where the label went.
        yield Program(f"c-labels-inside{name}", "c_labels", [f"cc {options} -DINSIDE first.c main.c -o out"],
                      "abcdefg 8 8\nYZ YZ 0\npadding\n", without=("lld", "apple"))

    objects = "cc -c first.c second.c register.c count.c broken.c"
    yield Program("c-archive", "c_archive", [objects, "ar libparts.a first.o second.o register.o count.o broken.o",
                                             "cc main.c -L. -lparts -o out"], "11 0\n")
    yield Program("c-force-load", "c_archive", [objects, "ar libparts.a first.o second.o register.o count.o",
                                                "cc main.c -Wl,-force_load,libparts.a -o out"], "11 1\n")

    library = "cc -dynamiclib -install_name @rpath/{0}.dylib -current_version 2.1 -compatibility_version 1.0 -o {0}.dylib"
    for name, minimum, options in [("", "13.0", ""), ("-old", "11.0", ""), ("-lazy", "11.0", "-Wl,-no_fixup_chains")]:
        yield Program(f"c-dylib{name}", "c_dylib", [
            library.format("libinner") + f" inner.c {options}",
            library.format("libouter") + f" outer.c -L. -Wl,-reexport-linner {options}",
            # Everything comes through the library that passes it on.
            f"cc main.c -L. -louter -Wl,-rpath,@executable_path {options} -o out",
        ], "8 18\n101 3 1\n", libraries=["libouter.dylib", "libinner.dylib"], minimum=minimum)
    # Single names of another library, and other names for symbols.
    passed = "3 15 6\n1 16 16\n"
    for name, options, without in [
        ("", " ".join(f"-Wl,-exported_symbol,_{n}" for n in ["twice", "add", "values", "choice", "counter", "bump"]), ()),
        ("-listed", "-Wl,-reexported_symbols_list,names", ("lld",)),
        ("-listed-old", "-Wl,-reexported_symbols_list,names", ("lld",)),
        # Apple's linker leaves out names that only a pattern matches.
        ("-patterns", "-Wl,-reexported_symbols_list,patterns", ("lld", "apple")),
    ]:
        yield Program(f"c-reexport{name}", "c_reexport", [
            library.format("libinner") + " inner.c", library.format("libouter") + f" outer.c -L. -linner {options}",
            "cc main.c -L. -louter -Wl,-rpath,@executable_path -o out",
        ], passed, libraries=["libouter.dylib", "libinner.dylib"], without=without,
            minimum="11.0" if name == "-listed-old" else "13.0")
    yield Program("c-alias", "c_alias", [
        library.format("libalias") + " library.c -Wl,-alias,_real,_other -Wl,-alias,_numbers,_figures -Wl,-alias,_count,_tally",
        "cc main.c libalias.dylib -Wl,-alias,_start,_main -Wl,-alias,_same,_also -Wl,-rpath,@executable_path -o out",
    ], "6 11 2\n1 1 5\n", 3, libraries=["libalias.dylib"])
    yield Program("c-alias-library", "c_alias_library", [
        library.format("libinner") + " inner.c",
        library.format("libouter") + " outer.c -L. -linner -Wl,-alias_list,aliases",
        "cc main.c -L. -louter -Wl,-rpath,@executable_path -o out",
    ], "3 7 1\n6 1 46\n", libraries=["libouter.dylib", "libinner.dylib"], without=("lld",))
    yield Program("c-resolver", "c_resolver", [
        library.format("libresolver") + " choose.c library.c",
        "cc main.c libresolver.dylib -Wl,-rpath,@executable_path -o out",
    ], "210 1\n11 3\n", libraries=["libresolver.dylib"], without=("lld", "bald", "bald-as-ld"))
    yield Program("c-weak", "c_weak", [
        library.format("libweak") + " library.c", "cc main.c other.c libweak.dylib -Wl,-rpath,@executable_path -o out",
        library.format("libweak") + " -DREMOVED library.c",
    ], "3 2 1\n1 1 7\n", libraries=["libweak.dylib"])
    yield Program("c-init", "c_init", ["cc main.c second.c -o out"],
                  "main constructor\nsecond constructor 1\nsecond constructor 2\nready 2\natexit\nmain destructor\n", 4)
    tls = "16 16\n120 1234567890123 8 0\n"
    yield Program("c-tls", "c_tls", ["cc main.c variables.c -o out"], tls)
    yield Program("c-tls-dylib", "c_tls", [library.format("libtls") + " variables.c",
                                           "cc main.c libtls.dylib -Wl,-rpath,@executable_path -o out"],
                  tls, libraries=["libtls.dylib"])
    for name, options, minimum in [("", "", "13.0"), ("-dead-strip", "-O2 -Wl,-dead_strip", "13.0"), ("-old", "", "11.0")]:
        yield Program(f"c-tls-weak{name}", "c_tls_weak", [
            library.format("libtls") + f" library.c {options}", "cc -c kept.c", "ar libkept.a kept.o",
            f"cc main.c other.c libtls.dylib -L. -lkept -Wl,-rpath,@executable_path {options} -o out"],
            "6 1 6\n22 1 200\n2 7 9 0\n41 0\n", libraries=["libtls.dylib"], minimum=minimum)
    for name, option, names in [
        ("listed", "-exported_symbols_list,listed", ["_shown", "_shown_too", "_total"]),
        ("unlisted", "-unexported_symbols_list,unlisted", ["_shown", "_total"]),
        ("all", "-dead_strip", ["_shown", "_shown_too", "_total", "_unlisted"]),
    ]:
        yield Program(f"c-exports-{name}", "c_exports", [
            library.format("libexports") + f" library.c -Wl,{option}",
            "cc main.c libexports.dylib -Wl,-rpath,@executable_path -o out",
        ], "1 10\n", libraries=["libexports.dylib"], exports={"libexports.dylib": names})
    yield Program("c-bundle", "c_bundle", ["cc host.c -o out", "cc -bundle plugin.c -bundle_loader out -o plugin.bundle"],
                  "61 1 1\n", linux=NOTHING)
    yield Program("c-library", "c_libc", ["cc -O2 main.c -o out"], "1 3 5 9\n10 1\nback\n8.8415 out\n-1 1\nhome\n", 6,
                  linux=NOTHING)
    # 168 MB of code. A call on arm64 reaches 128 MB.
    pads = [f"pad{i}.o" for i in range(6)]
    yield Program("c-far", "c_far", [*(f"cc -c pad.c -o {pad}" for pad in pads),
                                     f"cc main.c {' '.join(pads[:3])} middle.c {' '.join(pads[3:])} far.c -o out"],
                  "far 5 3\nmain 111\nmiddle 2 6\nmiddle 145\nagain 1 5\n", 105, arches=["arm64"])
    yield Program("c-errors", "c_errors", ["!cc undefined.c -o undefined", "!cc twice.c again.c -o twice"])

    for name, options, minimum in [("", "", "13.0"), ("-optimized", "-O2 -Wl,-dead_strip", "13.0"), ("-old", "", "11.0")]:
        yield Program(f"cxx-basic{name}", "cxx_basic", [f"cxx {options} main.cc shapes.cc -o out"], SHAPES, 5,
                      minimum=minimum)
        yield Program(f"cxx-dylib{name}", "cxx_dylib", [
            f"cxx {options} -dynamiclib -install_name @rpath/libproblem.dylib library.cc -o libproblem.dylib",
            f"cxx {options} main.cc libproblem.dylib -Wl,-rpath,@executable_path -o out",
        ], "caught 2\nlibrary frame unwound\ncaught 4\n504\n", libraries=["libproblem.dylib"], minimum=minimum)
        # Functions that only DWARF unwind records can describe, and others that call them.
        yield Program(f"cxx-dwarf{name}", "cxx_dwarf", [f"cxx {options} main.cc frames.cc -o out"], FRAMES, 1,
                      minimum=minimum)
        # LLD drops the records behind the gap, so that the exception ends the program. Apple's linker refuses the gap ("empty CIE").
        yield Program(f"cxx-frame-gap-classic{name}", "cxx_frame_gap", [f"cxx {options} main.cc gap.S later.S -Wl,-ld_classic -o out"],
                      "caught 1\ncaught 2\ncaught 3\n", minimum=minimum, without=("lld", "bald", "bald-as-ld"))
        yield Program(f"cxx-frame-gap{name}", "cxx_frame_gap", [f"cxx {options} main.cc gap.S later.S -o out"],
                      "caught 1\ncaught 2\ncaught 3\n", minimum=minimum, without=("lld", "apple"))
        yield Program(f"cxx-library{name}", "cxx_library", [f"cxx {options} main.cc join.cc -o out"], LIBRARY, 9,
                      linux=NOTHING, minimum=minimum)

    sent = "[5 one:two:]\n12\n[5 plain]\n5\n[5 one:two:]\n[5 plain]\n[5 a third]\n12\n"
    for name, options, minimum in [("", "", "13.0"), ("-small", "-Wl,-objc_stubs_small,-dead_strip", "13.0"),
                                   ("-old", "", "11.0")]:
        yield Program(f"c-selectors{name}", "c_selectors", [
            library.format("libdispatch") + " dispatch.c",
            f"cc -O1 main.c other.c libdispatch.dylib -Wl,-rpath,@executable_path {options} -o out"], sent,
            libraries=["libdispatch.dylib"], minimum=minimum)
    yield Program("c-selectors-static", "c_selectors", ["cc -O1 main.c other.c dispatch.c -o out"], sent)

    for name, options in [("", ""), ("-dead-strip", "-Wl,-dead_strip")]:
        yield Program(f"objc-runtime{name}", "objc_runtime", [
            "cc -c animal.m extra.m", "ar libanimal.a animal.o extra.o",
            f"cc main.m -L. -lanimal -ObjC -lobjc {options} -o out"], ANIMALS, linux=LINK)
    yield Program("objc-runtime-dylib", "objc_runtime", [
        "cc -dynamiclib -install_name @rpath/libanimal.dylib animal.m extra.m -lobjc -o libanimal.dylib",
        "cc main.m libanimal.dylib -lobjc -Wl,-rpath,@executable_path -o out"], ANIMALS, linux=LINK)
    yield Program("objc-foundation", "objc_foundation", [
        "cc -fobjc-arc -fobjc-arc-exceptions -c category.m", "ar libcategory.a category.o",
        "cc -fobjc-arc -dynamiclib -install_name @rpath/libgreeter.dylib library.m -framework Foundation -o libgreeter.dylib",
        "cc -fobjc-arc -fobjc-arc-exceptions main.m libgreeter.dylib -L. -lcategory -ObjC -framework Foundation "
        "-Wl,-rpath,@executable_path -o out",
    ], "hello w\u00f6rld!\nHELLO W\u00d6RLD?\na,b,c 2 2\nFailure\nfinally\nunrecognized\n1 cba\nloud gone\n", linux=NOTHING)

    for name, options in [("", ""), ("-optimized", "-O"), ("-debug", "-g"), ("-old", "")]:
        yield Program(f"rust{name}", "rust", [f"rustc {options} main.rs -o out"], RUST, 8, linux=LINK,
                      minimum="11.0" if name == "-old" else "13.0")
    clib = "56 8 1\n"
    yield Program("rust-cdylib", "rust", [
        "rustc --crate-type=cdylib clib.rs -Clink-arg=-Wl,-install_name,@rpath/libclib.dylib -o libclib.dylib",
        "cc clib.c libclib.dylib -Wl,-rpath,@executable_path -o out"], clib, linux=LINK,
        exports={"libclib.dylib": ["_rust_catch", "_rust_sum"]})
    yield Program("rust-staticlib", "rust", ["rustc --crate-type=staticlib clib.rs -o libclib.a",
                                             "cc clib.c libclib.a -Wl,-dead_strip -o out"], clib, linux=LINK)
    yield Program("rust-dylib", "rust", [
        "rustc --crate-type=dylib --crate-name=dep -Cprefer-dynamic dep.rs -o libdep.dylib",
        "rustc -Cprefer-dynamic -L. --extern=dep=libdep.dylib app.rs -o out "
        "-Clink-arg=-Wl,-rpath,@executable_path -Clink-arg=-Wl,-rpath,{rust}"],
        "woof 7 2\nSome(\"from dependency\")\n", linux=LINK)

    # Before macOS 12, the parts of the runtime that newer systems have are linked in.
    for name, options, minimum in [("", "", "13.0"), ("-optimized", "-O -Xlinker -dead_strip", "13.0"),
                                   ("-debug", "-g", "13.0"), ("-old", "", "11.0")]:
        yield Program(f"swift{name}", "swift", [f"swiftc {options} main.swift shapes.swift -o out"], SWIFT,
                      linux=NOTHING, minimum=minimum)
    module = "swiftc -parse-as-library -emit-module -module-name Greeter"
    yield Program("swift-dylib", "swift", [
        f"{module} -emit-library -enable-library-evolution greeter.swift -o libGreeter.dylib "
        "-Xlinker -install_name -Xlinker @rpath/libGreeter.dylib",
        "swiftc client.swift -I. -L. -lGreeter -Xlinker -rpath -Xlinker @executable_path -o out"],
        GREETED, linux=NOTHING)
    yield Program("swift-archive", "swift", [
        f"{module} -c greeter.swift -o greeter.o", "ar libGreeter.a greeter.o",
        "swiftc client.swift -I. -L. -lGreeter -o out"], GREETED, linux=NOTHING)


class Failure(Exception):
    pass


def run(args, cwd=None, env=None, status=0):
    """Return what a command prints. It must exit with `status`."""
    result = subprocess.run([str(a) for a in args], cwd=cwd, env=env, stdin=subprocess.DEVNULL, timeout=300,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode != status:
        raise Failure(f"{shlex.join(map(str, args))}\nexited with {result.returncode}\n{result.stdout[-3000:]}")
    return result.stdout


# Keep the arguments and inputs of every link, since drivers delete their
# temporary objects. The linker then reads the copies.
SHIM = r"""#!/bin/sh
n=1
while ! mkdir "link-$n" 2>/dev/null; do n=$((n + 1)); done
i=0 previous=
for a do
    shift
    case $previous,$a in
        -o,*|-lto_library,*|*,/Applications/*|*,/Library/*) ;;
        *) if [ -f "$a" ]; then
               i=$((i + 1))
               copy="link-$n/$i-${a##*/}"
               ln "$a" "$copy" 2>/dev/null || cp "$a" "$copy" || exit 1
           fi ;;
    esac
    previous=$a
    [ -z "$copy" ] || a=$copy
    copy=
    printf '"%s"\n' "$a" >> "link-$n/args"
    set -- "$@" "$a"
done
"""


@dataclass
class Linker:
    name: str
    # Holds the shim under the name that the driver looks for.
    tools: Path
    # Whether drivers are told that this is LLD.
    lld: bool

    def options(self):
        return [f"-B{self.tools}/"] + (["-fuse-ld=lld"] if self.lld else [])


class Setup:
    """The tools and libraries of this machine."""

    def __init__(self, root, args):
        self.root = root
        self.clang, self.sdk = args.clang, root / "sdk"
        # Checks the claim of clanker-docs/macho-link-claim.md, if it was built.
        claim = Path(os.environ.get("LEAN_PATH") or "/none", "MachoLinkClaimMain").absolute()
        self.claim = claim if claim.exists() else None
        # Images by linker, and those of LLD that are not what the claim asks for.
        self.right, self.others = Counter(), {}
        if MAC:
            self.sdk = run(["xcrun", "--sdk", "macosx", "--show-sdk-path"]).strip()
        else:
            shutil.copytree(SOURCES / "sdk", self.sdk)
        channel = re.search(r'channel = "(.+)"', (ROOT / "rust-toolchain.toml").read_text())[1]
        self.env = {**os.environ, "RUSTUP_TOOLCHAIN": channel, "SDKROOT": str(self.sdk),
                    "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL": "0"}
        self.emulator = [sys.executable]
        if not MAC and not importlib.util.find_spec("unicorn"):
            self.emulator = ["uv", "run", "--quiet", "--no-project", "--with", "unicorn==2.1.4", "python"]
        self.emulator.append(ROOT / "scripts/macho_dyld_emulator.py")

    def prepare_rust(self):
        run(["rustup", "target", "add", *ARCHES.values()], env=self.env)
        if MAC:
            return
        # Let the stub library export what the Rust libraries want from macOS.
        # Only the compiler's own tool is sure to understand its bitcode.
        sysroot = Path(run(["rustc", "--print=sysroot"], env=self.env).strip())
        nm = next(sysroot.glob("lib/rustlib/*/bin/llvm-nm"))
        wanted, found = set(), set()
        for target in ARCHES.values():
            where = Path(run(["rustc", f"--target={target}", "--print=target-libdir"], env=self.env).strip())
            for library in where.glob("*.rlib"):
                for line in run([nm, "--quiet", library]).splitlines():
                    parts = line.split()
                    # Lower case marks a local name.
                    if len(parts) > 1 and re.fullmatch("[A-Z]", parts[-2]):
                        (wanted if parts[-2] == "U" else found).add(parts[-1])
        path = self.sdk / "usr/lib/libSystem.tbd"
        missing = sorted(n for n in wanted - found if not re.match(r"_*(_R|_ZN)", n))
        path.write_text(path.read_text().replace("symbols: [", f"symbols: [ {', '.join(missing)},", 1))
        for name in ("libc", "libm", "libiconv"):
            (self.sdk / f"usr/lib/{name}.tbd").symlink_to("libSystem.tbd")

    def linker(self, name, path, lld):
        tools = self.root / "tools" / name
        tools.mkdir(parents=True)
        shim = tools / ("ld64.lld" if lld else "ld")
        shim.write_text(f'{SHIM}exec {shlex.quote(str(path))} "$@"\n')
        shim.chmod(0o755)
        return Linker(name, tools, lld)

    def command(self, step, program, linker, arch):
        if "{rust}" in step:
            libraries = run(["rustc", f"--target={ARCHES[arch]}", "--print=target-libdir"], env=self.env)
            step = step.replace("{rust}", shlex.quote(libraries.strip()))
        tool, *args = shlex.split(step)
        if tool == "ar":
            return ["ar" if MAC else "llvm-ar", "rcs", *args]
        if MAC:
            target = ["-arch", arch, f"-mmacosx-version-min={program.minimum}"]
        else:
            target = [f"--target={arch}-apple-macos{program.minimum}", "-isysroot", self.sdk]
        if tool == "rustc":
            # rustc already gives the driver the architecture and version.
            driver = linker.options() + ([] if MAC else target)
            return ["rustc", "--edition=2024", f"--target={ARCHES[arch]}", f"-Clinker={self.clang}",
                    *(f"-Clink-arg={a}" for a in driver), *args]
        if tool == "swiftc":
            driver = [a for option in linker.options() for a in ("-Xclang-linker", option)]
            return ["xcrun", "--sdk", "macosx", "swiftc", "-swift-version", "5", "-target",
                    f"{arch}-apple-macosx{program.minimum}", *([] if "-c" in args else driver), *args]
        driver = {"cc": self.clang, "cxx": f"{self.clang}++"}[tool]
        return [driver, *target, *(["-std=c++17"] if tool == "cxx" else []),
                *([] if "-c" in args else linker.options()), *args]

    def audit(self, path, arch):
        """Other tools must read the file without a complaint."""
        if MAC:
            # Linkers sign only arm64 images unless asked.
            if arch == "arm64":
                run(["codesign", "--verify", "--strict", path])
            run(["xcrun", "dyld_info", "-validate_only", path])
            return
        result = subprocess.run(["llvm-objdump", "--macho", "--all-headers", "--exports-trie", "--rebase", "--bind",
                                 "--lazy-bind", "--weak-bind", "--unwind-info", "--function-starts", "--data-in-code",
                                 "--indirect-symbols", path], capture_output=True, text=True, errors="replace")
        if result.returncode or result.stderr.strip():
            raise Failure(f"llvm-objdump {path}\n{result.stderr[:2000]}")

    def compare(self, program, linker, arch, where, link):
        """The image must be what the command and the inputs say."""
        args = [line[1:-1] for line in (where / f"link-{link}/args").read_text().splitlines()]
        output = args[len(args) - 1 - args[::-1].index("-o") + 1]
        result = subprocess.run([self.claim, *(["--lld"] if linker.name in ("lld", "lean") else []), output, *args], cwd=where, capture_output=True, text=True, errors="replace")
        if result.stdout.strip() == "right":
            self.right[linker.name] += 1
        elif linker.name == "lld":
            self.others[f"{program.name} {arch}: {output}"] = result.stderr.strip()
        else:
            raise Failure(f"{output} is not right: {result.stderr[:2000]}")

    def start(self, program, arch, where):
        """Run `out`, and return its output and exit status."""
        if MAC:
            result = subprocess.run([where / "out"], cwd=where, capture_output=True, timeout=120, encoding="utf-8",
                                    errors="replace")
            return result.stdout, result.returncode, result.stderr[-2000:]
        seen = json.loads(run([*self.emulator, arch, "out", *program.libraries], cwd=where))
        return seen.get("out"), seen.get("exit"), seen.get("error", "")

    def check(self, program, linker, arch):
        where = self.root / program.name / f"{arch}-{linker.name}"
        shutil.copytree(SOURCES / program.source, where)
        env = {**self.env, "MACOSX_DEPLOYMENT_TARGET": program.minimum}
        links = 0
        for step in program.steps:
            fails = step.startswith("!")
            command = self.command(step.lstrip("!"), program, linker, arch)
            run(command, where, env, 1 if fails else 0)
            # Make sure that the driver called the linker under test.
            now = len(list(where.glob("link-*")))
            if now != links + (" -c " not in step and not step.startswith("ar ") and "staticlib" not in step):
                raise Failure(f"{step}: the driver did not call {linker.name} once")
            if self.claim and now > links and not fails:
                self.compare(program, linker, arch, where, now)
            links = now
        for path in where.iterdir():
            if path.suffix in (".dylib", ".bundle") or path.name == "out":
                self.audit(path, arch)
        for path, names in program.exports.items():
            seen = run(["nm" if MAC else "llvm-nm", "-gUj", path], where).split()
            if sorted(seen) != names:
                raise Failure(f"{path} exports {seen}, not {names}")
        if program.output and (MAC or program.linux == RUN):
            output, status, error = self.start(program, arch, where)
            if (output, status) != (program.output, program.status):
                raise Failure(f"exited with {status} {error}\n--- printed\n{output}--- expected\n{program.output}")


def find_linkers():
    """The linkers of scripts/check-lean-formats.py, or the same ones built here."""
    sys.path.insert(0, str(ROOT / "scripts"))
    from reference_lld import reference_lld_dir
    lld = Path(os.environ.get("LLD_DIR") or reference_lld_dir()) / "ld64.lld"
    if os.environ.get("BALD_DIR"):
        return lld, Path(os.environ["BALD_DIR"], "ld64.lld").resolve(strict=True)
    messages = run(["cargo", "build", "--quiet", "--locked", "--no-default-features", "-p", "bald-macho",
                    "--message-format=json"], ROOT)
    for line in messages.splitlines():
        if line.startswith("{") and (built := json.loads(line).get("executable")):
            return lld, Path(built)
    raise Failure("cargo built no bald-macho")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--linker", metavar="NAME=PATH", action="append", default=[],
                        help="also check this linker, which takes ld64.lld's options")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--only", default="", help="check the programs whose names match this pattern")
    parser.add_argument("--arch", choices=ARCHES, action="append")
    parser.add_argument("--linkers", help="check only these linkers, separated by commas")
    parser.add_argument("--list", action="store_true", help="print the programs and how far Linux checks them")
    parser.add_argument("--keep", type=Path, help="work in this new directory and leave the files there")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    chosen = [p for p in programs() if re.search(args.only, p.name)]
    if args.list:
        for p in chosen:
            print(f"{p.linux:8} {p.name}")
        return
    left_out = 0 if MAC else sum(p.linux == NOTHING for p in chosen)
    chosen = [p for p in chosen if MAC or p.linux != NOTHING]
    if not chosen:
        sys.exit("no matching program")

    with tempfile.TemporaryDirectory(prefix="macho-programs-") as temporary:
        root = Path(temporary).resolve()
        if args.keep:
            root = args.keep.resolve()
            root.mkdir(parents=True)
        setup = Setup(root, args)
        if any(p.source == "rust" for p in chosen):
            setup.prepare_rust()
        lld, bald = find_linkers()
        linkers = [("lld", lld, True), ("bald", bald, True),
                   # Drivers pass other options to a linker they take for Apple's.
                   ("bald-as-ld", bald, False)]
        if MAC:
            linkers.append(("apple", run(["xcrun", "-f", "ld"]).strip(), False))
        for linker in args.linker:
            name, path = linker.split("=", 1)
            linkers.append((name, Path(path).resolve(strict=True), True))
        if args.linkers:
            linkers = [l for l in linkers if l[0] in args.linkers.split(",")]
        linkers = [setup.linker(*l) for l in linkers]
        arches = args.arch or list(ARCHES)
        failed = 0
        with ThreadPoolExecutor(args.jobs) as pool:
            jobs = {pool.submit(setup.check, p, l, a): f"{p.name} {a} {l.name}"
                    for p in chosen for a in arches if a in p.arches for l in linkers if l.name not in p.without}
            for job in as_completed(jobs):
                if error := job.exception():
                    failed += 1
                    kind = "" if isinstance(error, Failure) else f"{type(error).__name__}: "
                    print(f"FAILED {jobs[job]}: {kind}{error}\n", flush=True)
        if failed:
            sys.exit(f"{failed} of {len(jobs)} builds failed")
    ran = sum(MAC or p.linux == RUN for p in chosen)
    print(f"{len(chosen)} programs ({ran} run, {len(chosen) - ran} only linked, {left_out} left to a Mac) agree for "
          f"{', '.join(arches)} with {', '.join(l.name for l in linkers)}")
    if setup.claim:
        print(f"right images: {dict(setup.right)}")
        for image, why in sorted(setup.others.items()):
            print(f"not right, by LLD: {image}: {why[:200]}")


if __name__ == "__main__":
    main()
