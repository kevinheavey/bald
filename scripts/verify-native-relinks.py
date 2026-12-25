#!/usr/bin/env python3
"""Edit programs, relink them incrementally, and compare each relink with a clean link.

The programs of native_relink_programs.py are compiled by the platform's own
compilers and linked through their drivers, into three directories: by Bald
with a cache, by Bald without one, and by the platform's linker. After every
edit all three must print the same, exit alike and pass the system's own
checks (`codesign` and `dyld_info` on a Mac). A copy of the previous version that is still running must go on as it was.
With --debug, a debugger also steps into each function from its
unchanged caller, and what it says must be the same for the cached and the
clean link: functions, lines, locals and backtraces.

    python3 scripts/verify-native-relinks.py --bald target/debug/bald --debug

The toolchains are `apple` (on a Mac), `msvc` (in a developer prompt of any
architecture), `arm64ec` (in an ARM64 one) and `mingw` (GCC, also from Linux,
where Wine runs the programs). See clanker-docs/native-relinks.md.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time

from native_relink_programs import PROGRAMS

MAC, WINDOWS = sys.platform == "darwin", os.name == "nt"
SUFFIX = ".exe" if WINDOWS else ""
HERE = Path(__file__).resolve().parent


class Failure(Exception):
    pass


def run(args, cwd, env=None, check=True, timeout=600, stdin=""):
    args = [str(a) for a in args]
    result = subprocess.run(args, cwd=cwd, env=env, input=stdin, timeout=timeout, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if check and result.returncode:
        crash = crash_report() if MAC and "killed by signal" in result.stdout else ""
        raise Failure(f"{subprocess.list2cmdline(args)}\nexited with {result.returncode}\n{result.stdout[-4000:]}{crash}")
    return result


def crash_report():
    """What a Mac recorded of Bald's last crash: why, and the stack that crashed."""
    reports = Path.home() / "Library/Logs/DiagnosticReports"
    for _ in range(60):
        # It has the name of the link that called Bald. Its first line is a summary.
        if found := sorted(reports.glob("ld64*.ips"), key=lambda path: path.stat().st_mtime):
            time.sleep(1)
            report = json.loads(found[-1].read_text().split("\n", 1)[1])
            images = report["usedImages"]
            text = [str(report.get(key, "")) for key in ("exception", "termination", "asi", "vmRegionInfo")]
            for thread in report["threads"]:
                if thread.get("triggered"):
                    text += [f"{images[f['imageIndex']].get('name')} {f.get('symbol', hex(f['imageOffset']))} +{f.get('symbolLocation', 0)}"
                             for f in thread["frames"][:60]]
            return "\n".join(["", "crash report:", *text])
        time.sleep(1)
    return "\nno crash report"


def holders(path):
    """On Windows, the processes that hold `path` open, for messages."""
    if not WINDOWS:
        return ""
    import ctypes
    from ctypes import wintypes

    class Process(ctypes.Structure):
        _fields_ = [("id", wintypes.DWORD), ("started", wintypes.FILETIME), ("name", ctypes.c_wchar * 256),
                    ("service", ctypes.c_wchar * 64), ("kind", ctypes.c_int), ("status", wintypes.ULONG),
                    ("session", wintypes.DWORD), ("restartable", wintypes.BOOL)]

    manager, session = ctypes.WinDLL("rstrtmgr"), wintypes.DWORD()
    if manager.RmStartSession(ctypes.byref(session), 0, ctypes.create_unicode_buffer(33)):
        return "unknown"
    try:
        manager.RmRegisterResources(session, 1, (ctypes.c_wchar_p * 1)(str(path)), 0, None, 0, None)
        needed, count, reasons = wintypes.UINT(), wintypes.UINT(16), wintypes.DWORD()
        found = (Process * 16)()
        status = manager.RmGetList(session, ctypes.byref(needed), ctypes.byref(count), found, ctypes.byref(reasons))
        return f"status {status}: " + ", ".join(f"{p.name} {p.id}" for p in found[:count.value])
    finally:
        manager.RmEndSession(session)


def identity(path):
    """What a relink checks before it trusts the last output."""
    try:
        stat = path.stat()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()[:16]
        return {"size": stat.st_size, "file": stat.st_ino, "device": stat.st_dev, "bytes": digest}
    except OSError as error:
        return {"error": str(error), "holders": holders(path)}


@dataclass
class Arm:
    """One linker's directory. `bald` is the program to call, or None for the platform's linker."""
    name: str
    bald: Path | None
    cached: bool = False


class Toolchain:
    exe, dll = "out", ""
    languages = ("c", "c++", "rust")
    # Whether links with debugging information can be patched.
    debug = True
    patches = True
    rust_target = ""

    def __init__(self, args, root):
        self.args, self.root = args, root
        self.tools = root / "tools"
        self.tools.mkdir(parents=True)
        self.linker = self.tools / f"bald{SUFFIX}"
        shutil.copy2(args.bald, self.linker)
        for name in ("ld", "ld.bfd", "ld64.lld", "lld-link"):
            os.link(self.linker, self.tools / f"{name}{SUFFIX}")
        channel = re.search(r'channel = "(.+)"', (HERE.parent / "rust-toolchain.toml").read_text())[1]
        self.rustc = ["rustc", f"+{channel}"]
        if self.rust_target:
            run(["rustup", "target", "add", "--toolchain", channel, self.rust_target], root)

    def finish(self):
        """Wait for Bald to end on Windows, where the process that links outlives the one called."""
        start = time.perf_counter()
        while WINDOWS and time.perf_counter() < start + 60:
            try:
                self.linker.open("r+b").close()
                break
            except PermissionError:
                time.sleep(0.002)
        return time.perf_counter() - start

    def env(self, arm, where, output):
        return {**os.environ, "BALD_CACHE": str(where / f"{output}.cache") if arm.cached else "0",
               "BALD_INCREMENTAL": "1" if arm.cached else "0", "BALD_INTERNAL_REPLACE_SPACING": "0"}

    def command(self, program):
        """How to start a finished program."""
        return [program]

    def check(self, image):
        """Let the system check a file."""

    def driver(self, arm):
        raise NotImplementedError

    def debugger(self, program, where, stops):
        raise NotImplementedError

    def rust(self, program, arm, where, sources):
        flags = [f"-Clink-arg={a}" for a in self.driver(arm)]
        target = [f"--target={self.rust_target}"] if self.rust_target else []
        # Few units, which most edits reshuffle, or rustc's many, as in Cargo's debug builds.
        units = [] if program.cargo else ["-Ccodegen-units=16"]
        return [*self.rustc, "--edition=2024", *target, "-Cdebuginfo=2" if self.debug else "-Cdebuginfo=0", *units,
                "-Wlinker-messages", f"-Cincremental={where / 'rustc'}", *self.rust_linker(arm), *flags, sources / "main.rs", "-o",
                where / self.exe]


class Apple(Toolchain):
    dll = "libshapes.dylib"
    languages = ("c", "c++", "rust", "objc", "swift")

    def __init__(self, args, root):
        self.arch = args.arch or ("arm64" if os.uname().machine == "arm64" else "x86_64")
        self.rust_target = {"arm64": "aarch64", "x86_64": "x86_64"}[self.arch] + "-apple-darwin"
        super().__init__(args, root)
        self.sdk = run(["xcrun", "--show-sdk-path"], root).stdout.strip()
        os.environ["SDKROOT"] = self.sdk
        self.lto = ["-flto"] if args.lto else []

    def driver(self, arm):
        return [f"--ld-path={self.tools / 'ld64.lld'}", "-Wl,--stats"] if arm.bald else []

    def rust_linker(self, arm):
        return ["-Clinker=clang"]

    def compile(self, source, output, program):
        if source.suffix == ".swift":
            raise AssertionError("Swift files are compiled together")
        flags = ["-std=c++17"] if source.suffix == ".cc" else ["-fobjc-arc"] if source.suffix == ".m" else []
        run(["clang", "-arch", self.arch, "-g", "-O0" if not self.lto else "-O1", *self.lto, *flags, "-c", source, "-o", output],
            source.parent)

    def compile_swift(self, sources, objects):
        names = [s.name for s in sources]
        run(["xcrun", "swiftc", "-target", f"{self.arch}-apple-macosx13.0", "-g", "-Onone", "-module-name", "out", "-c", *names],
            sources[0].parent)
        for name in names:
            shutil.copy2(sources[0].parent / Path(name).with_suffix(".o"), objects / f"{name}.o")

    def link(self, program, arm, where, objects, library):
        driver = {"c": ["clang"], "c++": ["clang++"], "objc": ["clang"],
                  "swift": ["xcrun", "swiftc", "-target", f"{self.arch}-apple-macosx13.0"]}[program.language]
        options = self.driver(arm)
        if program.language == "swift":
            options = [a for option in options for a in ("-Xclang-linker", option)]
        else:
            options += ["-arch", self.arch, *self.lto]
        if program.language == "objc":
            options += ["-framework", "Foundation"]
        text = []
        if library:
            text.append(run([*driver, *options, "-dynamiclib", "-install_name", f"@rpath/{self.dll}", *library, "-o",
                             where / self.dll], where, self.env(arm, where, self.dll)).stdout)
            objects = [*objects, where / self.dll]
            options += ["-Wl,-rpath,@executable_path"]
        text.append(run([*driver, *options, *objects, "-o", where / self.exe], where,
                        self.env(arm, where, self.exe)).stdout)
        return text

    def command(self, program):
        return ["arch", f"-{self.arch}", program]

    def check(self, image):
        # Linkers sign only arm64 images unless asked.
        if self.arch == "arm64":
            run(["codesign", "--verify", "--strict", image], image.parent)
        run(["xcrun", "dyld_info", "-validate_only", image], image.parent)

    def debugger(self, program, where, stops):
        env = {**os.environ, "RELINK_STOPS": json.dumps(stops), "RELINK_IMAGE": str(where / self.exe),
               "RELINK_RESULT": str(where / "debug.json"), "RELINK_LIBRARY": self.dll}
        (where / "debug.json").unlink(missing_ok=True)
        text = run(["xcrun", "lldb", "-b", "-o", f"command script import {HERE / 'native_relink_lldb.py'}"], where, env,
                   check=False, timeout=300).stdout
        if not (where / "debug.json").exists():
            raise Failure(f"lldb wrote no result\n{text[-4000:]}")
        return json.loads((where / "debug.json").read_text()), text


class Mingw(Toolchain):
    exe, dll = "out.exe", "shapes.dll"
    prefix = "" if WINDOWS else "x86_64-w64-mingw32-"
    languages = ("c", "c++")
    # An image with DWARF is always linked in full.
    debug = False

    def driver(self, arm):
        if not arm.bald:
            return []
        return [f"-B{self.tools}/" if WINDOWS else f"--ld-path={self.tools / 'ld'}", "-Wl,--stats"]

    def compile(self, source, output, program):
        tool = f"{self.prefix}g++" if source.suffix == ".cc" else f"{self.prefix}gcc"
        define = [f"-D{'LIBRARY' if source.name in program.library else 'APP'}"] if program.library else []
        run([tool, "-O0", *define, "-c", source, "-o", output], source.parent)

    def link(self, program, arm, where, objects, library):
        tool = [self.prefix + ("g++" if program.language == "c++" else "gcc")]
        if arm.bald and not WINDOWS:
            # Linux distributions fix the linker of their cross GCC.
            tool = ["clang++" if program.language == "c++" else "clang", "--target=x86_64-w64-mingw32"]
        text = []
        if library:
            text.append(run([*tool, *self.driver(arm), "-shared", *library, "-o", where / self.dll,
                             f"-Wl,--out-implib,{where / 'shapes.dll.a'}"], where,
                            self.env(arm, where, self.dll)).stdout)
            objects = [*objects, where / "shapes.dll.a"]
        text.append(run([*tool, *self.driver(arm), *objects, "-o", where / self.exe], where,
                        self.env(arm, where, self.exe)).stdout)
        return text

    def __init__(self, args, root):
        super().__init__(args, root)
        if not WINDOWS:
            # Where Wine finds the DLLs of GCC.
            library = Path(run([f"{self.prefix}g++", "-print-file-name=libstdc++-6.dll"], root).stdout.strip())
            os.environ.setdefault("WINEDEBUG", "-all")
            os.environ["WINEPATH"] = f"{library.parent};/usr/x86_64-w64-mingw32/lib"

    def command(self, program):
        return [program] if WINDOWS else ["wine", program]


class Msvc(Toolchain):
    exe, dll = "out.exe", "shapes.dll"

    def __init__(self, args, root):
        self.machine = {"x64": "x64", "arm64": "arm64", "x86": "x86"}[os.environ["VSCMD_ARG_TGT_ARCH"]]
        self.rust_target = {"x64": "x86_64", "arm64": "aarch64", "x86": "i686"}[self.machine] + "-pc-windows-msvc"
        self.flags = []
        super().__init__(args, root)
        # Git's shell has a `link` of its own, which rustc would find.
        tools = Path(shutil.which("cl.exe")).parent
        os.environ["PATH"] = f"{tools};{os.environ['PATH']}"
        self.system = tools / "link.exe"

    def driver(self, arm):
        return ["--stats"] if arm.bald else []

    def rust_linker(self, arm):
        return [f"-Clinker={self.tools / 'lld-link.exe'}"] if arm.bald else []

    def compile(self, source, output, program):
        define = [f"/D{'LIBRARY' if source.name in program.library else 'APP'}"] if program.library else []
        language = ["/std:c++17", "/Tp", source] if source.suffix == ".cc" else [source]
        optimized = ["/O2", "/GL"] if self.args.lto else ["/Od"]
        run(["cl.exe", "/nologo", "/c", "/Z7", *optimized, "/EHsc", "/MD", *self.flags, *define, f"/Fo{output}", *language],
            source.parent)

    def link(self, program, arm, where, objects, library):
        linker = [self.tools / "lld-link.exe", *self.driver(arm)] if arm.bald else [self.system, "/nologo"]
        mode = "/incremental" if arm.name != "clean" and not self.args.lto else "/incremental:no"
        options = [f"/machine:{self.machine}", "/debug:full", mode, "/opt:noref,noicf"]
        if self.args.lto:
            options.append("/ltcg")
        text = []
        if library:
            text.append(run([*linker, *options, "/dll", *library, f"/out:{where / self.dll}", f"/pdb:{where / 'shapes.pdb'}",
                             f"/implib:{where / 'shapes.lib'}"], where, self.env(arm, where, self.dll)).stdout)
            objects = [*objects, where / "shapes.lib"]
        text.append(run([*linker, *options, "/subsystem:console", *objects, f"/out:{where / self.exe}", f"/pdb:{where / 'out.pdb'}"],
                        where, self.env(arm, where, self.exe)).stdout)
        return text

    def cdb(self):
        machine = "arm64" if self.machine.startswith("arm64") else self.machine
        return Path(os.environ["ProgramFiles(x86)"], "Windows Kits", "10", "Debuggers", machine, "cdb.exe")

    def visual_studio(self, where, stops):
        result = where / "studio.json"
        result.unlink(missing_ok=True)
        places = [[str(where.parent / "src" / file), line, name] for file, line, name in stops]
        # PowerShell would take the quotes of JSON for its own.
        (where / "stops.json").write_text(json.dumps(places))
        script = (f"& '{HERE / 'native_relink_vs.ps1'}' -Image '{where / self.exe}' "
                  f"-Stops (Get-Content -Raw '{where / 'stops.json'}') -Result '{result}'")
        text = run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script], where, check=False,
                   timeout=600).stdout
        if not result.exists():
            raise Failure(f"Visual Studio wrote no result\n{text[-4000:]}")
        return json.loads(result.read_text(encoding="utf-8-sig")), text

    def debugger(self, program, where, stops):
        if self.args.visual_studio:
            return self.visual_studio(where, stops)
        # Step into each call, look around, and go on to the next one.
        script = [".lines -e", "l+t", "l+s", "sxd eh"]
        script += [f"bu `out!{file}:{line}`" for file, line, _ in stops]
        module = "shapes" if program.library else "out"
        for _, _, name in stops:
            # The place is where the step arrived: a Rust function's name has its path too.
            place = f'.printf "@@ place {name} %x\\n", @$ip - {module}'
            script += ["g", ".echo @@ stop", "k", "t", place, f".echo @@ step {name}", "k", "p", "p", ".echo @@ next", "k", "dv", "gu",
                       ".echo @@ out", "k"]
        script += [".echo @@ names", *(f"x {module}!{name}" for _, _, name in stops), "q", ""]
        (where / "debug.txt").write_text("\n".join(script))
        text = run([self.cdb(), "-y", where, "-srcpath", where.parent / "src", "-cf", where / "debug.txt", where / self.exe], where,
                   check=False, timeout=300).stdout
        seen, now = [], None
        for line in text.splitlines():
            if at := re.search(r"@@ (stop|step \w+|next|out|names)\s*$", line):
                if ".echo" not in line:
                    now = {"at": at[1], "frames": [], "locals": []}
                    seen.append(now)
            elif now and (frame := re.search(r"(\w+)!([^\s+\[]+)(?:\+0x\w+)?(?: \[(.*) @ (\d+)\])?\s*$", line)):
                name = frame[2].split("(")[0]
                place = f"{Path(frame[3]).name}:{frame[4]}" if frame[3] else ""
                now["frames"].append(f"{frame[1]}!{name} {place}".strip())
            elif now and (local := re.match(r"\s+(\w+) = (.*)", line)):
                now["locals"].append(f"{local[1]} = {local[2]}")
        for stop in seen:
            # The CRT and Windows start the program alike.
            stop["frames"] = [f for f in stop["frames"] if f.startswith(("out!", "shapes!")) and "scrt" not in f and "CRT" not in f]
        return seen, text


class Arm64ec(Msvc):
    patches = False
    languages = ("c", "c++")

    def __init__(self, args, root):
        super().__init__(args, root)
        self.machine, self.flags = "arm64ec", ["/arm64EC"]
        self.rust_target = ""


TOOLCHAINS = {"apple": Apple, "msvc": Msvc, "arm64ec": Arm64ec, "mingw": Mingw}


def stops_of(program, sources):
    found = []
    for number, line in enumerate((sources / program.stops).read_text().splitlines(), 1):
        if step := re.search(r"STEP (\w+)", line):
            found.append([program.stops, number, step[1]])
    return found


def kind_of(text):
    for kind in ("patch-link", "null-link"):
        if kind in text:
            return kind
    return "full"


def remarks(text):
    """What Bald said, but for its timings."""
    return [line.strip() for line in text.splitlines() if "bald: " in line and " cpus " not in line]


class Session:
    def __init__(self, program, toolchain, args, root):
        self.program, self.toolchain, self.args = program, toolchain, args
        self.root = root / program.name
        self.sources, self.objects = self.root / "src", self.root / "obj"
        self.arms = [Arm("cached", args.bald, True), Arm("clean", args.bald), Arm("system", None)]
        for path in (self.sources, self.objects, *(self.root / a.name for a in self.arms)):
            path.mkdir(parents=True)
        self.knobs = {name: 0 for name in program.knobs}
        self.kinds, self.refused = Counter(), Counter()
        self.problems = []
        self.left, self.places = {}, {}
        self.outlived = []

    def values(self):
        return {name: values[self.knobs[name]] for name, values in self.program.knobs.items()}

    def build(self):
        """Write and compile what the knobs changed."""
        changed = []
        files = self.program.files(self.values())
        if self.program.name == "c":
            files |= {f"bulk{i}.c": f"const char bulk{i}[4 << 20] = {{{i + 1}}};\n" for i in range(self.args.bulk // 4)}
        for name, text in files.items():
            path = self.sources / name
            if not path.exists() or path.read_text() != text:
                path.write_text(text)
                changed.append(path)
        if self.program.language == "rust":
            return
        if self.program.language == "swift":
            self.toolchain.compile_swift(sorted(self.sources.glob("*.swift")), self.objects)
            return
        everything = any(path.suffix == ".h" for path in changed)
        for path in sorted(self.sources.iterdir()):
            if path.suffix in (".c", ".cc", ".m") and (everything or path in changed):
                self.compile(path, self.objects / f"{path.name}.o")

    def compile(self, source, output):
        """Compile, again if something still held the object, and say what did."""
        for attempt in range(20):
            try:
                return self.toolchain.compile(source, output, self.program)
            except Failure as failure:
                if "Permission denied" not in str(failure) or attempt == 19:
                    raise
                print(f"{self.program.name}: {output} was held by {holders(output)}", flush=True)
                time.sleep(0.5)

    def link(self, arm):
        where = self.root / arm.name
        if self.program.language == "rust":
            env = self.toolchain.env(arm, where, self.toolchain.exe)
            exe, uplifted = where / self.toolchain.exe, where / "uplifted"
            outputs = [exe, exe.with_suffix(".pdb")] if self.program.cargo else []
            if self.program.cargo and arm.cached:
                # Bald's defaults, which put the cache beside an output in a marked directory.
                env.pop("BALD_CACHE")
                env.pop("BALD_INCREMENTAL")
                (where / "CACHEDIR.TAG").write_text("Signature: 8a477f597d28d172789f06886806bc55\n")
            for output in outputs:
                try:
                    output.unlink(missing_ok=True)
                    (uplifted / output.name).unlink(missing_ok=True)
                except PermissionError as error:
                    raise Failure(f"cannot delete {output}: {error}") from error
            text = run(self.toolchain.rust(self.program, arm, where, self.sources), where, env).stdout
            uplifted.mkdir(exist_ok=True)
            for output in filter(Path.exists, outputs):
                os.link(output, uplifted / output.name)
            return [text]
        inputs = sorted(self.objects.iterdir())
        library = [p for p in inputs if p.name.removesuffix(".o") in self.program.library]
        return self.toolchain.link(self.program, arm, where, [p for p in inputs if p not in library], library)

    def start(self, arm, args=()):
        return self.toolchain.command(self.root / arm.name / self.toolchain.exe) + list(args)

    def result(self, arm):
        result = run(self.start(arm), self.root / arm.name, check=False, timeout=120)
        return result.returncode, result.stdout

    def running(self):
        """Start the cached program and let it answer once."""
        process = subprocess.Popen([str(a) for a in self.start(self.arms[0], ["wait"])], cwd=self.root / "cached",
                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                   encoding="utf-8", errors="replace")
        return process, self.ask(process)

    @staticmethod
    def ask(process):
        lines = []
        try:
            process.stdin.write("go\n")
            process.stdin.flush()
        except OSError:
            return lines
        while (line := process.stdout.readline()) and line.rstrip() != ".":
            lines.append(re.sub(r"\d+", "N", line.rstrip()))
        return lines

    def note(self, step, text):
        self.problems.append(f"{self.program.name} {step}: {text}")
        print(f"FAILED {self.problems[-1]}\n", flush=True)

    def outputs(self):
        names = [self.toolchain.exe] + ([self.toolchain.dll] if self.program.library else [])
        return {name: identity(self.root / "cached" / name) for name in names}

    def step(self, step, number=0):
        self.build()
        now = self.outputs() if self.left else {}
        if now != self.left:
            self.note(step, f"an output changed after its link: {self.left} then {now}")
        # Windows cannot patch a program that runs: also relink ones that ended.
        old = self.running() if number % 3 == 2 and self.args.running else None
        cached = self.arms[0]
        try:
            texts = self.link(cached)
        except Failure as failure:
            if not old:
                raise
            # Windows locks a running program. Its linker refuses too.
            print(f"{self.program.name} {step}: refused while running: {str(failure).strip().splitlines()[-3:]}", flush=True)
            self.kinds["refused"] += 1
            texts = None
        if old:
            process, said = old
            again = self.ask(process)
            try:
                process.stdin.close()
            except OSError:
                pass
            rest = process.stdout.read()
            status = process.wait(60)
            if again != said or status or rest:
                self.note(step, f"the running program changed: {said} then {again}, {rest!r}, status {status}")
        if texts is None:
            texts = self.link(cached)
        if not all(re.search(r"bald|patch-link|null-link", text) for text in texts):
            raise Failure(f"the driver did not call Bald: {texts}")
        for text in texts:
            self.kinds[kind_of(text)] += 1
            if kind_of(text) == "full":
                self.refused[next((line for line in text.splitlines() if "declined" in line), "no reason given: " + " ".join(remarks(text)))] += 1
        if self.args.wait:
            self.outlived.append(self.toolchain.finish())
        self.left = self.outputs()
        for arm in self.arms[1:]:
            self.link(arm)
        results = {arm.name: self.result(arm) for arm in self.arms}
        if len(set(results.values())) > 1:
            self.note(step, "\n".join(f"--- {name} exited with {status}\n{text}" for name, (status, text) in results.items()))
        if results["system"][0] != self.values()["constant"]:
            self.note(step, f"the program is broken: {results['system']}")
        images = [self.toolchain.exe] + ([self.toolchain.dll] if self.program.library else [])
        for arm in self.arms[:2]:
            for image in images:
                try:
                    self.toolchain.check(self.root / arm.name / image)
                except Failure as failure:
                    self.note(step, f"{arm.name}: {failure}")
        moved = self.debug(step) if self.args.debug and self.toolchain.debug and not self.args.lto else []
        told = ""
        if moved and "patch-link" in map(kind_of, texts):
            self.kinds["patches that moved a function stepped into"] += 1
            told = f", moved {' '.join(moved)}"
        print(f"{self.program.name} {step}: {[kind_of(t) for t in texts]}{told}", flush=True)

    def compare(self, step):
        stops = stops_of(self.program, self.sources)
        arms = self.arms if self.args.debug_system else self.arms[:2]
        seen, texts, problems = {}, {}, []
        for arm in arms:
            seen[arm.name], texts[arm.name] = self.toolchain.debugger(self.program, self.root / arm.name, stops)
        if self.args.verbose:
            for name in seen:
                print(f"--- {name}\n{texts[name]}\n{json.dumps(seen[name], indent=1)}")
        for name in seen:
            steps = [s for s in seen[name] if s["at"].startswith("step")]
            missed = [s for s in steps if not s["frames"] or s["at"].split()[1] not in s["frames"][0]]
            if len(steps) != len(stops) or missed:
                problems.append(f"{name}: a step did not enter its function: {json.dumps(missed or seen[name], indent=1)}\n"
                                f"{texts[name][:6000]}")
        if seen["cached"] != seen["clean"]:
            different = [(a, b) for a, b in zip(seen["cached"], seen["clean"]) if a != b]
            problems.append(f"the debugger saw other things: {json.dumps(different, indent=1)}")
        return problems, texts["cached"]

    def debug(self, step):
        """Debug both arms, and again if they differ: now and then a debugger's step runs past its line."""
        for attempt in range(3):
            problems, text = self.compare(step)
            if not problems:
                break
            print(f"{self.program.name} {step}: debugging again: {problems[0][:200]!r}", flush=True)
        for problem in problems:
            self.note(step, problem)
        before, self.places = self.places, dict(re.findall(r"^@@ place (\w+) ([0-9a-f]+)\s*$", text, re.M))
        return [name for name, place in self.places.items() if before.get(name, place) != place]

    def edits(self):
        rng = random.Random(f"{self.args.seed} {self.program.name}")
        for knob, value in self.program.first:
            yield knob, value
        for _ in range(self.args.edits):
            knob = rng.choice(list(self.program.knobs))
            yield knob, rng.choice([v for v in range(len(self.program.knobs[knob])) if v != self.knobs[knob]])

    def run(self):
        try:
            self.step("start")
            for number, (knob, value) in enumerate(self.edits(), 1):
                self.knobs[knob] = value
                self.step(f"{number} {knob}={self.program.knobs[knob][value]}", number)
        except (Failure, subprocess.TimeoutExpired) as failure:
            self.note("stopped", str(failure))
        if not self.kinds["patch-link"] and self.toolchain.patches and not self.args.lto:
            self.note("end", "no link was a patch")
        lines = [f"  {count} {reason[:400]}" for reason, count in self.refused.most_common(8)]
        if WINDOWS and self.outlived:
            times = sorted(1000 * t for t in self.outlived)
            lines.append(f"  Bald ran on for {times[len(times) // 2]:.0f} ms after a relink, at most {times[-1]:.0f} ms")
        print("\n".join([f"{self.program.name}: {dict(self.kinds)}", *lines]), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bald", type=lambda p: Path(p).resolve(strict=True), required=True, help="the universal linker")
    parser.add_argument("--toolchain", choices=TOOLCHAINS, default="apple" if MAC else "msvc" if WINDOWS else "mingw")
    parser.add_argument("--arch", help="the Mac architecture to build for")
    parser.add_argument("--only", default="", help="only the programs whose names match this pattern")
    parser.add_argument("--edits", type=int, default=10, help="random edits after the fixed ones")
    parser.add_argument("--seed", default="1")
    parser.add_argument("--debug", action="store_true", help="also compare what a debugger says")
    parser.add_argument("--debug-system", action="store_true", help="also debug the platform linker's images")
    parser.add_argument("--visual-studio", action="store_true", help="debug with Visual Studio, not CDB (use --jobs 1)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="programs to work on at once")
    parser.add_argument("--no-running", dest="running", action="store_false", help="do not relink running programs")
    parser.add_argument("--bulk", type=int, default=0, help="megabytes of data to add to the C program")
    parser.add_argument("--no-wait", dest="wait", action="store_false",
                        help="on Windows, go on while Bald still writes its caches")
    parser.add_argument("--lto", action="store_true", help="compile for LTO, or LTCG with MSVC")
    parser.add_argument("--verbose", action="store_true", help="print what the debugger prints")
    parser.add_argument("--keep", type=Path, help="work in this new directory and leave the files there")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="relinks-", ignore_cleanup_errors=True) as temporary:
        root = args.keep.resolve() if args.keep else Path(temporary).resolve()
        root.mkdir(parents=True, exist_ok=True)
        kind = TOOLCHAINS[args.toolchain]
        if args.lto and kind is Arm64ec:
            sys.exit("Bald does not compile ARM64EC /GL objects")
        sessions = [Session(program, kind(args, root / program.name), args, root) for program in PROGRAMS
                    if re.search(args.only, program.name) and program.language in kind.languages
                    and not (args.lto and program.language in ("rust", "swift"))]
        if not sessions:
            sys.exit("no matching program")
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(Session.run, sessions))
        problems = [problem for session in sessions for problem in session.problems]
    if problems:
        sys.exit(f"{len(problems)} differences")
    print("every relink agrees")


if __name__ == "__main__":
    main()
