"""Test DLLs, exports and import libraries of the Lean linker for PE.
pe_link_programs.py has the ordinary programs.

LLD links the same files. Both DLLs must export the same names and numbers,
and both import libraries must have the same records. Then a program is linked
with every linker against every linker's library, and has to run under Wine
with that DLL."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from link_reference_tools import require, run

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import arm64_windows  # noqa: E402

HERE = Path(__file__).resolve().parent
LEAN, RUNTIME = (Path(os.environ["LEAN_PATH"], name) for name in ("PeLinkMain", "PeLinkRuntimeReplay"))
LLD, BALD = (Path(os.environ[name]) for name in ("LLD_DIR", "BALD_DIR"))
TOOLS = {name: shutil.which(name) or shutil.which(f"{name}-18") for name in
         ("clang", "x86_64-w64-mingw32-ld", "i686-w64-mingw32-ld", "llvm-ar", "llvm-dlltool", "llvm-readobj", "wine", "wineboot", "wineserver")}


@dataclass
class Machine:
    name: str
    # In the words of clang and GNU ld, of `-m`, and of `llvm-dlltool`.
    cpu: str
    emulation: str
    definitions: list
    # Symbols of i386 start with an underscore, and `__stdcall` functions end in the size of their arguments.
    symbols: dict = field(default_factory=dict)
    # If not, tables are compared and pe_link_programs.py has the programs.
    runs: bool = True
    root: Path | None = None

    def __post_init__(self):
        self.msvc, self.mingw = f"{self.cpu}-pc-windows-msvc", f"{self.cpu}-w64-mingw32"
        self.ld = TOOLS.get(f"{self.mingw}-ld")

    def words(self, args):
        """The arguments of a case, which are written for x64, for this machine."""
        words = {**self.symbols, "i386pep": self.emulation}
        return [words.get(a, a) for a in args]


MACHINES = (
    Machine("x64", "x86_64", "i386pep", ["-m", "i386:x86-64", "-d", HERE / "pe_link_programs/kernel32.def"]),
    Machine("i386", "i686", "i386pe", ["-m", "i386", "-k", "-d", HERE / "pe_link_programs/kernel32-i386.def"],
            {"/machine:x64": "/machine:x86", "DllMainCRTStartup": "_DllMainCRTStartup@12", "start": "_start", "--undefined=skipped": "--undefined=_skipped"}),
    Machine("ARM64", "aarch64", "arm64pe", [], {"/machine:x64": "/machine:arm64"}, False),
)

EXIT = "__declspec(dllimport) __declspec(noreturn) void __stdcall ExitProcess(unsigned);\n"
LIBRARY = """
int __stdcall DllMainCRTStartup(void *self, int why, void *reserved) { return 1; }
int __stdcall _DllMainCRTStartup(void *self, int why, void *reserved) { return 1; }
int one(void) { return 1; } int two(void) { return 2; } static int cell = 40; int *const where = &cell; int level = 7;
__attribute__((weak)) int soft(void) { return 3; } __attribute__((visibility("hidden"))) int hidden(void) { return 4; }
__asm__(".globl " PREFIX "absolute\\n" PREFIX "absolute = 77");
int __stdcall sized(int a) { return a + 3; } int __fastcall quick(int a, int b) { return a + b; }
"""
# Assembly has to spell the underscore of i386, and other addresses.
COMMON = """
#ifdef __i386__
#define PREFIX "_"
#define AT(NAME) "_" NAME
#else
#define PREFIX ""
#define AT(NAME) NAME "(%rip)"
#endif
"""
SOURCES = {
    "library": LIBRARY,
    "marked": LIBRARY.replace("int one", "__declspec(dllexport) int one").replace("int level", "__declspec(dllexport) int level")
              .replace("int __stdcall sized", "__declspec(dllexport) int __stdcall sized").replace("int __fastcall", "__declspec(dllexport) int __fastcall"),
    "member": "int inner(void) { return 5; }",
    "user": EXIT + "int one(void); __declspec(dllimport) extern int level; void start(void) { ExitProcess(one() * 10 + level); }",
    # Uses the DLL's data without `dllimport`, in each way that a field can.
    "plain": EXIT + "extern int one(void); extern int level; int *const kept[2] = {&level, &level + 1};\n"
             "__asm__(\".globl \" PREFIX \"offset\\n\" PREFIX \"offset: movl \" AT(\"level+0\") \", %eax\\nret\"); int offset(void);\n"
             "__asm__(\".globl \" PREFIX \"longer\\n\" PREFIX \"longer: cmpl $7, \" AT(\"level\") \"\\nsete %al\\nmovzbl %al, %eax\\nret\"); int longer(void);\n"
             "int main(void) { ExitProcess(one() * 10 + level + (kept[1] - kept[0]) * 20 + offset() + longer() * 100); }",
    # The two calling conventions that decorate the names of functions on i386.
    "sized": EXIT + "int one(void); int __stdcall sized(int); int __fastcall quick(int, int); __declspec(dllimport) extern int level;\n"
             "void start(void) { ExitProcess(one() * 10 + level + sized(4) + quick(5, 6)); }",
    "loose": EXIT + "extern int level; void start(void) { ExitProcess(level); }",
    # A helper that checks the tables and destroys every register that a function's arguments can be in.
    "delayed": EXIT + """__declspec(dllimport) void *__stdcall LoadLibraryA(const char *); __declspec(dllimport) void *__stdcall GetProcAddress(void *, const char *);
extern char __ImageBase; int one(void); double mix(int, double, int, double, int, double); double other(double, int, double, int); int __fastcall quick(int, int);
typedef __INTPTR_TYPE__ word;
struct row { unsigned flags, name, handle, slots, lookup, bound, unload, time; }; static int calls;
void *__stdcall __delayLoadHelper2(const struct row *row, void **slot) {
  word *slots = (word *)(&__ImageBase + row->slots), wanted = ((word *)(&__ImageBase + row->lookup))[(word *)slot - slots];
  void **handle = (void **)(&__ImageBase + row->handle);
  if (row->flags != 1 || (sizeof(word) == 8 && ((word)__builtin_frame_address(0) & 15))) ExitProcess(90);
  if (!*handle) *handle = LoadLibraryA(&__ImageBase + row->name);
  *slot = GetProcAddress(*handle, wanted < 0 ? (const char *)(wanted & 0xffff) : &__ImageBase + wanted + 2);
  if (!*slot) ExitProcess(94);
  calls++;
#ifdef __i386__
  __asm__ volatile("xorl %%ecx, %%ecx\\nxorl %%edx, %%edx" ::: "ecx", "edx");
#else
  __asm__ volatile("xorps %%xmm0, %%xmm0\\nxorps %%xmm1, %%xmm1\\nxorps %%xmm2, %%xmm2\\nxorps %%xmm3, %%xmm3\\nxorl %%ecx, %%ecx\\nxorl %%edx, %%edx\\n"
                   "xorl %%r8d, %%r8d\\nxorl %%r9d, %%r9d" ::: "xmm0", "xmm1", "xmm2", "xmm3", "rcx", "rdx", "r8", "r9");
#endif
  return *slot;
}
int _fltused;
void start(void) {
  if (calls) ExitProcess(92);
  int sum = one() + one() + (int)mix(1, 2, 4, 8, 16, 32) + (int)other(1, 2, 4, 8) + quick(5, 6);
  ExitProcess(calls == 4 ? sum : 93);
}""",
    "arguments": "int one(void) { return 1; } int _fltused; double mix(int a, double b, int c, double d, int e, double f) { return a + b + c + d + e + f; }\n"
                 "double other(double a, int b, double c, int d) { return a + b + c + d; } int level = 3;\n"
                 "__declspec(dllexport) int __fastcall quick(int a, int b) { return a + b; }",
    "renamed": EXIT + "int first(void); int second(void); int process(void); int __stdcall GetCurrentProcessId(void);\n"
               "void start(void) { ExitProcess(first() * 10 + second() + (process() == GetCurrentProcessId()) * 100); }",
    # A program can export too.
    "program": EXIT + "__declspec(dllexport) int shared(void) { return 6; } void start(void) { ExitProcess(shared()); }",
}
DEFINITIONS = {
    "renamed": """; A comment; with "quotes
LIBRARY renamed.dll  BASE=0x19000000
VERSION 3.4
STACKSIZE 0x300000,0x2000
EXPORTS
    first = one @7
    second = two @9 NONAME
    "process" = kernel32.GetCurrentProcessId
    level @ 20 DATA
    quiet = two PRIVATE
""",
    "plain": "EXPORTS\none\nlevel DATA\nsized\nquick",
    "bare": "EXPORTS one ; a comment\nlevel DATA",
    "broken": "EXPORTS\n one = ",
    "strange": "SECTIONS\n .text READ",
}
LINK, GNU = "lld-link", "ld.lld"


@dataclass
class Library:
    name: str
    style: str
    args: list
    # Names that must be exported and must not be.
    has: tuple = ()
    lacks: tuple = ()
    # The object of a program that uses the library, and its exit status.
    user: str | None = None
    status: int = 0
    gnu: bool = field(default=False)


SHARED = ["-m", "i386pep", "-shared", "-e", "DllMainCRTStartup"]
LIBRARIES = [
    Library("marked", LINK, ["/dll", "marked.obj"], ("one", "level"), ("two",), "user", 17),
    Library("conventions", LINK, ["/dll", "/noentry", "marked.obj"], ("one", "level"), ("two",), "sized", 35),
    Library("options", LINK, ["/dll", "/export:one", "/EXPORT:level,DATA", "/export:again=two,@5", "/export:one=two", "library.obj"],
            ("one", "level", "again"), ("two",), "user", 17),
    Library("ordinals", LINK, ["/dll", "/noentry", "/export:one,@300,NONAME", "/export:level,@12,NONAME,DATA", "/export:two", "library.obj"],
            ("two",), ("one", "level"), "user", 17),
    Library("constant", LINK, ["/dll", "/noentry", "/export:one", "/export:level,CONSTANT", "library.obj"], ("one", "level"), (), "user", 17),
    Library("definition", LINK, ["/dll", "/def:bare.def", "library.obj"], ("one", "level"), ("two",), "user", 17),
    Library("nothing", LINK, ["/dll", "/noentry", "library.obj"], (), ("one",)),
    Library("fixed", LINK, ["/dll", "/noentry", "/fixed", "/base:0x19000000", "marked.obj"], ("one", "level"), (), "user", 17),
    # The export is what loads the member.
    Library("member", LINK, ["/machine:x64", "/dll", "/noentry", "/export:inner", "member.lib"], ("inner",)),
    Library("every", GNU, [*SHARED, "library.o"], ("one", "two", "where", "level"), ("soft", "hidden", "absolute", "DllMainCRTStartup"), "user", 17, True),
    Library("every-more", GNU, [*SHARED, "--export-all-symbols", "--exclude-symbols=two,where", "marked.o"], ("one", "level"), ("two", "where"), "sized", 35, True),
    Library("every-library", GNU, [*SHARED, "library.o", "--undefined=skipped", "libgcc.a", "--whole-archive", "libmember.a"], ("one", "inner"), ("skipped",), "user", 17),
    # A 32-bit field can only reach the DLL if it stays where it wants to be.
    Library("chosen", GNU, [*SHARED, "--disable-dynamicbase", "marked.o"], ("one", "level"), ("two", "where"), "user", 17, True),
    # The names in the program have the sizes of arguments on i386, and those in the DLL do not.
    Library("plain", GNU, [*SHARED, "library.o", "plain.def"], ("one", "sized", "quick"), ("sized@4",), "sized", 35, True),
    Library("plain-msvc", LINK, ["/dll", "/def:plain.def", "library.obj"], ("one", "sized", "quick"), ("_sized@4",), "sized", 35),
    Library("killed", GNU, [*SHARED, "--kill-at", "marked.o"], ("one", "sized", "quick"), ("sized@4",), "sized", 35, True),
    Library("renamed", GNU, [*SHARED, "library.o", "renamed.def"], ("first", "process", "level", "quiet"), ("one", "second"), "renamed", 112, True),
]
# Name, style, arguments, part of the message.
REFUSED = [
    ("undefined", LINK, ["/dll", "/noentry", "/export:nowhere", "library.obj"], "undefined symbol nowhere"),
    ("twice", LINK, ["/dll", "/noentry", "/export:one,@4", "/export:two,@4", "library.obj"], "have one ordinal"),
    ("nameless", LINK, ["/dll", "/noentry", "/export:one,NONAME", "library.obj"], "neither a name nor an ordinal"),
    ("ordinal", LINK, ["/dll", "/noentry", "/export:one,@70000", "library.obj"], "invalid ordinal"),
    ("word", LINK, ["/dll", "/noentry", "/export:one,LOUD", "library.obj"], "unsupported export"),
    ("absolute", LINK, ["/dll", "/noentry", "/export:absolute", "library.obj"], "cannot export absolute"),
    ("broken", LINK, ["/dll", "/noentry", "/def:broken.def", "library.obj"], "broken.def: "),
    ("strange", LINK, ["/dll", "/noentry", "/def:strange.def", "library.obj"], "unsupported statement SECTIONS"),
    ("borrowed", GNU, ["-m", "i386pep", "-e", "start", "loose.o", "chosen/Lean/made.lib", "libkernel32.a"], "_pei386_runtime_relocator is missing"),
    ("borrowed-off", GNU, ["-m", "i386pep", "-e", "start", "--disable-auto-import", "loose.o", "chosen/Lean/made.lib", "libkernel32.a"], "undefined symbol level"),
    ("delayed-level", LINK, ["/entry:start", "/subsystem:console", "/delayload:made.dll", "/include:__imp_level", "delayed.obj", "arguments.lib", "kernel32.lib"], "cannot delay made.dll, since the program uses its data level"),
    ("delayed-old", GNU, ["-m", "i386pep", "-e", "start", "--delayload=made.dll", "delayed.o", "arguments.a", "libkernel32.a"], "is of the old kind, whose DLL cannot be delayed"),
    ("delayed-helper", GNU, ["-m", "i386pep", "-e", "start", "--delayload=made.dll", "user.o", "chosen/Lean/made.lib", "libkernel32.a"], "undefined symbol __delayLoadHelper2"),
    ("entry", LINK, ["/noentry", "/subsystem:console", "library.obj"], "needs an entry point"),
]


def compile_inputs(t):
    root = t.root
    for name, text in SOURCES.items():
        if not t.runs and name not in ("library", "marked", "member"):
            continue
        (root / f"{name}.c").write_text(COMMON + text)
        for target, suffix in (t.msvc, "obj"), (t.mingw, "o"):
            run(TOOLS["clang"], f"--target={target}", "-O1", "-c", root / f"{name}.c", "-o", root / f"{name}.{suffix}")
    for name, text in DEFINITIONS.items():
        (root / f"{name}.def").write_text(text)
    # A compiler's library, whose definitions stay private.
    (root / "skipped.c").write_text("int skipped(void) { return 1; }")
    run(TOOLS["clang"], f"--target={t.mingw}", "-c", root / "skipped.c", "-o", root / "skipped.o")
    for library, member in ("member.lib", "member.obj"), ("libmember.a", "member.o"), ("libgcc.a", "skipped.o"):
        run(TOOLS["llvm-ar"], "rcs", root / library, root / member)
    if not t.runs:
        return
    # The same DLL with import libraries of both kinds.
    run(LLD / LINK, "/dll", "/noentry", f"/out:{root / 'made.dll'}", f"/implib:{root / 'arguments.lib'}", root / "arguments.obj",
        "/export:one", "/export:mix", "/export:other", "/export:level,DATA")
    run(t.ld, "-shared", "--export-all-symbols", "-e", "0", "-o", root / "made.dll", root / "arguments.o", "--out-implib", root / "arguments.a")
    for library in "kernel32.lib", "libkernel32.a":
        run(TOOLS["llvm-dlltool"], *t.definitions, "-l", root / library)


def link(where, tool, style, args):
    result = subprocess.run([tool, *args], cwd=where, text=True, capture_output=True, timeout=60)
    require(result.returncode == 0, f"{tool} failed on {args}: {result.stderr}")


def blocks(text):
    """The fields of each `Export { ... }`, without the address, or places that are not used."""
    for block in re.findall(r"^Export \{\n(.*?)^\}", text, re.M | re.S):
        fields = dict(line.strip().split(":", 1) for line in block.splitlines())
        if fields.pop("RVA", "").strip() != "0x0":
            yield {k: v.strip() for k, v in fields.items()}


def records(path):
    """What each short record of an import library says, in any order."""
    text = run(TOOLS["llvm-readobj"], path)
    return sorted(part.strip() for part in re.split(r"^File: ", text, flags=re.M)[1:] if "Name type:" in part)


def library(t, wine, case):
    root = t.root
    makers = {"Lean": root / "tools" / case.style, "LLD": LLD / case.style, "Bald": BALD / case.style}
    if case.gnu and t.ld:
        makers["GNU ld"] = t.ld
    tables, contents = {}, {}
    for who, tool in makers.items():
        home = root / case.name / who.split()[0]
        home.mkdir(parents=True)
        args = [str(root / a) if (root / a).is_file() else f"/def:{root / a[5:]}" if a.startswith("/def:") else a for a in t.words(case.args)]
        dll = "renamed.dll" if case.name == "renamed" else "made.dll"
        args += [f"/out:{dll}"] if case.style == LINK else ["-o", dll, "--out-implib", "made.lib"]
        link(home, tool, case.style, args)
        tables[who] = list(blocks(run(TOOLS["llvm-readobj"], "--coff-exports", home / dll)))
        contents[who] = records(home / Path("renamed.lib" if (home / "renamed.lib").exists() else "made.lib"))
    ours = tables["Lean"]
    run(RUNTIME, root / case.name / "Lean" / dll)
    require(ours == tables["LLD"], f"{t.name} {case.name}: exports are {ours}, not {tables['LLD']}")
    names = {e["Name"] for e in ours}
    require(names >= set(case.has) and not names & set(case.lacks), f"{t.name} {case.name}: exports {names}")
    # LLD's library for `--kill-at` lacks the names that i386 programs use.
    require(contents["Lean"] == contents["LLD"] or (t.name, case.name) == ("i386", "killed"), f"{t.name} {case.name}: import library has {contents['Lean']}, not {contents['LLD']}")
    if not case.user or not t.runs:
        return
    users = {"Lean": root / "tools", "LLD": LLD, "Bald": BALD}
    for maker in makers:
        home = root / case.name / maker.split()[0]
        for who, directory in [*users.items(), ("GNU", None)]:
            # Either side has to be ours, or this only tests the others.
            # GNU ld reads no library with a constant in it.
            if "Lean" not in (maker, who) or (case.name, who) == ("constant", "GNU"):
                continue
            out = f"{who}.exe"
            if directory and case.style == LINK:
                link(home, directory / LINK, LINK, ["/entry:start", "/subsystem:console", f"/out:{out}", root / f"{case.user}.obj", "made.lib", root / "kernel32.lib"])
            else:
                tool = directory / GNU if directory else t.ld
                link(home, tool, GNU, [*t.words(["-m", "i386pep", "-e", "start"]), "-o", out, root / f"{case.user}.o", "made.lib", root / "libkernel32.a"])
            ran = subprocess.run([TOOLS["wine"], out], cwd=home, env=wine, capture_output=True, timeout=60)
            require(ran.returncode == case.status,
                    f"{t.name} {case.name}: {who}'s program with {maker}'s library exited with {ran.returncode}, not {case.status}: {ran.stderr}")


def direct(t, wine):
    """Link against DLLs without an import library, as MinGW linkers can."""
    root = t.root
    home = root / "chosen"
    runtime = Path(run(TOOLS["clang"], f"--target={t.mingw}", "-print-file-name=libstdc++-6.dll").strip())
    require(runtime.is_file(), "missing libstdc++-6.dll")
    for maker in "Lean", "LLD", "Bald", "GNU":
        out = home / maker / "direct.exe"
        # The program does not need the second DLL, which is a large one.
        link(home / maker, root / "tools" / GNU, GNU, [*t.words(["-m", "i386pep", "-e", "start"]), "-o", out, root / "user.o", "made.dll", runtime, root / "libkernel32.a"])
        found = re.findall(r"^Import \{\n  Name: (.*)$", run(TOOLS["llvm-readobj"], "--coff-imports", out), re.M)
        require(sorted(found) == ["kernel32.dll", "made.dll"], f"the program with {maker}'s DLL imports {found}")
        ran = subprocess.run([TOOLS["wine"], out], cwd=home / maker, env=wine, capture_output=True, timeout=60)
        require(ran.returncode == 17, f"the program with {maker}'s DLL exited with {ran.returncode}")
    for style, args, message in ((GNU, [*t.words(["-m", "i386pep", "-e", "start"]), root / "user.o", home / "Lean/direct.exe"], "a program cannot be linked against"),
                                 (LINK, ["/entry:start", "/subsystem:console", root / "user.obj", home / "Lean/made.dll"], "a DLL in place of its import library")):
        refused(t, ("direct", style, args, message))


def borrowed(t, wine):
    """Use data without `dllimport`. MinGW's runtime has to correct the addresses."""
    root = t.root
    listing = subprocess.run([TOOLS["clang"], f"--target={t.mingw}", "-###", "plain.o"], cwd=root, text=True, capture_output=True).stderr
    startup = [a for a in re.findall(r'"([^"]*)"', listing.splitlines()[-1]) if a.startswith(("-l", "-L")) or a.endswith("crt2.o")]
    home = root / "chosen"
    for maker in "Lean", "LLD", "Bald", "GNU":
        for name, library in ("borrowed.exe", "made.lib"), ("borrowed-direct.exe", "made.dll"):
            link(home / maker, root / "tools" / GNU, GNU, ["-m", t.emulation, "-o", name, root / "plain.o", library, *startup, "--start-group", "-lkernel32", "--end-group"])
            ran = subprocess.run([TOOLS["wine"], name], cwd=home / maker, env=wine, capture_output=True, timeout=60)
            require(ran.returncode == 144, f"{name} with {maker}'s {library} exited with {ran.returncode}")


def delayed(t, wine):
    """Load a DLL at the first call."""
    root = t.root
    exports = ["/export:one", "/export:mix,@7,NONAME", "/export:other", "/export:level,DATA"]
    tables = {}
    for style, suffix in (LINK, "obj"), (GNU, "o"):
        for who, directory in ("Lean", root / "tools"), ("LLD", LLD), ("Bald", BALD):
            home = root / f"delayed-{who}-{suffix}"
            home.mkdir()
            link(home, LLD / LINK, LINK, ["/dll", "/noentry", "/out:made.dll", root / "arguments.obj", *exports])
            if style == LINK:
                args = ["/entry:start", "/subsystem:console", "/delayload:MADE.dll", "/delayload:unused.dll", "/out:late.exe"]
            else:
                args = [*t.words(["-m", "i386pep", "-e", "start"]), "--delayload=made.dll", "--delayload", "unused.dll", "-o", "late.exe"]
            link(home, directory / style, style, [*args, root / f"delayed.{suffix}", "made.lib", root / ("kernel32.lib" if style == LINK else "libkernel32.a")])
            text = run(TOOLS["llvm-readobj"], "--coff-imports", home / "late.exe")
            tables[who] = [(re.search(r"Name: (.*)", part)[1], *sorted(re.findall(r"Symbol: (.*)", part))) for part in text.split("DelayImport {")[1:]]
            ran = subprocess.run([TOOLS["wine"], "late.exe"], cwd=home, env=wine, capture_output=True, timeout=60)
            require(ran.returncode == 91, f"{t.name} {style}: {who}'s program with a delayed DLL exited with {ran.returncode}")
        run(RUNTIME, root / f"delayed-Lean-{suffix}" / "late.exe")
        require(len(tables["Lean"]) == 1 and tables["Lean"] == tables["LLD"], f"{style}: delayed imports are {tables}")


def program(t, wine):
    """A program with exports. `lld-link` writes a library for it, and MinGW linkers do not."""
    root = t.root
    for style, suffix in (LINK, "obj"), (GNU, "o"):
        home = root / f"program-{suffix}"
        home.mkdir()
        args = [root / f"program.{suffix}", root / ("kernel32.lib" if style == LINK else "libkernel32.a")]
        args += ["/entry:start", "/subsystem:console", "/out:program.exe"] if style == LINK else [*t.words(["-m", "i386pep", "-e", "start"]), "-o", "program.exe"]
        link(home, root / "tools" / style, style, args)
        found = [e["Name"] for e in blocks(run(TOOLS["llvm-readobj"], "--coff-exports", home / "program.exe"))]
        require(found == ["shared"], f"the program exports {found}")
        require((home / "program.lib").exists() == (style == LINK), f"{style}: import library of a program")
        ran = subprocess.run([TOOLS["wine"], "program.exe"], cwd=home, env=wine, capture_output=True, timeout=60)
        require(ran.returncode == 6, f"the program with exports exited with {ran.returncode}")


def refused(t, case):
    root = t.root
    name, style, args, message = case
    out = root / f"refused-{name}.dll"
    result = subprocess.run([root / "tools" / style, *([f"/out:{out}"] if style == LINK else ["-o", out]), *t.words(args)], cwd=root, text=True, capture_output=True, timeout=60)
    require(result.returncode == 1 and message in result.stderr and "internal error" not in result.stderr,
            f"{name}: exited with {result.returncode}, expected {message!r}: {result.stderr}")
    require(not out.exists() and not out.with_suffix(".lib").exists(), f"{name}: wrote a file after an error")


def main():
    for tool, path in TOOLS.items():
        require(path, f"missing {tool}")
    with tempfile.TemporaryDirectory(prefix="pe-link-dlls-") as temporary:
        root = Path(temporary)
        for t in MACHINES:
            t.root = root / t.name
            (t.root / "tools").mkdir(parents=True)
            for name in GNU, LINK:
                (t.root / "tools" / name).symlink_to(LEAN)
            compile_inputs(t)
        with arm64_windows.running(root / "wine", False) as wine, ThreadPoolExecutor(os.cpu_count()) as pool:
            jobs = [pool.submit(library, t, wine, case) for t in MACHINES for case in LIBRARIES
                    # Windows only loads ARM64 images that can move.
                    if (t.name, case.name) != ("ARM64", "fixed")]
            jobs += [pool.submit(test, t, wine) for t in MACHINES if t.runs for test in (program, delayed)]
            errors = [str(e) for job in jobs if (e := job.exception())]
            # These use the DLLs that were made before.
            jobs = [] if errors else [pool.submit(refused, MACHINES[0], case) for case in REFUSED]
            jobs += [] if errors else [pool.submit(test, t, wine) for t in MACHINES if t.runs for test in (direct, borrowed)]
            errors += [str(e) for job in jobs if (e := job.exception())]
    require(not errors, "\n".join(errors))
    print(f"{len(MACHINES) * len(LIBRARIES) - 1} DLLs export what LLD's do and work with every linker's programs, {len(REFUSED)} bad links were refused")


if __name__ == "__main__":
    main()
