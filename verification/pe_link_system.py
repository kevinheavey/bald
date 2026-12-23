"""Test what the Lean linker for PE does with options, directives and bad
input. pe_link_programs.py has the ordinary programs.

LLD links the same files, and GNU ld those for its command line. Every program
must exit with the expected number under Wine. Each header must be as LLD
writes it, or for the GNU command line as one of the two does, since they
differ in some defaults."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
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

LEAN = Path(os.environ["LEAN_PATH"], "PeLinkMain")
LLD = Path(os.environ["LLD_DIR"])
CASES = Path(__file__).resolve().parent / "pe_link_programs"
KERNEL32 = CASES / "kernel32-i386.def"
TOOLS = {name: shutil.which(name) or shutil.which(f"{name}-18") for name in
         ("clang", "x86_64-w64-mingw32-ld", "i686-w64-mingw32-ld", "llvm-ar", "llvm-dlltool", "llvm-readobj", "wine", "wineboot", "wineserver")}
MSVC, MINGW = "x86_64-pc-windows-msvc", "x86_64-w64-mingw32"
ARM = "aarch64-pc-windows-msvc"
FIELDS = ("ImageBase", "SectionAlignment", "FileAlignment", "MajorOperatingSystemVersion", "MinorOperatingSystemVersion",
          "MajorImageVersion", "MinorImageVersion", "MajorSubsystemVersion", "MinorSubsystemVersion", "Subsystem",
          "SizeOfStackReserve", "SizeOfStackCommit", "SizeOfHeapReserve", "SizeOfHeapCommit")
FLAGS = ("IMAGE_DLL_CHARACTERISTICS_\\w+", "IMAGE_FILE_LARGE_ADDRESS_AWARE", "IMAGE_FILE_RELOCS_STRIPPED")

EXIT = "__declspec(dllimport) __declspec(noreturn) void __stdcall ExitProcess(unsigned);\n"
SOURCES = {
    # Without a runtime library. The pointer needs a base relocation.
    "plain": EXIT + "static int seven = 7; int *volatile where = &seven; void start(void) { ExitProcess(*where); }",
    "alternate": EXIT + """
#pragma comment(linker, "/alternatename:absent=backup")
#pragma comment(linker, "/alternatename:present=backup")
int absent(void); int present(void) { return 1; } int backup(void) { return 20; }
void start(void) { ExitProcess(absent() + present()); }""",
    # One library is asked for by the program and the next by that library.
    "asks": EXIT + """
#pragma comment(lib, "first")
int first(void); void start(void) { ExitProcess(first()); }""",
    "first": '#pragma comment(lib, "second.lib")\nint second(void); int first(void) { return second() + 1; }',
    "second": "int second(void) { return 30; }",
    "sorted": EXIT + """
#pragma section(".list$c", read)
#pragma section(".list$a", read)
#pragma section(".list$b", read)
__declspec(allocate(".list$c")) const int last = 0;
__declspec(allocate(".list$b")) const int middle = 5;
__declspec(allocate(".list$a")) const int first = 4;
void start(void) { int n = 0; for (const int *volatile p = &first; p != &last; p++) n = n * 10 + *p; ExitProcess(n); }""",
    # No option names the entry point, so it follows from `main`.
    "inferred": EXIT + "int main(void) { return 9; } void mainCRTStartup(void) { ExitProcess(main()); }",
    "storage": EXIT + """
__declspec(align(256)) char big[3]; char small; void start(void) { ExitProcess(((unsigned long long)big % 256) + big[1] + 3); }""",
    "groups": EXIT + """
__declspec(selectany) const char unused[] = "nobody needs this"; __declspec(selectany) int used = 11;
void start(void) { ExitProcess(used); }""",
    # Data of a DLL without `dllimport`, and MinGW's startup code for it.
    "borrowed": "__declspec(dllexport) int table[4] = {1, 2, 3, 40}; __declspec(dllexport) int table_sum(void) {"
                " return table[0] + table[1] + table[2] + table[3]; } int attach(void) { return 1; }",
    "borrows": EXIT + """
extern int table[4]; int table_sum(void);
__declspec(dllimport) int __stdcall VirtualProtect(void *, __SIZE_TYPE__, unsigned, unsigned *);
int *third = &table[2], *fourth = &table[3];
#ifdef NEAR
int near(void); __asm__(".section nearby,\\"wx\\"\\n.globl near\\nnear: movl table+4(%rip), %eax\\naddl $5, table(%rip)\\nret");
#else
int near(void) { table[0] += 5; return 2; }
#endif
extern char __RUNTIME_PSEUDO_RELOC_LIST__, __RUNTIME_PSEUDO_RELOC_LIST_END__, __ImageBase;
void _pei386_runtime_relocator(void) {
    unsigned *p = (unsigned *)&__RUNTIME_PSEUDO_RELOC_LIST__, *end = (unsigned *)&__RUNTIME_PSEUDO_RELOC_LIST_END__;
    if (p[0] || p[1] || p[2] != 1) ExitProcess(99);
    for (p += 3; p < end; p += 3) {
        char *slot = &__ImageBase + p[0], *field = &__ImageBase + p[1];
        unsigned old;
        VirtualProtect(field, 8, 0x40, &old);
        long long change = *(char **)slot - slot;
        if (p[2] == 64) *(long long *)field += change;
        else if (p[2] == 32) *(int *)field += (int)change;
        else ExitProcess(98);
    }
}
void start(void) { _pei386_runtime_relocator(); int n = near(); ExitProcess(*third + *fourth + table_sum() + n); }""",
    "idle": EXIT + "extern int table[4]; int *second = &table[1]; void start(void) { ExitProcess(0); }",
    # A function that is not imported after all.
    "homemade": EXIT + "__declspec(dllimport) int seven(void); void start(void) { ExitProcess(seven()); }",
    "seven": "int seven(void) { return 7; }",
    "missing": EXIT + "int nowhere(void); int elsewhere(void); void start(void) { ExitProcess(nowhere() + elsewhere()); }",
    "twice": "int seven; void start(void) {}",
    "exports": EXIT + "__declspec(dllexport) int shared(void) { return 1; } void start(void) { ExitProcess(shared()); }",
    "narrow": EXIT + 'int target = 2; __asm__(".globl load\\nload: movl $target, %eax\\nret"); int load(void);\n'
              "void start(void) { ExitProcess(*(int *)(unsigned long long)(unsigned)load()); }",
    "strict": '__asm__(".section .drectve,\\"yni\\"\\n.ascii \\"/failifmismatch:mode=1 \\"");',
    "loose": '__asm__(".section .drectve,\\"yni\\"\\n.ascii \\"/failifmismatch:mode=2 \\"");',
    # The rows of a function and of a part of it, which a binary search cannot tell apart.
    "chained": '''__asm__(".globl start\\n.seh_proc start\\nstart: subq $40, %rsp\\n.seh_stackalloc 40\\n.seh_endprologue\\n"
        ".seh_startchained\\npushq %rbx\\n.seh_pushreg %rbx\\n.seh_endprologue\\npopq %rbx\\n.seh_endchained\\nret\\n.seh_endproc");''',
    "unusual": '__asm__(".section .drectve,\\"yni\\"\\n.ascii \\"/surprise:1 \\"");',
}

# For i386, where the name of a function shows its calling convention.
SOURCES32 = {
    "plain32": SOURCES["plain"],
    "inferred32": EXIT + """
int __stdcall WinMain(void *a, void *b, char *c, int d) { return 9; }
void WinMainCRTStartup(void) { ExitProcess(WinMain(0, 0, 0, 0)); }""",
    "stdcall32": EXIT + "void __stdcall start(void *peb) { ExitProcess(peb != 0 ? 12 : 1); }",
    # Defined with another convention than the caller expects.
    "caller32": EXIT + "int __stdcall one(int); int two(void); void start(void) { int n = two(); ExitProcess(n + 1); one(n); }",
    "callee32": "int one(int n) { return n; } int __stdcall two(void) { return 4; }",
    # Windows gets both handlers in order of address, although one is listed twice.
    "handlers32": EXIT + """
typedef unsigned long DWORD;
__declspec(dllimport) void __stdcall RaiseException(DWORD, DWORD, DWORD, void *);
#define HANDLER(name, code) int name(int *record, void *frame, int *context, void *d) { \\
  if (*record != code) return 1; context[0xb0 / 4] = code; return 0; }
HANDLER(zeta, 5) HANDLER(alpha, 6)
__declspec(selectany) int unused = 3;
extern const void *const __safe_se_handler_table[]; extern char __safe_se_handler_count;
const struct { unsigned size; char pad[60]; const void *table; char *count; } _load_config_used =
  {72, {0}, __safe_se_handler_table, &__safe_se_handler_count};
__asm__(".safeseh _alpha\\n.safeseh _zeta\\n.safeseh _alpha");
static __declspec(naked) int with(void *handler, DWORD code) {
  __asm__("pushl 4(%esp)\\npushl %fs:0\\nmovl %esp, %fs:0\\npushl $0\\npushl $0\\npushl $0\\npushl 28(%esp)\\n"
          "call *__imp__RaiseException@16\\npopl %fs:0\\naddl $4, %esp\\nmovl 8(%esp), %eax\\nret"); }
void start(void) { ExitProcess(with(zeta, 5) * 10 + with(alpha, 6)); }""",
}

SOURCES32 |= {f"{name}32": SOURCES[name] for name in ("borrowed", "borrows", "homemade", "seven")}

# Name, style, arguments, expected exit status.
PROGRAMS = [
    ("defaults", "lld-link", ["/entry:start", "/subsystem:console", "plain.obj", "kernel32.lib"], 7),
    ("headers", "lld-link", ["/ENTRY:start", "-subsystem:windows,6.1", "/base:0x180000000", "/stack:0x300000,0x2000",
                             "/heap:0x200000,8192", "/version:3.4", "/osversion:6.1", "/align:8192", "/filealign:1024",
                             "/highentropyva:no", "/tsaware:no", "plain.obj", "kernel32.lib"], 7),
    ("fixed", "lld-link", ["/entry:start", "/subsystem:console", "/fixed", "/base:0x400000", "plain.obj", "kernel32.lib"], 7),
    ("alternate", "lld-link", ["/entry:start", "/subsystem:console", "alternate.obj", "kernel32.lib"], 21),
    ("asks", "lld-link", ["/entry:start", "/subsystem:console", "/libpath:lib", "asks.obj", "/defaultlib:kernel32.lib"], 31),
    ("sorted", "lld-link", ["/entry:start", "/subsystem:console", "/merge:.list=.rdata", "sorted.obj", "kernel32.lib"], 45),
    ("inferred", "lld-link", ["inferred.obj", "kernel32.lib"], 9),
    ("storage", "lld-link", ["/entry:start", "/subsystem:console", "storage.obj", "kernel32.lib"], 3),
    ("collected", "lld-link", ["/entry:start", "/subsystem:console", "groups.obj", "kernel32.lib"], 11),
    ("kept", "lld-link", ["/entry:start", "/subsystem:console", "/opt:noref", "groups.obj", "kernel32.lib"], 11),
    ("response", "lld-link", ["@response.txt"], 7),
    ("narrow", "lld-link", ["/entry:start", "/subsystem:console", "/fixed", "/base:0x400000", "/largeaddressaware:no",
                            "narrow.obj", "kernel32.lib"], 2),
    ("gnu", "ld.lld", ["-m", "i386pep", "-e", "start", "plain.o", "-L.", "-lkernel32"], 7),
    ("gnu-headers", "ld.lld", ["-m", "i386pep", "--entry=start", "plain.o", "-L", ".", "-l:libkernel32.a", "--subsystem",
                               "windows:6.2", "--image-base=0x150000000", "--stack", "0x500000,0x3000", "--heap=0x300000,4096",
                               "--major-image-version", "2", "--minor-image-version=5", "--disable-high-entropy-va",
                               "--disable-tsaware", "--file-alignment=1024", "--section-alignment=0x4000"], 7),
    ("gnu-whole", "ld.lld", ["-m", "i386pep", "-e", "start", "--whole-archive", "libplain.a", "--no-whole-archive",
                             "libkernel32.a"], 7),
    ("i386", "lld-link", ["/entry:start", "/subsystem:console", "plain32.obj", "k32.lib"], 7),
    ("i386-headers", "lld-link", ["/machine:x86", "/entry:start", "/subsystem:console,5.1", "/base:0x10000000", "/largeaddressaware",
                                  "/stack:0x300000,0x2000", "/nxcompat:no", "/noseh", "plain32.obj", "k32.lib"], 7),
    ("i386-fixed", "lld-link", ["/entry:start", "/subsystem:console", "/fixed", "plain32.obj", "k32.lib"], 7),
    ("i386-inferred", "lld-link", ["inferred32.obj", "k32.lib"], 9),
    ("i386-stdcall", "lld-link", ["/entry:start", "/subsystem:console", "stdcall32.obj", "k32.lib"], 12),
    ("i386-handlers", "lld-link", ["/entry:start", "/subsystem:console", "handlers32.obj", "k32.lib"], 56),
    ("i386-unlisted", "lld-link", ["/entry:start", "/subsystem:console", "/safeseh:no", "handlers32.obj", "k32.lib"], 56),
    ("i386-gnu", "ld.lld", ["-m", "i386pe", "-e", "_start", "plain32.o", "-L.", "-lk32"], 7),
    ("i386-gnu-headers", "ld.lld", ["-m", "i386pe", "-e", "_start", "plain32.o", "-L.", "-lk32", "--image-base=0x1000000",
                                    "--large-address-aware", "--no-seh", "--stack=0x100000"], 7),
    ("headers-arm64", "lld-link", ["/machine:arm64", "/entry:start", "/subsystem:console", "/base:0x180000000", "/align:8192",
                                   "/filealign:1024", "/highentropyva:no", "/largeaddressaware:no", "plain-arm64.obj",
                                   "kernel32-arm64.lib"], 7),
    ("i386-automatic", "ld.lld", ["-m", "i386pe", "-e", "_start", "borrows32.o", "libborrowed32.a", "libk32.a"], 96),
    ("i386-homemade", "lld-link", ["/entry:start", "/subsystem:console", "homemade32.obj", "seven32.obj", "k32.lib"], 7),
    # An image for ARM64 can always be moved.
    ("gnu-arm64", "ld.lld", ["-m", "arm64pe", "-e", "start", "--stack=0x500000", "--disable-dynamicbase", "--image-base=0x150000000",
                             "plain-arm64.obj", "-L.", "-lkernel32-arm64"], 7),
    ("far-arm64", "lld-link", ["/entry:start", "/subsystem:console", "far-arm64.obj", "kernel32-arm64.lib"], 23),
    ("automatic", "ld.lld", ["-m", "i386pep", "-e", "start", "borrows.o", "libborrowed.a", "libkernel32.a"], 96),
    ("automatic-short", "ld.lld", ["-m", "i386pep", "-e", "start", "borrows.o", "borrowed.lib", "libkernel32.a"], 96),
    ("automatic-near", "ld.lld", ["-m", "i386pep", "-e", "start", "near.o", "libborrowed.a", "libkernel32.a"], 96),
    # A group must end where it began, so `--whole-archive` ends with it.
    ("states", "ld.lld", ["-m", "i386pep", "-e", "start", "plain.o", "--push-state", "--whole-archive", "libkernel32.a",
                          "--pop-state", "libunwanted.a"], 7),
    ("stripped", "ld.lld", ["-m", "i386pep", "-e", "start", "-s", "dwarf.o", "libkernel32.a"], 7),
    ("undebugged", "ld.lld", ["-m", "i386pep", "-e", "start", "-S", "dwarf.o", "libkernel32.a"], 7),
    ("dwarf", "lld-link", ["/entry:start", "/subsystem:console", "/debug:dwarf", "dwarf.o", "kernel32.lib"], 7),
    ("symtab", "lld-link", ["/entry:start", "/subsystem:console", "/debug:symtab", "groups.obj", "kernel32.lib"], 11),
    ("pdb", "lld-link", ["/entry:start", "/subsystem:console", "/debug", "/pdb:plain.pdb", "groups.obj", "kernel32.lib"], 11),
    ("homemade", "lld-link", ["/entry:start", "/subsystem:console", "homemade.obj", "seven.obj", "kernel32.lib"], 7),
]
# Only GNU ld and Lean look for a function with the size of its arguments.
CONVENTIONS = ("i386-conventions", "ld.lld", ["-m", "i386pe", "-e", "_start", "caller32.o", "callee32.o", "-L.", "-lk32"], 5)

# Name, style, arguments, part of the message.
REFUSED = [
    ("undefined", "lld-link", ["/entry:start", "/subsystem:console", "missing.obj", "kernel32.lib"], "undefined symbol"),
    ("slotless", "lld-link", ["/entry:start", "/subsystem:console", "homemade.obj", "seven.lib", "kernel32.lib"], "undefined symbol __imp_seven"),
    ("unborrowed", "ld.lld", ["-m", "i386pep", "-e", "start", "--disable-auto-import", "borrows.o", "libborrowed.a", "libkernel32.a"],
     "undefined symbol table"),
    ("uncorrected", "ld.lld", ["-m", "i386pep", "-e", "start", "--disable-runtime-pseudo-reloc", "borrows.o", "libborrowed.a",
                               "libkernel32.a"], "pseudo relocations are off"),
    ("runtime", "ld.lld", ["-m", "i386pep", "-e", "start", "idle.o", "libborrowed.a", "libkernel32.a"], "_pei386_runtime_relocator is missing"),
    ("microsoft", "lld-link", ["/entry:start", "/subsystem:console", "idle.obj", "borrowed.lib", "kernel32.lib"], "undefined symbol table"),
    ("duplicate", "lld-link", ["/entry:start", "/subsystem:console", "plain.obj", "twice.obj", "kernel32.lib"], "duplicate symbol start"),
    ("dll", "lld-link", ["/dll", "/noentry", "plain.obj", "kernel32.lib"], "unsupported option /dll"),
    ("shared", "ld.lld", ["-m", "i386pep", "-shared", "plain.o"], "unsupported option -shared"),
    ("exports", "lld-link", ["/entry:start", "/subsystem:console", "exports.obj", "kernel32.lib"], "exports are not supported"),
    ("state", "ld.lld", ["-m", "i386pep", "-e", "start", "plain.o", "libkernel32.a", "--pop-state"], "pop-state"),
    ("unknown", "lld-link", ["/entry:start", "/frobnicate", "plain.obj"], "unsupported option /frobnicate"),
    ("directive", "lld-link", ["/entry:start", "/subsystem:console", "plain.obj", "unusual.obj", "kernel32.lib"], "unsupported directive surprise"),
    ("mismatch", "lld-link", ["/entry:start", "/subsystem:console", "plain.obj", "strict.obj", "loose.obj", "kernel32.lib"], "disagree on mode"),
    ("machine", "lld-link", ["/entry:start", "/subsystem:console", "/machine:x64", "plain32.obj", "kernel32.lib"], "not an object for x64"),
    ("machine32", "lld-link", ["/entry:start", "/subsystem:console", "plain32.obj", "plain.obj", "k32.lib"], "plain.obj: not an object for i386"),
    ("base32", "ld.lld", ["-m", "i386pe", "-e", "_start", "--image-base=0x140000000", "plain32.o", "-L.", "-lk32"], "unsupported image base"),
    ("handlers", "lld-link", ["/entry:start", "/subsystem:console", "plain32.obj", "unlisted32.obj", "k32.lib"], "unlisted32.obj: not compatible"),
    ("emulation", "ld.lld", ["-m", "thumb2pe", "-e", "start", "plain.o"], "unsupported machine thumb2pe"),
    ("conventions", "ld.lld", ["--disable-stdcall-fixup", *CONVENTIONS[2]], "undefined symbol"),
    ("mixed", "lld-link", ["/entry:start", "/subsystem:console", "plain.obj", "second-arm64.obj", "kernel32.lib"], "not an object for x64"),
    ("mixed-arm64", "lld-link", ["/entry:start", "/subsystem:console", "/machine:arm64", "plain.obj", "kernel32.lib"], "not an object for ARM64"),
    ("fixed-arm64", "lld-link", ["/entry:start", "/subsystem:console", "/fixed", "plain-arm64.obj", "kernel32-arm64.lib"], "cannot have a fixed base"),
    ("static-arm64", "lld-link", ["/entry:start", "/subsystem:console", "/dynamicbase:no", "plain-arm64.obj", "kernel32-arm64.lib"],
     "/dynamicbase:no is not possible for ARM64"),
    ("absent", "lld-link", ["/entry:start", "/subsystem:console", "nothing.obj"], "cannot open nothing.obj"),
    ("library", "ld.lld", ["-m", "i386pep", "-e", "start", "plain.o", "-lnothing"], "cannot find library nothing"),
    ("subsystem", "lld-link", ["/entry:start", "plain.obj", "kernel32.lib"], "no subsystem"),
    ("base", "lld-link", ["/entry:start", "/subsystem:console", "/base:0x1234", "plain.obj", "kernel32.lib"], "unsupported image base"),
    ("damaged", "lld-link", ["/entry:start", "/subsystem:console", "damaged.obj", "kernel32.lib"], "damaged.obj"),
    ("narrow", "lld-link", ["/entry:start", "/subsystem:console", "narrow.obj", "kernel32.lib"], "narrow.obj: .text"),
    ("chained", "lld-link", ["/entry:start", "/subsystem:console", "chained.obj"], "chained.obj: .text: exception rows overlap"),
    ("moving", "lld-link", ["/entry:start", "/subsystem:console", "/base:0x400000", "narrow.obj", "kernel32.lib"], "a fixed base"),
]


def compile_inputs(root):
    def clang(name, target, out, *more):
        run(TOOLS["clang"], f"--target={target}", "-O1", "-c", *more, root / f"{name}.c", "-o", root / out)

    for name, text in SOURCES.items():
        (root / f"{name}.c").write_text(text)
        clang(name, MSVC, f"{name}.obj")
    clang("plain", MINGW, "plain.o")
    for name, text in SOURCES32.items():
        (root / f"{name}.c").write_text(text)
        clang(name, "i686-pc-windows-msvc", f"{name}.obj")
        clang(name, "i686-w64-mingw32", f"{name}.o", "-fms-extensions")
    for name in "plain", "second":
        clang(name, ARM, f"{name}-arm64.obj")
    run(TOOLS["clang"], f"--target={ARM}", "-c", CASES / "far_arm64.s", "-o", root / "far-arm64.obj")
    for name in ("borrowed", "borrows", "idle"):
        clang(name, MINGW, f"{name}.o")
    clang("borrows", MINGW, "near.o", "-DNEAR")
    clang("plain", MINGW, "dwarf.o", "-g")
    (root / "lib").mkdir()
    for library, member in (("lib/first.lib", "first.obj"), ("lib/second.lib", "second.obj"), ("libplain.a", "plain.o"),
                            ("libunwanted.a", "twice.obj"),
                            ("seven.lib", "seven.obj")):
        run(TOOLS["llvm-ar"], "rcs", root / library, root / member)
    for suffix, machine in ("", "i386:x86-64"), ("-arm64", "arm64"):
        for library in f"kernel32{suffix}.lib", f"libkernel32{suffix}.a":
            run(TOOLS["llvm-dlltool"], "-m", machine, "-d", CASES / "kernel32.def", "-l", root / library)
    # Assembly files do not promise that they list their handlers.
    (root / "unlisted32.s").write_text(".globl _unlisted\n_unlisted: ret\n")
    run(TOOLS["clang"], "--target=i686-pc-windows-msvc", "-c", root / "unlisted32.s", "-o", root / "unlisted32.obj")
    for library in ("k32.lib", "libk32.a"):
        run(TOOLS["llvm-dlltool"], "-m", "i386", "-k", "-d", KERNEL32, "-l", root / library)
    # One import library in GNU's older form and one with short records. The
    # DLL stays within 2 GiB of the programs.
    for suffix, tool, args in (("", "x86_64", ("i386pep", "-e", "attach", "--image-base=0x150000000", "--disable-dynamicbase")),
                               ("32", "i686", ("i386pe", "-e", "_attach"))):
        run(TOOLS[f"{tool}-w64-mingw32-ld"], "-shared", "-m", *args, root / f"borrowed{suffix}.o",
            f"--out-implib={root / f'libborrowed{suffix}.a'}", "-o", root / f"borrowed{suffix}.dll")
    (root / "borrowed.def").write_text("LIBRARY borrowed.dll\nEXPORTS\ntable DATA\ntable_sum\n")
    run(TOOLS["llvm-dlltool"], "-m", "i386:x86-64", "-d", root / "borrowed.def", "-l", root / "borrowed.lib")
    (root / "response.txt").write_text('/entry:start "/subsystem:console"\nplain.obj\r\nkernel32.lib')
    good = (root / "plain.obj").read_bytes()
    (root / "damaged.obj").write_bytes(good[:len(good) // 2])


def link(root, tool, style, args, out):
    command = [tool, *(["-o", out] if style == "ld.lld" else [f"/out:{out}"]), *args]
    return subprocess.run(command, cwd=root, text=True, capture_output=True, timeout=60)


def headers(path):
    text = run(TOOLS["llvm-readobj"], "--file-headers", path)
    return {**{f: re.search(rf"^\s*{f}: (\S+)", text, re.M)[1] for f in FIELDS}, "flags": sorted(set(re.findall("|".join(FLAGS), text)))}


def arm64(case):
    return case[0].endswith("-arm64")


def symbols(path):
    """The names of global symbols, each with its kind and the name of its
    section. LLD has its import tables in .rdata."""
    text = run(TOOLS["llvm-readobj"], "--symbols", path)
    found = re.findall(r"Name: (\S+)\n\s*Value: \d+\n\s*Section: (\S+) .*\n.*\n\s*ComplexType: (\w+).*\n\s*StorageClass: External", text)
    return {(name, section.replace(".idata", ".rdata"), kind) for name, section, kind in found
            if section.startswith(".") and not name.startswith("__imp_")}


def alike(name, style, args, lean, lld):
    """Compare what stays without being needed, and what debuggers read."""
    for text in b"nobody needs this", b".debug_info":
        require((text in lean.read_bytes()) == (text in lld.read_bytes()), f"{name}: only one kept {text}")
    # LLD has no symbols for what an import record defines, nor for lists of
    # constructors.
    exports = " ".join((CASES / f"{k}.def").read_text() for k in ("kernel32", "kernel32-i386")).split()
    made = {"table", "table_sum", *exports, *(f"_{e}" for e in exports), *(f"{p}{k}TOR_LIST__" for p in ("__", "___") for k in "CD")}
    ours, theirs = symbols(lean), symbols(lld)
    require(theirs <= ours and made >= {row[0] for row in ours - theirs}, f"{name}: symbols differ: {ours ^ theirs}")
    wanted = "-s" not in args if style == "ld.lld" else bool({"/debug:dwarf", "/debug:symtab"} & {*args})
    require(bool(ours) == wanted, f"{name}: symbols are {ours}")


def program(root, wine, case):
    name, style, args, status = case
    linkers = {"Lean": root / "tools" / style, "LLD": LLD / style}
    if style == "ld.lld" and not arm64(case):
        linkers["GNU ld"] = TOOLS["i686-w64-mingw32-ld" if "i386pe" in args else "x86_64-w64-mingw32-ld"]
    if case is CONVENTIONS:
        del linkers["LLD"]
    outputs = {}
    for i, (who, tool) in enumerate(linkers.items()):
        out = f"{name}-{i}.exe"
        result = link(root, tool, style, args, out)
        require(result.returncode == 0, f"{name}: {who} failed: {result.stderr}")
        require(name != "pdb" or who != "Lean" or "PDB files are not supported" in result.stderr, "pdb: no warning")
        ran = subprocess.run(["wine", out], cwd=root, env=wine, capture_output=True, timeout=60)
        require(ran.returncode == status, f"{name}: {who}'s program exited with {ran.returncode}, not {status}: {ran.stderr}")
        outputs[who] = root / out
    if case is not CONVENTIONS:
        alike(name, style, args, outputs["Lean"], outputs["LLD"])
    ours, *others = [headers(path) for path in outputs.values()]
    for field, value in ours.items() if case is not CONVENTIONS else ():
        require(value in [other[field] for other in others], f"{name}: {field} is {value}, not {[other[field] for other in others]}")
    if name in ("i386-handlers", "i386-unlisted"):
        for who, path in outputs.items():
            text = run(TOOLS["llvm-readobj"], "--coff-load-config", path)
            count = 2 if name == "i386-handlers" else 0
            require(f"SEHandlerCount: {count}\n" in text, f"{name}: {who} listed the wrong handlers: {text}")


def refused(root, case):
    name, style, args, message = case
    out = f"refused-{name}.exe"
    result = link(root, root / "tools" / style, style, args, out)
    require(result.returncode == 1 and message in result.stderr,
            f"{name}: exited with {result.returncode}, expected {message!r}: {result.stderr}")
    require("internal error" not in result.stderr, f"{name}: only the audit noticed: {result.stderr}")
    require(not (root / out).exists(), f"{name}: wrote a file after an error")


def main():
    for tool, path in TOOLS.items():
        require(path, f"missing {tool}")
    with tempfile.TemporaryDirectory(prefix="pe-link-system-") as temporary:
        root = Path(temporary)
        (root / "tools").mkdir()
        for name in "ld.lld", "lld-link":
            (root / "tools" / name).symlink_to(LEAN)
        compile_inputs(root)
        with ExitStack() as started, ThreadPoolExecutor(os.cpu_count()) as pool:
            early = [pool.submit(refused, root, case) for case in REFUSED]
            wines = {arm: started.enter_context(arm64_windows.running(root / f"wine-{arm}", arm)) for arm in (False, True)}
            jobs = early + [pool.submit(program, root, wines[arm64(case)], case) for case in (*PROGRAMS, CONVENTIONS)]
            errors = [str(e) for job in jobs if (e := job.exception())]
    require(not errors, "\n".join(errors))
    print(f"{len(PROGRAMS) + 1} programs have the headers and results of other linkers, {len(REFUSED)} bad links were refused")


if __name__ == "__main__":
    main()
