"""How long after a link its outputs cannot be read by one who lets nobody write.

CMake's file(INSTALL) opens them so, right after the link. Bald's worker process
goes on after the link is reported done, to write its relink state. Nor may it
move their times then, which build systems compare."""
import ctypes
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path.cwd()
READ, WRITE, DELETE = 1, 2, 4
UNIT = "#include <windows.h>\n#include <iostream>\n#include <regex>\n#include <filesystem>\n#include <map>\n" \
       "int unit{0}(int x) {{ std::map<int, std::regex> m; m[x] = std::regex(\"a{0}\");\n" \
       "  std::cout << std::filesystem::current_path(); return (int)m.size() + {0} + EXTRA; }}\n"
UNITS = 12
# Enough names for a PDB of more than 4 MiB, which Bald writes through a view.
MANY = "".join("struct S{1}_{0} { int first_{1}; double second_{1}; }; int many{0}_{1}() { S{1}_{0} s{}; return s.first_{1}; }\n"
               .replace("{1}", str(i)) for i in range(2500))


def opens(path, share):
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateFileW.restype = ctypes.c_void_p
    kernel.CreateFileW.argtypes = [ctypes.c_wchar_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32,
                                   ctypes.c_uint32, ctypes.c_void_p]
    kernel.CloseHandle.argtypes = [ctypes.c_void_p]
    handle = kernel.CreateFileW(str(path), 0x80000000, share, None, 3, 0, None)
    if handle == ctypes.c_void_p(-1).value:
        return ctypes.get_last_error()
    kernel.CloseHandle(handle)
    return 0


def watch(outputs, seconds=6):
    """For each output, the errors seen and when the last one was, in milliseconds."""
    start, seen, times = time.perf_counter(), {}, {}
    while (now := time.perf_counter()-start) < seconds:
        for path in outputs:
            info = path.stat()
            if times.setdefault(path, info.st_mtime_ns) != info.st_mtime_ns:
                seen[path.name, f"its time moved by {(info.st_mtime_ns-times[path])/1e6:.1f} ms, links {info.st_nlink}", len(seen)] = [1, 1000*now, 1000*now]
                times[path] = info.st_mtime_ns
            for who, share in (("nobody writes", READ), ("or some do", READ | WRITE), ("or delete", READ | DELETE)):
                if error := opens(path, share):
                    row = seen.setdefault((path.name, who, error), [0, 0.0, 0.0])
                    row[0] += 1
                    row[1] = row[1] or 1000*now
                    row[2] = 1000*now
    return [f"{name}, sharing so that {who}: error {error}, {n} times from {first:.0f} to {last:.0f} ms"
            for (name, who, error), (n, first, last) in sorted(seen.items())]


def main():
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    names = [f"u{i}" for i in range(UNITS)]
    for i, name in enumerate(names):
        Path(f"{name}.cpp").write_text(UNIT.format(i)+MANY.replace("{0}", str(i)))
    Path("main.cpp").write_text("".join(f"int unit{i}(int);\n" for i in range(UNITS)) +
                                "int main() { return 0" + "".join(f" + unit{i}(1)" for i in range(UNITS)) + "; }\n")
    build = ["cl", "/nologo", "/c", "/Z7", "/Od", "/EHsc", "/MD", "/std:c++20", "/MP"]
    subprocess.run([*build, "/DEXTRA=0", "main.cpp", *(f"{n}.cpp" for n in names)], check=True)
    failed = 0
    for name, linker in linkers.items():
        where = HERE / name
        where.mkdir()
        outputs = [where / "app.exe", where / "app.pdb"]
        subprocess.run([*build, "/DEXTRA=0", "u3.cpp"], check=True)
        for step in ("first link", "null link", "after a change", "after another"):
            if step.startswith("after"):
                subprocess.run([*build, f"/DEXTRA={len(step)}", "u3.cpp"], check=True)
            start = time.perf_counter()
            done = subprocess.run([linker, "/nologo", "/debug", "/incremental", f"/out:{outputs[0]}", f"/pdb:{outputs[1]}",
                                   "main.obj", *(f"{n}.obj" for n in names)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            took = time.perf_counter()-start
            times = [p.stat().st_mtime_ns for p in outputs]
            rows = watch(outputs)
            changed = [f"{p.name} by {(p.stat().st_mtime_ns-t)/1e6:.1f} ms" for p, t in zip(outputs, times) if p.stat().st_mtime_ns != t]
            print(f"{name}, {step}: {done.returncode} in {1000*took:.0f} ms, PDB of {outputs[1].stat().st_size >> 10} KiB,",
                  f"times that changed afterwards: {changed}")
            for row in [*done.stdout.decode(errors="replace").splitlines()[:5], *rows]:
                print(f"    {row}")
            failed += name == "bald" and bool(rows or changed)
    return failed


if __name__ == "__main__":
    sys.exit(main())
